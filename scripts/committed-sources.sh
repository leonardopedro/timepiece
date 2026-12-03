#!/usr/bin/env bash
# Committed-sources build helper (timepiece).  Sourced, never run directly.
#
# `verify-invariants` and `axiom-audit --snapshot` both measure *committed*
# sources from a detached worktree, because this checkout is shared with a
# concurrent writer whose half-finished module fails elaboration in a file no
# commit contains.  Two rules make that measurement sound, and they are subtle
# enough to live in one place rather than be restated per caller:
#
#   1. `.lake` is symlinked into the worktree, so Mathlib and every module whose
#      source is unchanged are reused instead of recompiled from scratch.
#
#   2. Reuse is only sound for sources that *do* match.  Lake decides staleness
#      from the trace of its last successful build, and the trace for a module
#      the *working tree* compiled late can be replayed as up to date inside the
#      worktree: the measurement would read a working-tree `olean` while
#      claiming to read `REV`.  The products of the modules whose source differs
#      between `REV` and the working tree are therefore deleted first, so those
#      modules and whatever imports them are definitely recompiled.
#
# A caller may restrict (2) to a set of modules: forcing a module outside the
# measurement's import cone cannot contribute a row, and would only let a source
# that does not build at `REV` fail a run that does not need it.
#
# API (paths absolute; `REV` is anything `git rev-parse` resolves to a commit):
#   committed_sources_worktree REPO_ROOT TREE REV
#       Create a detached worktree of `REV` at `TREE` sharing `REPO_ROOT/.lake`.
#   committed_sources_force REPO_ROOT REV [FILTER_FILE]
#       Delete the build products of the tracked `*.lean` modules that differ
#       between `REV` and the working tree.  With `FILTER_FILE`, only modules
#       whose dotted name appears in it (one per line) are forced.  Prints the
#       dotted names it forced, one per line.
#   committed_sources_remove REPO_ROOT TREE
#       Remove `TREE` and prune the worktree list.

committed_sources_worktree() {
    local repo_root="$1" tree="$2" rev="$3"
    git -C "$repo_root" worktree add --detach --quiet "$tree" "$rev" || return 1
    rm -rf "$tree/.lake"
    ln -s "$repo_root/.lake" "$tree/.lake"
}

committed_sources_force() {
    local repo_root="$1" rev="$2" filter="${3:-}" src rel mod
    local lib="$repo_root/.lake/build/lib/lean"
    [[ -d "$lib" ]] || return 0
    while IFS= read -r src; do
        [[ -n "$src" ]] || continue
        rel="${src%.lean}"
        mod="${rel//\//.}"
        if [[ -n "$filter" ]] && ! grep -qxF "$mod" "$filter"; then
            continue
        fi
        rm -f "$lib/$rel".* 2>/dev/null
        printf '%s\n' "$mod"
    done < <(git -C "$repo_root" diff --name-only "$rev" -- '*.lean')
}

committed_sources_remove() {
    local repo_root="$1" tree="$2"
    [[ -n "$tree" ]] || return 0
    git -C "$repo_root" worktree remove --force "$tree" 2>/dev/null || rm -rf "$tree"
    git -C "$repo_root" worktree prune >/dev/null 2>&1
}

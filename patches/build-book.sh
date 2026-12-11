#!/usr/bin/env bash
# Build the single-page Verso book and ALWAYS post-process the HTML.
#
# The postprocess step is mandatory: it removes the <base href="./"> tag that
# Verso emits (and the search/redirect boilerplate). With a <base> present the
# browser resolves every #fragment ToC link against an absolute file:// location,
# so a printed PDF embeds non-portable bookmarks that open a webbrowser on each
# machine. Running postprocess after every render keeps the bookmarks internal
# and portable.
#
# Usage:  ./patches/build-book.sh
# Idempotent; safe to run multiple times.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

if [[ -x "$HOME/.elan/bin/lake" ]]; then
  export PATH="$HOME/.elan/bin:$PATH"
elif [[ -f "$ROOT/lean-toolchain" ]]; then
  # This workspace's elan has no bin/ shim; use the pinned toolchain directly.
  # `leanprover/lean4:v4.28.0` is stored as `leanprover--lean4---v4.28.0`.
  toolchain_dir="$HOME/.elan/toolchains/$(awk -F '[/:]' '{print $1 "--" $2 "---" $3}' \
    "$ROOT/lean-toolchain")"
  if [[ ! -x "$toolchain_dir/bin/lake" ]]; then
    for candidate in "$HOME"/.elan/toolchains/*/bin/lake; do
      [[ -x "$candidate" ]] && { toolchain_dir="$(dirname "$(dirname "$candidate")")"; break; }
    done
  fi
  [[ -x "$toolchain_dir/bin/lake" ]] && export PATH="$toolchain_dir/bin:$PATH"
fi

# The toolchain's bundled `cc` is a stub that execs the GCC wrapper it was built
# against.  In a nix workspace that store path is garbage-collected sooner or
# later, and then every object file and the final link fail with
# "cc: No such file or directory".  Probe it once; if it is dead, build a shim in
# .lake/ from the system compiler plus the toolchain's own libraries (the stub's
# one remaining job) and hand it to Lean through LEAN_CC.
lean_bin="$(dirname "$(command -v lean)")"
toolchain_lib="$lean_bin/../lib"
if [[ -x "$lean_bin/cc" ]] &&
   ! "$lean_bin/cc" -x c -o /dev/null - <<<'int main(void) { return 0; }' >/dev/null 2>&1; then
  # `cc` on PATH is that same broken stub, so probe each candidate.
  cc_bin=""
  for candidate in cc gcc clang; do
    path="$(command -v "$candidate" 2>/dev/null || true)"
    [[ -n "$path" ]] || continue
    if "$path" -x c -o /dev/null - <<<'int main(void) { return 0; }' >/dev/null 2>&1; then
      cc_bin="$path"
      break
    fi
  done
  if [[ -z "$cc_bin" ]]; then
    echo "error: the toolchain's cc is broken and no working C compiler is on PATH" >&2
    exit 1
  fi
  mkdir -p "$ROOT/.lake/cc-shim"
  printf '#!/bin/sh\nexec %s -L%s -Wl,-rpath,%s "$@"\n' \
    "$cc_bin" "$toolchain_lib" "$toolchain_lib" > "$ROOT/.lake/cc-shim/cc"
  chmod +x "$ROOT/.lake/cc-shim/cc"
  export LEAN_CC="$ROOT/.lake/cc-shim/cc"
  echo "note: toolchain cc is unusable; linking through $cc_bin with the toolchain libraries"
fi

./patches/apply-verso-patches.sh
lake build book
lake exe book
./patches/postprocess-html.sh

python3 - "$ROOT/_out/html-single/index.html" <<'PYEOF'
import sys
html = open(sys.argv[1], encoding="utf-8").read()
assert "<base" not in html, "postprocess failed to remove <base> tag"
assert html.count('href="#') > 0, "no fragment ToC links present"
print("OK: no <base>; fragment links present.")
PYEOF
echo "Book built: $ROOT/_out/html-single/index.html"
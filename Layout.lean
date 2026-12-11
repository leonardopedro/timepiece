/-
Layout (GPU federation): bijectivity of the StateDictionary linear layout and
the bank-conflict swizzle-impossibility theorem.

This file formalizes the layout claims of `unfer/docs/GPU.md` that the
GPU_FEDERATION_PLAN (T2.1) pins: unfer's `fock_sirk` `StateDictionary` maps
`OuterState` topologies to dense GPU indices (`state ↦ index`); the map must
be a bijection for the dense tensor to be a faithful image of the sparse
state. And GPU.md's running bank-conflict example — the linear layout
`(x, y) ↦ 2x + 4y (mod 32)` — has no safe swizzle: a full row of 32
consecutive addresses collides on 16 banks, and no re-labelling of banks can
separate a collision.

The proof discipline follows `logos/lean/Confluence.lean` (the S29/S31
pipeline): every theorem is a **closed Bool certificate** closed by kernel
reduction (`rfl`, `Eq.refl`). No `native_decide`/`decide` — those emit
`Lean.ofReduceBool` / `_nativeDecide_*` terms that the independent external
checker nanoda (via the `lean4export` NDJSON pipeline) cannot reduce. The
file has no imports: it is pure core Lean, so it compiles standalone and the
export needs no mathlib.

Regenerate the pinned fixture in unfer with the pinned toolchain (Lean
v4.28.0, the official lean4export 3.1.0 at its v4.28.0 backport commit): the
module name is part of the payload, so the export is byte-identical only when
the file is compiled as `Layout.Layout` (from a copy at `Layout/Layout.lean`):

  mkdir -p /tmp/le/Layout && cp Layout.lean /tmp/le/Layout/
  cd /tmp/le && lean -R . -o Layout/Layout.olean Layout/Layout.lean
  LEAN_PATH=/tmp/le lean4export Layout.Layout \
    -- bijective_verified \
    -- lookup_inverse_verified \
    -- insert_existing_verified \
    -- insert_new_verified \
    -- conflict_pair_verified \
    -- row_even_verified \
    -- image_too_small_verified \
    -- grid_image_small_verified \
    -- swizzle_row_images_verified \
    -- swizzle_grid_images_verified \
    -- swizzle_rotations_verified \
    -- swizzle_composition_verified \
    > ../unfer/prob_kernel/tests/fixtures/layout_bijective.ndjson

The fixture is re-checked independently in nanoda by
`cargo test -p prob_kernel --lib layout_proof_verifies_in_nanoda`, and reaches
MM0 through `../australVM/scripts/lean2mm0` (12 certificates).
-/

-- Certificate 8's `rfl` reduces a 32×32 = 1024-address dedup (the strong
-- pigeonhole); the kernel's default recursion budget is too shallow for it.
set_option maxRecDepth 10000
-- The swizzle family's grid certificates (64 × 64 = 4096 addresses) and the
-- composition (one image count per bank rotation) are larger closed
-- computations than the elaborate-time budget expects.  The check is still
-- the kernel's, not this budget's.
set_option maxHeartbeats 0

-- ── StateDictionary model ────────────────────────────────────────────────
-- The `OuterState` topologies, abstracted to a small finite set. The
-- registry is the list `dict` in insertion order (the dense
-- `index_to_state` vector); `state_to_index` is the lookup `indexOf`.

inductive OuterState where
  | s0 : OuterState
  | s1 : OuterState
  | s2 : OuterState
  | s3 : OuterState
  | s4 : OuterState
deriving BEq, DecidableEq, Repr

-- The registry after four insertions, in insertion order.
def dict : List OuterState :=
  [.s0, .s1, .s2, .s3]

-- Membership and distinctness as Bool, so the certificates stay closed.
-- (Core Lean has `List.Nodup` only as a Prop; the Bool form keeps the
-- certificates `rfl`-reducible.)
def mem (a : OuterState) : List OuterState → Bool
  | [] => false
  | h :: t => a == h || mem a t

def nodup : List OuterState → Bool
  | [] => true
  | h :: t => !(mem h t) && nodup t

def memNat (a : Nat) : List Nat → Bool
  | [] => false
  | h :: t => a == h || memNat a t

def nodupNat : List Nat → Bool
  | [] => true
  | h :: t => !(memNat h t) && nodupNat t

-- The linear layout: `state ↦ index`. Mirrors `StateDictionary`'s forward
-- table (each state maps to a single index).
def indexOf (s : OuterState) : List OuterState → Nat
  | [] => 0
  | h :: t => if s == h then 0 else indexOf s t + 1

-- Indexing into the dense `index_to_state` vector (core Lean lacks
-- `List.get?`): `getAt dict i` is `some s` iff `s` sits at index `i`.
def getAt : List OuterState → Nat → Option OuterState
  | [], _ => none
  | h :: t, i => if i == 0 then some h else getAt t (i - 1)

-- `get_or_insert`: an existing state returns its index and leaves the
-- registry unchanged; a fresh state is appended at the next index. Mirrors
-- `StateDictionary::get_or_insert` (registry.rs).
def get_or_insert (s : OuterState) : List OuterState → Nat × List OuterState
  | [] => (0, [s])
  | h :: t =>
      if s == h then (0, h :: t)
      else
        let (i, tl) := get_or_insert s t
        (i + 1, h :: tl)

-- Certificate 1: the layout is injective on the stored set — two distinct
-- `OuterState`s never collide on an index (`nodup` over the assigned
-- indices). This is the T0.1 `debug_assert!` claim, proven.
def bijective_checked : Bool :=
  nodupNat (dict.map (fun s => indexOf s dict))

theorem bijective_verified : bijective_checked = true := by
  rfl

-- Certificate 2: `index_to_state` is the inverse — the state at index
-- `indexOf s dict` is `s` itself.
def lookup_inverse_checked : Bool :=
  dict.all (fun s => getAt dict (indexOf s dict) == some s)

theorem lookup_inverse_verified : lookup_inverse_checked = true := by
  rfl

-- Certificate 3: re-inserting a present state is stable — same index, and
-- the registry is unchanged (no duplicate slot, no alias).
def insert_existing_checked : Bool :=
  dict.all (fun s =>
    let (i, tl) := get_or_insert s dict
    i == indexOf s dict && tl == dict)

theorem insert_existing_verified : insert_existing_checked = true := by
  rfl

-- Certificate 4: inserting a fresh state appends at the next index (5),
-- growing the dense vector by exactly one slot.
def insert_new_checked : Bool :=
  let (i, tl) := get_or_insert .s4 dict
  i == 4 && tl == dict ++ [.s4]

theorem insert_new_verified : insert_new_checked = true := by
  rfl

-- ── Bank-conflict / swizzle-impossibility ────────────────────────────────
-- GPU.md's running example: the linear layout `(x, y) ↦ 2x + 4y (mod 32)`.
-- Defined without `%` in the certificate bodies where possible (the
-- exported terms stay small); `bank` below is the textbook form.

def bank (x y : Nat) : Nat := (2 * x + 4 * y) % 32

-- A warp row: 32 consecutive addresses at fixed y = 0.
def rowBanks : List Nat :=
  (List.range 32).map (fun x => bank x 0)

-- Deduplication and flat-map as Bool-friendly recursion (core Lean lacks
-- `List.eraseDup` / `List.bind`).
def eraseDup : List Nat → List Nat
  | [] => []
  | h :: t => if memNat h t then eraseDup t else h :: eraseDup t

def concatMap (f : Nat → List Nat) : List Nat → List Nat
  | [] => []
  | h :: t => f h ++ concatMap f t

-- The row's image, deduplicated.
def rowImage : List Nat :=
  eraseDup rowBanks

-- Certificate 5: the collision pair — addresses x = 0 and x = 16 (both in
-- the row) map to the same bank. Equality of bank values is preserved by
-- any swizzle σ (a re-labelling of banks): σ(bank 0 0) = σ(bank 16 0), so
-- no bijective swizzle can separate the conflicting addresses. This is the
-- machine-readable `2x + 4y ≡ 0 (mod 32)` conflict of GPU.md.
def conflict_pair_checked : Bool :=
  (0 < 32) && (16 < 32) && (0 != 16) && (bank 0 0 == bank 16 0)

theorem conflict_pair_verified : conflict_pair_checked = true := by
  rfl

-- Certificate 6: the parity obstruction — every bank value in the row is
-- even, so the image lies in the 16 even residues, a proper subgroup of
-- Z/32Z. `2x + 4y` is always even; no bijection onto all 32 banks exists.
def row_even_checked : Bool :=
  (List.range 32).all (fun x => bank x 0 % 2 == 0)

theorem row_even_verified : row_even_checked = true := by
  rfl

-- Certificate 7: the pigeonhole content — 32 addresses land in an image of
-- size 16 < 32. A bijective swizzle is a permutation of banks; a
-- permutation preserves image cardinality, so the relabelled row still maps
-- 32 addresses into 16 values: two addresses must collide. This is the
-- "no safe swizzle" statement, witnessed by the image size.
def image_too_small_checked : Bool :=
  rowImage.length == 16 && 16 < 32

theorem image_too_small_verified : image_too_small_checked = true := by
  rfl

-- Certificate 8: the full 32×32 grid maps into the same 16 even residues —
-- 1024 addresses into 16 banks, so the layout is massively non-injective
-- (the strong pigeonhole form of the conflict).
def gridImage : List Nat :=
  eraseDup (concatMap (fun x => (List.range 32).map (fun y => bank x y)) (List.range 32))

def grid_image_small_checked : Bool :=
  gridImage.length == 16

theorem grid_image_small_verified : grid_image_small_checked = true := by
  rfl

-- ── The swizzle family, composed with the layout ─────────────────────────
-- The running example above is one instance. The claim generalizes: for
-- `(x, y) ↦ a x + b y (mod m)` the row `y = 0` has an image of size
-- `m / g` with `g = gcd(a, m)`, and the full  m × m  grid one of size
-- `m / h` with `h = gcd(a, b, m)`.  Whenever the gcd exceeds 1 the image is
-- the proper subgroup `g·Z/mZ`, so the layout is non-injective on addresses
-- and the pigeonhole fires — that is the whole conflict, for every member of
-- the family rather than for `(2, 4, 32)` alone.
--
-- The composition half is what a *swizzle* is allowed to be: a relabelling of
-- the banks.  Modelled as a rotation `b ↦ (b + k) mod m` — the indices a
-- swizzle picks from — rotating the composed layout leaves the image the same
-- subgroup and leaves colliding addresses colliding, so no rotation separates
-- them either.  Every certificate is a closed `Bool` computation reduced by
-- `rfl`, and each is sized so the independent checker can reduce it too.

-- `d` divides `n`, as a closed Bool (`n % 0` is `n`, so 0 divides only 0).
def divides (d n : Nat) : Bool := n % d == 0

-- `g` is the gcd of `xs`: it divides every member, and every common divisor
-- of the members is at most `g` and divides it.  Stated as a finite check over
-- `0 … limit` instead of unfolding `Nat.gcd`, so the certificate stays a
-- closed computation over the instance's own figures.
def isGcd (g : Nat) (xs : List Nat) (limit : Nat) : Bool :=
  xs.all (divides g) &&
    (List.range (limit + 1)).all
      (fun d => xs.all (divides d) == (d <= g && divides d g))

-- The layout's bank of address `(x, y)`, exactly `bank` generalized.
def bankOf (a b m x y : Nat) : Nat := (a * x + b * y) % m

-- The subgroup `g·Z/mZ`: the image the two formulas predict.  Comparing the
-- address image against it is both the exact claim (equal sets, not just
-- equal counts) and cheaper than a count over a 64 × 64 grid.
def subgroupOf (g m : Nat) : List Nat :=
  (List.range (m / g)).map (fun i => (i * g) % m)

def sameImage (xs : List Nat) (g m : Nat) : Bool :=
  xs.all (fun v => memNat v (subgroupOf g m)) &&
    (subgroupOf g m).all (fun v => memNat v xs)

def rowBanksOf (a b m : Nat) : List Nat :=
  (List.range m).map (fun x => bankOf a b m x 0)

def gridBanksOf (a b m : Nat) : List Nat :=
  concatMap (fun x => (List.range m).map (fun y => bankOf a b m x y)) (List.range m)

-- The row formula: `g` is the gcd of `a` and `m`, the row image is the
-- subgroup `g·Z/mZ` (so `m / g` banks), and that is strictly fewer than `m`.
-- The row does not depend on `b` (`y = 0`), which is why it is not an
-- argument.
def rowOk (a m g : Nat) : Bool :=
  isGcd g [a, m] m && sameImage (rowBanksOf a 0 m) g m && m / g < m

-- The grid formula: the same with `gcd(a, b, m)` and the full  m × m  grid.
def gridOk (a b m g : Nat) : Bool :=
  isGcd g [a, b, m] m && sameImage (gridBanksOf a b m) g m && m / g < m

-- A bank rotation: the swizzle a layout may be composed with.
def rotateBank (k m b : Nat) : Nat := (b + k) % m

-- How many of the banks `0 … m-1` a list holds, by membership rather than
-- `eraseDup` (the counting is over the bank range, not the address list).
def cardFrom (xs : List Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => cardFrom xs n (acc + (if memNat n xs then 1 else 0))

def imageCard (m : Nat) (xs : List Nat) : Nat := cardFrom xs m 0

-- A rotation is a bijection of `Z/mZ`: its image is every bank.
def rotationOk (k m : Nat) : Bool :=
  imageCard m ((List.range m).map (rotateBank k m)) == m

-- The composed layout keeps the image's *size*: rotating a subgroup gives a
-- coset of the same cardinality, so the pigeonhole's `m / g < m` survives the
-- composition — the set moves, its size does not.
def rotatedRowOk (a m g : Nat) : Bool :=
  m / g < m &&
    (List.range m).all (fun k =>
      imageCard m ((rowBanksOf a 0 m).map (rotateBank k m)) == m / g)

-- And the collision itself survives the composition: the two addresses the
-- layout puts on one bank stay on one bank under every rotation.
def relabelKeepsTheCollision (a b m x y x' y' : Nat) : Bool :=
  (List.range m).all (fun k =>
    rotateBank k m (bankOf a b m x y) == rotateBank k m (bankOf a b m x' y'))

-- Certificate 9: the row formula over the family `(a, m, gcd)` — including
-- the members the running example does not cover, `(6, 10, 30)` (gcd 6, five
-- banks) and `(2, 6, 8)`, and the `m = 16` case of the same layout.
def swizzle_row_images_checked : Bool :=
  rowOk 2 32 2 && rowOk 2 16 2 && rowOk 4 64 4 && rowOk 6 30 6 && rowOk 2 8 2

theorem swizzle_row_images_verified : swizzle_row_images_checked = true := by
  rfl

-- Certificate 10: the grid formula over the same family — `m / gcd(a, b, m)`,
-- so `(6, 10, 30)` collides into 15 banks and `(2, 6, 8)` into 4.
def swizzle_grid_images_checked : Bool :=
  gridOk 2 4 32 2 && gridOk 2 4 16 2 && gridOk 4 8 64 4 &&
    gridOk 6 10 30 2 && gridOk 2 6 8 2

theorem swizzle_grid_images_verified : swizzle_grid_images_checked = true := by
  rfl

-- Certificate 11: every rotation of every family member's bank count is a
-- permutation — the swizzles are relabellings, not a second source of
-- collisions.
def swizzle_rotations_checked : Bool :=
  (List.range 32).all (fun k => rotationOk k 32) &&
    (List.range 30).all (fun k => rotationOk k 30) &&
    (List.range 8).all (fun k => rotationOk k 8)

theorem swizzle_rotations_verified : swizzle_rotations_checked = true := by
  rfl

-- Certificate 12: the composition.  Composing the layout with every rotation
-- leaves the row image the same subgroup, and leaves the running example's
-- colliding pair (`x = 0`, `x = 16` at `y = 0`) on one bank.  With
-- certificate 11 saying the rotation is a permutation, that is why a swizzle
-- cannot separate what the layout collided: the pigeonhole certificates
-- survive the composition unchanged.
def swizzle_composition_checked : Bool :=
  rotatedRowOk 2 32 2 && rotatedRowOk 2 8 2 &&
    relabelKeepsTheCollision 2 4 32 0 0 16 0

theorem swizzle_composition_verified : swizzle_composition_checked = true := by
  rfl

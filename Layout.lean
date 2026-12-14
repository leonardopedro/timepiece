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
pipeline): ten of the twelve theorems are **closed Bool certificates** closed
by kernel reduction (`rfl`, `Eq.refl`); the two formulas (`row_image_eq`,
`grid_image_eq`) are general theorems over every `(a, b, m)` with `0 < m`,
proved from core `Nat` lemmas. No `native_decide`/`decide` — those emit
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
    -- row_image_eq \
    -- grid_image_eq \
    -- swizzle_rotations_verified \
    -- swizzle_composition_verified \
    > ../unfer/prob_kernel/tests/fixtures/layout_bijective.ndjson

The fixture is re-checked independently in nanoda by
`cargo test -p prob_kernel --lib layout_proof_verifies_in_nanoda`, and reaches
MM0 through `../australVM/scripts/lean2mm0` (10 certificates: the ten closed
Bool reductions. `row_image_eq` and `grid_image_eq` are in the export and
nanoda-checked, but are not certificates — the emitter re-derives closed Bool
reductions only, and `cic.mm0`'s `teq` layer has no induction — so the artifact
names them on its generated `-- not-certified:` line instead of dropping them).
-/

-- Certificate 8's `rfl` reduces a 32×32 = 1024-address dedup (the strong
-- pigeonhole); the kernel's default recursion budget is too shallow for it.
set_option maxRecDepth 10000
-- The composition certificate (one image count per bank rotation) and the
-- general formulas' Euclid-style induction are larger than the elaborate-time
-- budget expects.  The checks are still the kernel's, not this budget's.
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
-- them either.  Certificates 11 and 12 are closed `Bool` computations
-- reduced by `rfl`; certificates 9 and 10 are the general formulas above.

-- The layout's bank of address `(x, y)`, exactly `bank` generalized.
def bankOf (a b m x y : Nat) : Nat := (a * x + b * y) % m

-- The row of addresses at `y = 0`, used by the composition certificate.
def rowBanksOf (a b m : Nat) : List Nat :=
  (List.range m).map (fun x => bankOf a b m x 0)

-- ── The two formulas, for every `(a, b, m)` ──────────────────────────────
-- Certificates 9 and 10 are not closed computations: they are proved for all
-- `a, b, m` with `0 < m`, in the tradition of the rest of the file (core
-- `Nat` only, so it still has no imports).  The ingredient is Euclid's
-- recursion: a unit modulo `m` has an inverse (`coprime_inv`), so
-- multiplication by it permutes the residues (`coprime_mul_surj`).

-- `gcd (a % m) m = gcd a m`.
theorem gcd_mod_left (a m : Nat) : Nat.gcd (a % m) m = Nat.gcd a m := by
  rw [← Nat.gcd_rec m a, Nat.gcd_comm m a]

-- If `m u ≡ 1 (mod r)`, then `r` has an inverse modulo `m`.
theorem invStep (m r : Nat) (hm : 0 < m) (hr : 0 < r)
    (hex : ∃ u, (m * u) % r = 1 % r) :
    ∃ v, (r * v) % m = 1 % m := by
  obtain ⟨u, hu⟩ := hex
  rcases Nat.lt_or_ge m 2 with hm1 | hm2
  · rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · subst hm0
      exact absurd hm (Nat.lt_irrefl 0)
    · have hm1' : m = 1 := by omega
      subst hm1'
      exact ⟨0, by simp⟩
  · rcases Nat.lt_or_ge r 2 with hr1 | hr2
    · have hr1' : r = 1 := by omega
      subst hr1'
      have hv : (1 * 1) % m = 1 % m := by rw [Nat.one_mul]
      exact ⟨1, hv⟩
    · have hone : 1 % r = 1 := Nat.mod_eq_of_lt (by omega)
      have hmur : (m * u) % r = 1 := by rw [hu, hone]
      have hdm := Nat.div_add_mod (m * u) r
      rw [hmur] at hdm
      have hmu_eq : m * u = r * ((m * u) / r) + 1 := by omega
      have hu1 : 1 ≤ u := by
        rcases Nat.eq_zero_or_pos u with hu0 | hu0
        · rw [hu0, Nat.mul_zero] at hmu_eq; omega
        · exact hu0
      have hkmod : ((m * u) / r) % m ≠ 0 := by
        intro hz
        have hdvd : m ∣ (m * u) / r := Nat.dvd_of_mod_eq_zero hz
        obtain ⟨j, hj⟩ := hdvd
        rw [hj] at hmu_eq
        have hdvd1 : m ∣ 1 := by
          rw [Nat.dvd_add_iff_right (Nat.dvd_mul_right m (r * j))]
          have heq : m * (r * j) + 1 = m * u := by
            rw [hmu_eq]; ac_rfl
          rw [heq]
          exact Nat.dvd_mul_right m u
        have := Nat.le_of_dvd (by omega) hdvd1
        omega
      have hh : (r * (((m * u) / r) % m)) % m = m - 1 := by
        have h1 : (r * (((m * u) / r) % m)) % m =
            (r * ((m * u) / r)) % m := by
          rw [Nat.mul_mod_mod]
        have h2 : r * ((m * u) / r) = m * u - 1 := by omega
        have h3 : (m * u - 1) % m = m - 1 := by
          have hu_eq : m * u = m * (u - 1) + m := by
            calc m * u = m * ((u - 1) + 1) := by rw [Nat.sub_add_cancel hu1]
              _ = m * (u - 1) + m := by rw [Nat.mul_add, Nat.mul_one]
          have h4 : m * u - 1 = (m - 1) + m * (u - 1) := by
            rw [hu_eq, Nat.add_sub_assoc (by omega), Nat.add_comm]
          rw [h4, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2, h3]
      have htlt : ((m * u) / r) % m < m := Nat.mod_lt _ hm
      have hvt : (m - ((m * u) / r) % m) + ((m * u) / r) % m = m := by
        omega
      have hsum : r * (m - ((m * u) / r) % m) +
          r * (((m * u) / r) % m) = r * m := by
        rw [← Nat.mul_add, hvt]
      have hzero : (r * (m - ((m * u) / r) % m) +
          r * (((m * u) / r) % m)) % m = 0 := by
        rw [hsum, Nat.mul_comm r m]; exact Nat.mul_mod_right m r
      have hadd : (r * (m - ((m * u) / r) % m) +
          r * (((m * u) / r) % m)) % m =
          ((r * (m - ((m * u) / r) % m)) % m + (m - 1)) % m := by
        rw [Nat.add_mod, hh]
      rw [hadd] at hzero
      have hw : (r * (m - ((m * u) / r) % m)) % m = 1 := by
        have hdvd : m ∣ (r * (m - ((m * u) / r) % m)) % m + (m - 1) :=
          Nat.dvd_of_mod_eq_zero hzero
        have hlt : (r * (m - ((m * u) / r) % m)) % m < m :=
          Nat.mod_lt _ hm
        have hgpos : 0 < (r * (m - ((m * u) / r) % m)) % m := by
          rcases Nat.eq_zero_or_pos
            ((r * (m - ((m * u) / r) % m)) % m) with h0 | h0
          · exfalso
            rw [h0, Nat.zero_add] at hzero
            have hd : m ∣ m - 1 := Nat.dvd_of_mod_eq_zero hzero
            have := Nat.le_of_dvd (by omega) hd
            omega
          · exact h0
        have hg1 : (r * (m - ((m * u) / r) % m)) % m - 1 = 0 := by
          have hsplit : (r * (m - ((m * u) / r) % m)) % m + (m - 1) =
              ((r * (m - ((m * u) / r) % m)) % m - 1) + m := by omega
          rw [hsplit] at hdvd
          have hdvd2 : m ∣ (r * (m - ((m * u) / r) % m)) % m - 1 :=
            (Nat.dvd_add_iff_left (Nat.dvd_refl m)).2 hdvd
          rcases Nat.eq_zero_or_pos
            ((r * (m - ((m * u) / r) % m)) % m - 1) with h0 | h0
          · exact h0
          · have := Nat.le_of_dvd h0 hdvd2
            omega
        omega
      exact ⟨m - ((m * u) / r) % m,
        by rw [hw, Nat.mod_eq_of_lt (by omega)]⟩

-- A unit modulo `m` has an inverse, by Euclid's recursion on `m`.
theorem coprime_inv (m a : Nat) (h : Nat.gcd a m = 1) :
    ∃ u, (a * u) % m = 1 % m := by
  induction m using Nat.strongRecOn generalizing a with
  | ind m ih =>
    rcases Nat.lt_or_ge m 2 with hm | hm
    · rcases Nat.eq_zero_or_pos m with hm0 | hm1
      · subst hm0
        have ha1 : a = 1 := by simpa using h
        subst ha1
        exact ⟨1, by simp⟩
      · have hm1' : m = 1 := by omega
        subst hm1'
        exact ⟨0, by simp⟩
    · have hmpos : 0 < m := by omega
      have hrlt : a % m < m := Nat.mod_lt _ hmpos
      have hg : Nat.gcd (a % m) m = 1 := by rw [gcd_mod_left]; exact h
      rcases Nat.eq_zero_or_pos (a % m) with hr0 | hrpos
      · have hdvd : m ∣ a := Nat.dvd_of_mod_eq_zero hr0
        have hgm : Nat.gcd a m = m := Nat.gcd_eq_right hdvd
        have hm1 : m = 1 := hgm.symm.trans h
        exact absurd hm1 (by omega)
      · have hex : ∃ u, (m * u) % (a % m) = 1 % (a % m) := by
          obtain ⟨u, hu⟩ := ih (a % m) hrlt (m % (a % m))
            (by rw [← Nat.gcd_rec]; exact hg)
          refine ⟨u, ?_⟩
          rw [Nat.mod_mul_mod] at hu
          exact hu
        obtain ⟨v, hv⟩ := invStep m (a % m) hmpos hrpos hex
        have ha : a = (a / m) * m + (a % m) := by
          rw [Nat.mul_comm, Nat.div_add_mod]
        refine ⟨v, ?_⟩
        rw [ha, Nat.add_mul]
        rw [show a / m * m * v = m * (a / m * v) by ac_rfl]
        rw [Nat.add_comm, Nat.add_mul_mod_self_left]
        exact hv

-- Multiplication by a unit is surjective on the residues.
theorem coprime_mul_surj (m a : Nat) (h : Nat.gcd a m = 1) (i : Nat) :
    ∃ x, (a * x) % m = i % m := by
  obtain ⟨u, hu⟩ := coprime_inv m a h
  refine ⟨i * u, ?_⟩
  have : a * (i * u) = i * (a * u) := by ac_rfl
  rw [this, ← Nat.mul_mod_mod, hu]
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · subst hm0; simp
  · rcases Nat.lt_or_ge m 2 with hm1 | hm2
    · have hm1' : m = 1 := by omega
      subst hm1'; exact (Nat.mod_one i).symm
    · rw [show 1 % m = 1 from Nat.mod_eq_of_lt (by omega), Nat.mul_one]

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

-- Certificate 9: the row formula for every `(a, m)` with `0 < m`.  The
-- image of `x ↦ a x (mod m)` is exactly the subgroup `g·Z/mZ`, with
-- `g = gcd a m`, so its `m / g` values are the multiples of `g` reduced mod
-- `m`.  (`m / g < m` whenever `g > 1`, by `Nat.div_lt_self`, which is the
-- pigeonhole the Bool instances used to check.)
theorem row_image_eq (a m : Nat) (hm : 0 < m) (v : Nat) :
    (∃ x, (a * x) % m = v) ↔
      ∃ i, i < m / Nat.gcd a m ∧ v = (Nat.gcd a m * i) % m := by
  have hgpos : 0 < Nat.gcd a m :=
    Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right a m) hm
  constructor
  · rintro ⟨x, rfl⟩
    have hdvd : Nat.gcd a m ∣ (a * x) % m :=
      (Nat.dvd_mod_iff (Nat.gcd_dvd_right a m)).2
        (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left a m) x)
    refine ⟨(a * x) % m / Nat.gcd a m, ?_, ?_⟩
    · have hlt : (a * x) % m < m := Nat.mod_lt _ hm
      have hmul := Nat.div_mul_cancel hdvd
      have hmeq := Nat.div_mul_cancel (Nat.gcd_dvd_right a m)
      have hcmp : (a * x) % m / Nat.gcd a m * Nat.gcd a m <
          (m / Nat.gcd a m) * Nat.gcd a m := by
        rw [hmul, hmeq]
        exact hlt
      rcases Nat.lt_or_ge ((a * x) % m / Nat.gcd a m) (m / Nat.gcd a m) with h | h
      · exact h
      · exact absurd (Nat.mul_le_mul_right (Nat.gcd a m) h)
          (Nat.not_le_of_gt hcmp)
    · have hcancel : (a * x) % m / Nat.gcd a m * Nat.gcd a m = (a * x) % m :=
        Nat.div_mul_cancel hdvd
      rw [Nat.mul_comm (Nat.gcd a m), hcancel,
        Nat.mod_eq_of_lt (Nat.mod_lt _ hm)]
  · rintro ⟨i, hi, rfl⟩
    have hcop : Nat.Coprime (a / Nat.gcd a m) (m / Nat.gcd a m) :=
      Nat.coprime_div_gcd_div_gcd hgpos
    obtain ⟨x, hx⟩ := coprime_mul_surj (m / Nat.gcd a m) (a / Nat.gcd a m) hcop i
    refine ⟨x, ?_⟩
    have hx' : (a / Nat.gcd a m * x) % (m / Nat.gcd a m) = i := by
      rw [hx, Nat.mod_eq_of_lt hi]
    have haeq : a = a / Nat.gcd a m * Nat.gcd a m :=
      (Nat.div_mul_cancel (Nat.gcd_dvd_left a m)).symm
    have hmeq : m = m / Nat.gcd a m * Nat.gcd a m :=
      (Nat.div_mul_cancel (Nat.gcd_dvd_right a m)).symm
    have hax : a * x = (a / Nat.gcd a m * x) * Nat.gcd a m := by
      conv =>
        lhs
        rw [haeq]
      ac_rfl
    have hmul : m / Nat.gcd a m * Nat.gcd a m = m :=
      Nat.div_mul_cancel (Nat.gcd_dvd_right a m)
    have hq := Nat.div_add_mod (a / Nat.gcd a m * x) (m / Nat.gcd a m)
    have hkey : (a / Nat.gcd a m * x) * Nat.gcd a m =
        m * ((a / Nat.gcd a m * x) / (m / Nat.gcd a m)) +
          ((a / Nat.gcd a m * x) % (m / Nat.gcd a m)) * Nat.gcd a m := by
      calc (a / Nat.gcd a m * x) * Nat.gcd a m
          = ((m / Nat.gcd a m) * ((a / Nat.gcd a m * x) / (m / Nat.gcd a m)) +
              (a / Nat.gcd a m * x) % (m / Nat.gcd a m)) * Nat.gcd a m := by
            rw [hq]
        _ = ((m / Nat.gcd a m) * ((a / Nat.gcd a m * x) / (m / Nat.gcd a m))) *
              Nat.gcd a m +
            ((a / Nat.gcd a m * x) % (m / Nat.gcd a m)) * Nat.gcd a m := by
            rw [Nat.add_mul]
        _ = m * ((a / Nat.gcd a m * x) / (m / Nat.gcd a m)) +
            ((a / Nat.gcd a m * x) % (m / Nat.gcd a m)) * Nat.gcd a m := by
            rw [Nat.mul_assoc,
              Nat.mul_comm ((a / Nat.gcd a m * x) / (m / Nat.gcd a m))
                (Nat.gcd a m),
              ← Nat.mul_assoc, hmul]
    have hrlt : ((a / Nat.gcd a m * x) % (m / Nat.gcd a m)) * Nat.gcd a m < m := by
      have hdivpos : 0 < m / Nat.gcd a m :=
        Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_right a m)) hgpos
      have h1 := Nat.mul_lt_mul_of_pos_right
        (Nat.mod_lt (a / Nat.gcd a m * x) hdivpos) hgpos
      exact Nat.lt_of_lt_of_eq h1 hmul
    have hL : (a * x) % m =
        ((a / Nat.gcd a m * x) % (m / Nat.gcd a m)) * Nat.gcd a m := by
      calc (a * x) % m
          = ((a / Nat.gcd a m * x) * Nat.gcd a m) % m := by rw [hax]
        _ = (m * ((a / Nat.gcd a m * x) / (m / Nat.gcd a m)) +
              ((a / Nat.gcd a m * x) % (m / Nat.gcd a m)) * Nat.gcd a m) % m := by
            rw [hkey]
        _ = (((a / Nat.gcd a m * x) % (m / Nat.gcd a m)) * Nat.gcd a m) % m := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_left]
        _ = ((a / Nat.gcd a m * x) % (m / Nat.gcd a m)) * Nat.gcd a m :=
            Nat.mod_eq_of_lt hrlt
    rw [hL, hx']
    have hlt : Nat.gcd a m * i < m := by
      have h1 := Nat.mul_lt_mul_of_pos_left hi hgpos
      rw [Nat.mul_comm (Nat.gcd a m) (m / Nat.gcd a m)] at h1
      exact Nat.lt_of_lt_of_eq h1 hmeq.symm
    rw [Nat.mod_eq_of_lt hlt]
    ac_rfl

-- Swapping the two coefficients.
theorem swap_coeff (m a b X Y : Nat) :
    ∃ A B : Nat, (a * A + b * B) % m = (b * X + a * Y) % m :=
  ⟨Y, X, by rw [Nat.add_comm]⟩

-- Fold a value of `(a % b, b)` back into a value of `(a, b)`.
theorem step_swap (m a b X Y : Nat) (hm : 0 < m) :
    ∃ A B : Nat, (a * A + b * B) % m = ((a % b) * X + b * Y) % m := by
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    exact ⟨X, 0, by simp⟩
  · let k := (a / b) * X
    have hk : k + (m - k % m) = m * (k / m + 1) := by
      have hle : k % m ≤ m := Nat.le_of_lt (Nat.mod_lt _ hm)
      calc k + (m - k % m)
          = (m * (k / m) + k % m) + (m - k % m) := by rw [Nat.div_add_mod k m]
        _ = m * (k / m) + (k % m + (m - k % m)) := by rw [Nat.add_assoc]
        _ = m * (k / m) + m := by rw [Nat.add_sub_of_le hle]
        _ = m * (k / m + 1) := by rw [Nat.mul_add, Nat.mul_one]
    have haX : a * X = b * k + (a % b) * X := by
      calc a * X = (b * (a / b) + a % b) * X := by rw [Nat.div_add_mod a b]
        _ = b * k + (a % b) * X := by rw [Nat.add_mul, Nat.mul_assoc]
    refine ⟨X, Y + (m - k % m), ?_⟩
    rw [haX, Nat.mul_add]
    rw [show b * k + (a % b) * X + (b * Y + b * (m - k % m))
        = ((a % b) * X + b * Y) + (b * k + b * (m - k % m)) by ac_rfl]
    rw [← Nat.mul_add, hk]
    rw [← Nat.mul_assoc, Nat.mul_comm b m, Nat.mul_assoc]
    exact Nat.add_mul_mod_self_left _ m _

-- Two coefficients with the same modulus: any multiple of `gcd a b` is a value.
theorem two_coeff_emod_aux (m : Nat) (hm : 0 < m) :
    ∀ n, ∀ a b : Nat, a + b = n → ∀ z : Nat,
      ∃ X Y : Nat, (a * X + b * Y) % m = (Nat.gcd a b * z) % m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hab z
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      exact ⟨0, z, by simp⟩
    · rcases Nat.eq_zero_or_pos b with hb | hb
      · subst hb
        exact ⟨z, 0, by simp⟩
      · rcases Nat.lt_or_ge a b with hltab | hge
        · have hlt : b % a + a < n := by
            have h1 := Nat.mod_lt b ha
            have h2 : b % a < b := Nat.lt_trans h1 hltab
            omega
          obtain ⟨X, Y, hXY⟩ := ih (b % a + a) hlt (b % a) a rfl z
          have hg : Nat.gcd (b % a) a = Nat.gcd a b := (Nat.gcd_rec a b).symm
          rw [hg] at hXY
          obtain ⟨A, B, hAB⟩ := step_swap m b a X Y hm
          obtain ⟨A', B', hsw⟩ := swap_coeff m a b A B
          exact ⟨A', B', hsw.trans (hAB.trans hXY)⟩
        · have hlt : a % b + b < n := by
            have h1 := Nat.mod_lt a hb
            have h2 : a % b < a := Nat.lt_of_lt_of_le h1 hge
            omega
          obtain ⟨X, Y, hXY⟩ := ih (a % b + b) hlt (a % b) b rfl z
          have hg : Nat.gcd (a % b) b = Nat.gcd a b := by
            rw [Nat.gcd_comm a b, Nat.gcd_rec b a]
          rw [hg] at hXY
          obtain ⟨A, B, hAB⟩ := step_swap m a b X Y hm
          exact ⟨A, B, hAB.trans hXY⟩

theorem two_coeff_emod (m : Nat) (hm : 0 < m) (a b z : Nat) :
    ∃ X Y : Nat, (a * X + b * Y) % m = (Nat.gcd a b * z) % m :=
  two_coeff_emod_aux m hm (a + b) a b rfl z

-- Certificate 10: the grid formula for every `(a, b, m)` with `0 < m`.  The
-- image of `(x, y) ↦ a x + b y (mod m)` is the subgroup `h·Z/mZ` with
-- `h = gcd (gcd a b) m` — so the full `m × m` grid lands in `m / h` banks.
-- The reduction to the row formula is `x ↦ (gcd a b) x`, and the two-coefficient
-- lemma is what makes every multiple of `gcd a b` attainable without a Bézout
-- identity (Euclid's recursion folds the coefficients, `step_swap`).
theorem grid_image_eq (a b m : Nat) (hm : 0 < m) (v : Nat) :
    (∃ x y, (a * x + b * y) % m = v) ↔
      ∃ i, i < m / Nat.gcd (Nat.gcd a b) m ∧
        v = (Nat.gcd (Nat.gcd a b) m * i) % m := by
  constructor
  · rintro ⟨x, y, rfl⟩
    have hsum : Nat.gcd a b * ((a / Nat.gcd a b) * x +
        (b / Nat.gcd a b) * y) = a * x + b * y := by
      rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc,
        Nat.mul_div_cancel' (Nat.gcd_dvd_left a b),
        Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]
    exact (row_image_eq (Nat.gcd a b) m hm ((a * x + b * y) % m)).1
      ⟨(a / Nat.gcd a b) * x + (b / Nat.gcd a b) * y, by rw [hsum]⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨z, hz⟩ :=
      (row_image_eq (Nat.gcd a b) m hm
        (Nat.gcd (Nat.gcd a b) m * i % m)).2 ⟨i, hi, rfl⟩
    obtain ⟨X, Y, hXY⟩ := two_coeff_emod m hm a b z
    exact ⟨X, Y, hXY.trans hz⟩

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

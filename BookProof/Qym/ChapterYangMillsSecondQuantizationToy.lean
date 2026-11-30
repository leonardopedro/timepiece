import BookProof.Qym.ChapterYangMillsOccupationToy

/-!
# Second quantization and the occupation-number operator, in the toy case

`BookProof.OccupationToy.sectorIsometry` identifies the `n`-particle sector of the toy Fock
space with `ℓ²` of the `n + 1` occupation numbers `(k, n - k)`.  This module proves that the
identification is not merely an isometry of abstract spaces: it carries the second
quantization of a diagonal one-particle operator to the diagonal operator on the occupation
model that multiplies the `k`-th occupation state by the product of the one-particle
eigenvalues over the labels of the state, i.e. by `lam 0 ^ k * lam 1 ^ (n - k)`.

## Contents

* `diagWeight lam f` — the eigenvalue product `∏ j, lam (f j)` of a label family.
* `prod_diagWeight` — on two labels that product is `lam 0 ^ occ f * lam 1 ^ (n - occ f)`.
* `dGammaDiag lam` — the product-type second quantization of the diagonal one-particle
  operator with eigenvalues `lam`, defined on the `n`-particle tensor power by its eigenvalues
  on the tensor-power basis (`dGammaDiag_powVec`).
* `dGammaDiag_occVec` — its eigenvalue on the occupation states; the point of the proof is
  that `prod_diagWeight` is constant on the fibre of an occupation, so the eigenvalue can be
  read off the occupation number `k` alone.
* `occWeightFun`, `occDiag` — the corresponding diagonal operator on the occupation model
  `ℓ²(Fin (n+1))`, and `occDiag_basisFun` its value on the coordinate basis.
* **`sectorIsometry_dGamma`** — as linear maps, `sectorIsometry` conjugates `occDiag` into
  `dGammaDiag`; `sectorIsometry_intertwines` is the pointwise form.
* `occNumber`, `occNumber_eq` — the occupation-number weight `k + (n - k)`, which is `n`.
* **`sectorIsometry_numberOp`** — the occupation-number operator on the occupation model is
  carried to the particle-number (degree) operator `n • id` on the sector.

## Honest boundary

What is quantised here is the *product* form `Γ(A)`, whose eigenvalue on a label family is
the product of the one-particle eigenvalues.  The *sum* form `dΓ(A) = ∑ᵢ A` acting in one
slot at a time — the form in which the number operator is usually written — is not
formalised for the nested tensor presentation `E ⊗ (E ⊗ (⋯ ⊗ ℂ))`; the number operator is
instead identified with the degree operator `n • id`, which is what `dΓ(1)` equals on the
`n`-particle sector.  Nothing here instantiates at the `99`-mode QYM space, for the reason
recorded in the module header of `BookProof.OccupationToy`: that space has no orthonormal
basis.

Nothing is assumed: the module contains no `axiom` and no `sorry`.
-/

namespace BookProof.SecondQuantToy

open scoped TensorProduct
open BookProof.TensorCore BookProof.TensorPerm BookProof.TensorOnb BookProof.OccupationToy
open BookProof.PermSector BookProof.ReducedEsa

noncomputable section

variable (Hs : BookProof.TensorCore.IPSpace) (b : OrthonormalBasis (Fin 2) ℂ Hs.carrier)

/-- **The eigenvalue product** of a label family under a diagonal one-particle operator with
eigenvalues `lam`. -/
def diagWeight (lam : Fin 2 → ℂ) {n : ℕ} (f : Fin n → Fin 2) : ℂ :=
  ∏ j : Fin n, lam (f j)

/-- **The eigenvalue product depends only on the occupation number.**  Grouping the `n`
factors by which label they carry turns the product into the two powers `lam 0 ^ occ f` and
`lam 1 ^ (n - occ f)`; the second exponent is `n - occ f` because the two occupations add
up to `n`. -/
theorem prod_diagWeight (lam : Fin 2 → ℂ) {n : ℕ} (f : Fin n → Fin 2) :
    diagWeight lam f = lam 0 ^ occ f * lam 1 ^ (n - occ f) := by
  classical
  rw [diagWeight,
    ← Finset.prod_fiberwise (Finset.univ : Finset (Fin n)) (fun j => f j) (fun j => lam (f j)),
    Fin.prod_univ_two]
  have h0 : (∏ j ∈ Finset.univ.filter (fun j : Fin n => f j = 0), lam (f j)) = lam 0 ^ occ f := by
    rw [Finset.prod_congr rfl ?_, Finset.prod_const]
    · rfl
    intro j hj
    rw [(Finset.mem_filter.mp hj).2]
  have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin n => f j = 1), lam (f j))
      = lam 1 ^ (n - occ f) := by
    rw [Finset.prod_congr rfl ?_, Finset.prod_const]
    · congr 1
      have h1 : (Finset.univ.filter (fun j : Fin n => f j = 1)).card + occ f = n :=
        card_oneSet_add_occ f
      omega
    intro j hj
    rw [(Finset.mem_filter.mp hj).2]
  rw [h0, h1]

/-- **The product-type second quantization of a diagonal one-particle operator**: on the
`n`-particle tensor power it is the operator whose eigenvalue on a tensor-power basis vector
is the product of the one-particle eigenvalues over the labels carried.  It is defined by
prescribing those eigenvalues on the orthonormal basis, which determines it uniquely. -/
def dGammaDiag (n : ℕ) (lam : Fin 2 → ℂ) :
    (Hs.pow n).carrier →ₗ[ℂ] (Hs.pow n).carrier :=
  (powOnb Hs b n).toBasis.constr ℂ (fun f => diagWeight lam f • powVec Hs b n f)

theorem toBasis_powOnb (n : ℕ) (f : Fin n → Fin 2) :
    ((powOnb Hs b n).toBasis f) = powVec Hs b n f := by
  rw [OrthonormalBasis.coe_toBasis, powOnb_apply]
  rfl

/-- **The eigenvalue of the second quantization on a basis tensor** is the eigenvalue
product of its label family. -/
theorem dGammaDiag_powVec (n : ℕ) (lam : Fin 2 → ℂ) (f : Fin n → Fin 2) :
    dGammaDiag Hs b n lam (powVec Hs b n f) = diagWeight lam f • powVec Hs b n f := by
  rw [dGammaDiag, ← toBasis_powOnb Hs b n f, Module.Basis.constr_basis, toBasis_powOnb Hs b n f]

/-- **The second quantization is diagonal on the orbit sums**, with eigenvalue
`lam 0 ^ k * lam 1 ^ (n - k)`: every label family of the fibre of `k` has the same eigenvalue
product by `prod_diagWeight` and `occ f = k`. -/
theorem dGammaDiag_orbitSum (n k : ℕ) (lam : Fin 2 → ℂ) :
    dGammaDiag Hs b n lam (orbitSum Hs b n k)
      = (lam 0 ^ k * lam 1 ^ (n - k)) • orbitSum Hs b n k := by
  classical
  rw [orbitSum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [dGammaDiag_powVec, prod_diagWeight]
  have hocc : occ f = k := (Finset.mem_filter.mp hf).2
  rw [hocc]

/-- **The second quantization is diagonal on the occupation states.** -/
theorem dGammaDiag_occVec (n : ℕ) (k : Fin (n + 1)) (lam : Fin 2 → ℂ) :
    dGammaDiag Hs b n lam ((occVec Hs b n k : sector (bosonicProj Hs n)) : (Hs.pow n).carrier)
      = (lam 0 ^ k.val * lam 1 ^ (n - k.val)) • (occVec Hs b n k : (Hs.pow n).carrier) := by
  have hcoe : ((occVec Hs b n k : sector (bosonicProj Hs n)) : (Hs.pow n).carrier)
      = occWeight n k • orbitSum Hs b n k.val := rfl
  rw [hcoe, map_smul, dGammaDiag_orbitSum, smul_smul, smul_smul, mul_comm]

/-- **The occupation weight of a diagonal one-particle operator** on the occupation model:
the eigenvalue product read off the occupation number `k` alone. -/
def occWeightFun (n : ℕ) (lam : Fin 2 → ℂ) (k : Fin (n + 1)) : ℂ :=
  lam 0 ^ k.val * lam 1 ^ (n - k.val)

/-- **The diagonal operator on the occupation model** `ℓ²(Fin (n+1))` multiplying the `k`-th
coordinate basis vector by `D k`. -/
def occDiag (n : ℕ) (D : Fin (n + 1) → ℂ) :
    EuclideanSpace ℂ (Fin (n + 1)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (n + 1)) :=
  (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis.constr ℂ
    (fun k => D k • EuclideanSpace.single k 1)

theorem basisFun_toBasis (n : ℕ) (k : Fin (n + 1)) :
    (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis k = EuclideanSpace.single k 1 := by
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]

/-- The diagonal operator multiplies each coordinate basis vector by its weight. -/
theorem occDiag_basisFun (n : ℕ) (D : Fin (n + 1) → ℂ) (k : Fin (n + 1)) :
    occDiag n D (EuclideanSpace.single k 1) = D k • EuclideanSpace.single k 1 := by
  rw [occDiag]
  conv_lhs => rw [← basisFun_toBasis n k]
  rw [Module.Basis.constr_basis]

/-- **The occupation model basis vector is the occupation state.** -/
theorem sectorIsometry_single (n : ℕ) (k : Fin (n + 1)) :
    sectorIsometry Hs b n (EuclideanSpace.single k 1) = occVec Hs b n k := by
  rw [sectorIsometry, OrthonormalBasis.repr_symm_single]
  exact congrFun (OrthonormalBasis.coe_mk (orthonormal_occVec Hs b n) (span_occVec Hs b n)) k

/-- **`sectorIsometry` conjugates the occupation-model diagonal operator into the second
quantization**, as linear maps into the tensor power. -/
theorem sectorIsometry_dGamma (n : ℕ) (lam : Fin 2 → ℂ) :
    (Submodule.subtype (sector (bosonicProj Hs n))).comp
        ((sectorIsometry Hs b n).toLinearEquiv.toLinearMap.comp
          (occDiag n (occWeightFun n lam)))
      = (dGammaDiag Hs b n lam).comp
          ((Submodule.subtype (sector (bosonicProj Hs n))).comp
            (sectorIsometry Hs b n).toLinearEquiv.toLinearMap) := by
  refine Module.Basis.ext (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis ?_
  intro k
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, basisFun_toBasis n k]
  change ((sectorIsometry Hs b n (occDiag n (occWeightFun n lam)
      (EuclideanSpace.single k 1)) : sector (bosonicProj Hs n)) : (Hs.pow n).carrier)
    = dGammaDiag Hs b n lam
        ((sectorIsometry Hs b n (EuclideanSpace.single k 1) : sector (bosonicProj Hs n))
          : (Hs.pow n).carrier)
  rw [occDiag_basisFun, map_smul, sectorIsometry_single, Submodule.coe_smul, dGammaDiag_occVec,
    occWeightFun]

/-- **The isometry intertwines the second quantization with the occupation-diagonal
operator**: for every vector of the occupation model, second-quantizing after mapping it into
the sector is the same as mapping the diagonal action into the sector. -/
theorem sectorIsometry_intertwines (n : ℕ) (lam : Fin 2 → ℂ)
    (v : EuclideanSpace ℂ (Fin (n + 1))) :
    ((sectorIsometry Hs b n (occDiag n (occWeightFun n lam) v) : sector (bosonicProj Hs n))
        : (Hs.pow n).carrier)
      = dGammaDiag Hs b n lam
          ((sectorIsometry Hs b n v : sector (bosonicProj Hs n)) : (Hs.pow n).carrier) := by
  have h := LinearMap.congr_fun (sectorIsometry_dGamma Hs b n lam) v
  simpa [LinearMap.comp_apply] using h

/-- **The occupation-number weight**: the total occupation of the `k`-th occupation state,
i.e. `k` particles in the first one-particle basis vector and `n - k` in the second. -/
def occNumber (n : ℕ) (k : Fin (n + 1)) : ℂ :=
  (k.val : ℂ) + ((n - k.val : ℕ) : ℂ)

/-- **The occupation numbers add up to the particle number.** -/
theorem occNumber_eq (n : ℕ) (k : Fin (n + 1)) : occNumber n k = (n : ℂ) := by
  have hle : k.val ≤ n := by have := k.isLt; omega
  have h : k.val + (n - k.val) = n := Nat.add_sub_of_le hle
  simp only [occNumber]
  rw [← Nat.cast_add, h]

/-- A diagonal operator with a constant weight `c` is `c • id`. -/
theorem occDiag_const (n : ℕ) (c : ℂ) :
    occDiag n (fun _ => c) = c • (LinearMap.id : EuclideanSpace ℂ (Fin (n + 1)) →ₗ[ℂ] _) := by
  refine Module.Basis.ext (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis ?_
  intro k
  rw [basisFun_toBasis n k, occDiag_basisFun, LinearMap.smul_apply, LinearMap.id_apply]

/-- **The isometry carries the occupation-number operator to the particle-number operator**:
multiplying the `k`-th occupation state by its total occupation `k + (n - k) = n` corresponds
to multiplying the `n`-particle sector by `n`, which is what the degree operator `dΓ(1)`
does on degree `n`. -/
theorem sectorIsometry_numberOp (n : ℕ) (v : EuclideanSpace ℂ (Fin (n + 1))) :
    ((sectorIsometry Hs b n (occDiag n (occNumber n) v) : sector (bosonicProj Hs n))
        : (Hs.pow n).carrier)
      = (n : ℂ) •
        ((sectorIsometry Hs b n v : sector (bosonicProj Hs n)) : (Hs.pow n).carrier) := by
  have hconst : occNumber n = fun _ => (n : ℂ) := by
    funext k
    exact occNumber_eq n k
  have hcoe : ∀ w : sector (bosonicProj Hs n), ((w : sector (bosonicProj Hs n)) :
      (Hs.pow n).carrier) = w.1 := fun _ => rfl
  rw [hconst, occDiag_const, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
    Submodule.coe_smul]

end

end BookProof.SecondQuantToy

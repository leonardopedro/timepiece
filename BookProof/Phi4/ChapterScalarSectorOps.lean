import BookProof.Phi4.ChapterScalarOuter

/-!
# Operations on the scalar outer sector

Two structural facts about the second quantization `dΓ(A)` on the completed symmetric
outer Fock space of the scalar model are recorded here.

* `outerHam_add_const` — the **shift law**: second quantization is affine along a
  one-particle shift `A ↦ A + c·1`, the increment being `c` times the outer number
  operator `N_out`, which multiplies the `n`-particle sector by `n`.
* `outerHam_oneParticle_eq` — the **one-particle sector**: on the `n = 1` sector the
  outer Hamiltonian acts exactly as the one-particle Hamiltonian `M.innerHam`.

Both statements are proved for an arbitrary one-particle operator `A` on the Gauss
polynomial core and then specialized to `M.innerHam`.  Nothing is assumed: the module
contains no `axiom` and no `sorry`.
-/
namespace BookProof.Phi4.Model

open TensorCore SecondQuantizationCore FockStatistics ReducedEsa
open DirectSumEsa GraphCore YangMillsNonAbelianEsa
open HermiteProductCore YangMillsHermite

noncomputable section

/-! ## Linearity of the sector derivation in the one-particle operator -/

section Derivation

variable {Hs : IPSpace} {D₂ : Submodule ℂ Hs.carrier}

/-- The Leibniz recursion step of the sector derivation, as an equation on linear maps. -/
theorem derPow_succ (A : D₂ →ₗ[ℂ] Hs.carrier) (n : ℕ) :
    derPow Hs D₂ A (n + 1) =
      TensorProduct.map A (inclPow Hs D₂ n).toLinearMap
        + TensorProduct.map D₂.subtype (derPow Hs D₂ A n) := rfl

/-- The sector derivation is additive in the one-particle operator. -/
theorem derPow_add (A B : D₂ →ₗ[ℂ] Hs.carrier) (n : ℕ) :
    derPow Hs D₂ (A + B) n = derPow Hs D₂ A n + derPow Hs D₂ B n := by
  induction n with
  | zero => ext; simp [derPow]
  | succ n ih =>
      rw [derPow_succ, derPow_succ, derPow_succ, ih, TensorProduct.map_add_left,
        TensorProduct.map_add_right]
      abel

/-- The sector derivation is homogeneous in the one-particle operator. -/
theorem derPow_smul (A : D₂ →ₗ[ℂ] Hs.carrier) (c : ℂ) (n : ℕ) :
    derPow Hs D₂ (c • A) n = c • derPow Hs D₂ A n := by
  induction n with
  | zero => ext; simp [derPow]
  | succ n ih =>
      rw [derPow_succ, derPow_succ, ih, TensorProduct.map_smul_left,
        TensorProduct.map_smul_right, smul_add]

/-- The sector derivation of the inclusion `D₂ ↪ H` is the particle number: on `D₂^{⊗n}`
it multiplies by `n`. -/
theorem derPow_subtype (n : ℕ) :
    derPow Hs D₂ D₂.subtype n = (n : ℂ) • (inclPow Hs D₂ n).toLinearMap := by
  induction n with
  | zero => ext; simp [derPow]
  | succ n ih =>
      refine TensorProduct.ext' fun a b => ?_
      rw [derPow_succ, ih]
      change (TensorProduct.map D₂.subtype (inclPow Hs D₂ n).toLinearMap) (a ⊗ₜ[ℂ] b)
          + (TensorProduct.map D₂.subtype ((n : ℂ) • (inclPow Hs D₂ n).toLinearMap))
              (a ⊗ₜ[ℂ] b)
        = (((n + 1 : ℕ) : ℂ) • (inclPow Hs D₂ (n + 1)).toLinearMap) (a ⊗ₜ[ℂ] b)
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.smul_apply,
        LinearMap.smul_apply]
      simp only [LinearIsometry.coe_toLinearMap, inclPow_tmul, TensorProduct.tmul_smul]
      have hx : D₂.subtype a ⊗ₜ[ℂ] inclPow Hs D₂ n b
            + (n : ℂ) • (D₂.subtype a ⊗ₜ[ℂ] inclPow Hs D₂ n b)
          = ((n : ℂ) + 1) • (D₂.subtype a ⊗ₜ[ℂ] inclPow Hs D₂ n b) := by
        rw [add_comm, add_smul, one_smul]
      rw [hx]
      congr 1
      push_cast
      ring

end Derivation

/-! ## Additivity of the sector operators -/

section Transport

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- Transport along a linear isometry is additive in the transported operator. -/
theorem pushOp_add (U : F →ₗᵢ[ℂ] G) {D : Submodule ℂ F} (T T' : D →ₗ[ℂ] F) :
    pushOp U (T + T') = pushOp U T + pushOp U T' := by
  simp only [pushOp, LinearMap.comp_add, LinearMap.add_comp]

/-- Transport along a linear isometry is homogeneous in the transported operator. -/
theorem pushOp_smul (U : F →ₗᵢ[ℂ] G) {D : Submodule ℂ F} (T : D →ₗ[ℂ] F) (c : ℂ) :
    pushOp U (c • T) = c • pushOp U T := by
  simp only [pushOp, LinearMap.comp_smul, LinearMap.smul_comp]

end Transport

section Sector

variable {Hs : IPSpace} {D : Submodule ℂ Hs.carrier}

/-- The sector derivation is additive in the one-particle operator. -/
theorem sectorOp_add (A B : D →ₗ[ℂ] Hs.carrier) (n : ℕ) :
    sectorOp Hs D (A + B) n = sectorOp Hs D A n + sectorOp Hs D B n := by
  simp only [sectorOp, derPow_add, LinearMap.add_comp]

/-- The sector derivation is homogeneous in the one-particle operator. -/
theorem sectorOp_smul (A : D →ₗ[ℂ] Hs.carrier) (c : ℂ) (n : ℕ) :
    sectorOp Hs D (c • A) n = c • sectorOp Hs D A n := by
  simp only [sectorOp, derPow_smul, LinearMap.smul_comp]

/-- The completed sector derivation is additive in the one-particle operator. -/
theorem fockSectorOp_add (A B : D →ₗ[ℂ] Hs.carrier) (n : ℕ) :
    fockSectorOp Hs D (A + B) n = fockSectorOp Hs D A n + fockSectorOp Hs D B n := by
  simp only [fockSectorOp, sectorOp_add, pushOp_add]

/-- The completed sector derivation is homogeneous in the one-particle operator. -/
theorem fockSectorOp_smul (A : D →ₗ[ℂ] Hs.carrier) (c : ℂ) (n : ℕ) :
    fockSectorOp Hs D (c • A) n = c • fockSectorOp Hs D A n := by
  simp only [fockSectorOp, sectorOp_smul, pushOp_smul]

/-- The symmetrized sector derivation is additive in the one-particle operator. -/
theorem cbosonicSectorOp_add (A B : D →ₗ[ℂ] Hs.carrier) (n : ℕ) :
    cbosonicSectorOp Hs D (A + B) n = cbosonicSectorOp Hs D A n + cbosonicSectorOp Hs D B n := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [cbosonicSectorOp, redOp_coe, LinearMap.add_apply, Submodule.coe_add,
    fockSectorOp_add]

/-- The symmetrized sector derivation is homogeneous in the one-particle operator. -/
theorem cbosonicSectorOp_smul (A : D →ₗ[ℂ] Hs.carrier) (c : ℂ) (n : ℕ) :
    cbosonicSectorOp Hs D (c • A) n = c • cbosonicSectorOp Hs D A n := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [cbosonicSectorOp, redOp_coe, LinearMap.smul_apply, Submodule.coe_smul,
    fockSectorOp_smul]

/-- **The particle number on a symmetric sector**: the symmetrized sector derivation of the
inclusion `D ↪ H` multiplies the `n`-particle sector by `n`. -/
theorem cbosonicSectorOp_subtype (n : ℕ)
    (x : redDom (cbosonicProj Hs n) (fockSectorDom Hs D n)) :
    cbosonicSectorOp Hs D D.subtype n x = (n : ℂ) • x := by
  apply Subtype.ext
  rw [Submodule.coe_smul]
  obtain ⟨x₀, hx₀, hxe⟩ := x.2
  have hx₀' : ∃ y : ((domSpace Hs D).pow n), inclPow Hs D n y = x₀ := hx₀
  obtain ⟨y₀, hy₀⟩ := hx₀'
  have hy : x₀ = inclPow Hs D n y₀ := hy₀.symm
  have hxe' : sectorEmb Hs n x₀ = (x : fockSector Hs n) := by simpa using hxe
  have hpush : fockSectorOp Hs D D.subtype n
      (redIncl (cbosonicProj Hs n) (fockSectorDom Hs D n) x)
      = sectorEmb Hs n (sectorOp Hs D D.subtype n ⟨x₀, hx₀⟩) := by
    refine pushOp_apply (sectorEmb Hs n) (sectorOp Hs D D.subtype n) _ ⟨x₀, hx₀⟩ ?_
    rw [redIncl_coe]
    exact hxe'.symm
  calc (cbosonicSectorOp Hs D D.subtype n x : fockSector Hs n)
      = fockSectorOp Hs D D.subtype n
          (redIncl (cbosonicProj Hs n) (fockSectorDom Hs D n) x) := by
        rw [cbosonicSectorOp, redOp_coe]
    _ = sectorEmb Hs n (sectorOp Hs D D.subtype n ⟨x₀, hx₀⟩) := hpush
    _ = sectorEmb Hs n (derPow Hs D D.subtype n y₀) := by
        rw [sectorOp_apply Hs D D.subtype n ⟨x₀, hx₀⟩ y₀ hy]
    _ = sectorEmb Hs n ((n : ℂ) • inclPow Hs D n y₀) := by
        rw [derPow_subtype, LinearMap.smul_apply, LinearIsometry.coe_toLinearMap]
    _ = (n : ℂ) • sectorEmb Hs n (inclPow Hs D n y₀) := map_smul _ _ _
    _ = (n : ℂ) • (x : fockSector Hs n) := by rw [← hy, ← hxe']

end Sector

/-! ## The outer number operator and the shift law -/

section Shift

variable {Hs : IPSpace} {D : Submodule ℂ Hs.carrier}

/-- The **outer number operator**: on the `n`-particle sector it multiplies by `n`. -/
def outerNumber (Hs : IPSpace) (D : Submodule ℂ Hs.carrier) :
    hbosonicFockDom Hs D →ₗ[ℂ] hbosonicFock Hs :=
  dsOp fun n => (n : ℂ) • (redDom (cbosonicProj Hs n) (fockSectorDom Hs D n)).subtype

set_option maxHeartbeats 1000000 in
-- the componentwise comparison unfolds `dsOp` and the completed sector coercions
/-- **The shift law**: second quantization is affine along a one-particle shift; the
increment of `A ↦ A + c·1` is `c` times the outer number operator. -/
theorem hbosonicFockOp_add_scalar (A : D →ₗ[ℂ] Hs.carrier) (c : ℝ)
    (x : hbosonicFockDom Hs D) :
    hbosonicFockOp Hs D (A + (c : ℂ) • D.subtype) x
      = hbosonicFockOp Hs D A x + (c : ℂ) • outerNumber Hs D x := by
  apply lp.ext
  funext n
  apply Subtype.ext
  simp only [hbosonicFockOp, outerNumber, dsOp, LinearMap.coe_mk, AddHom.coe_mk,
    lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply]
  rw [show cbosonicSectorOp Hs D (A + (c : ℂ) • D.subtype) n
      = cbosonicSectorOp Hs D A n + (c : ℂ) • cbosonicSectorOp Hs D D.subtype n from by
    rw [cbosonicSectorOp_add, cbosonicSectorOp_smul]]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add, Submodule.coe_smul,
    Submodule.coe_subtype, cbosonicSectorOp_subtype, smul_smul]

end Shift

/-! ## The one-particle sector -/

section OneParticle

variable {Hs : IPSpace} {D : Submodule ℂ Hs.carrier}

/-- The derivation of a one-particle operator in degree one, on the state `a ⊗ 1`. -/
theorem derPow_one (A : D →ₗ[ℂ] Hs.carrier) (a : D) :
    derPow Hs D A 1 (a ⊗ₜ[ℂ] (1 : ℂ)) = (A a) ⊗ₜ[ℂ] (1 : ℂ) := by
  rw [derPow_tmul]
  simp only [derPow_zero, TensorProduct.tmul_zero, add_zero]
  rfl

/-- The isometric inclusion in degree one, on the state `a ⊗ 1`. -/
theorem inclPow_one (a : D) :
    inclPow Hs D 1 (a ⊗ₜ[ℂ] (1 : ℂ)) = (a : Hs.carrier) ⊗ₜ[ℂ] (1 : ℂ) := by
  rw [inclPow_tmul]
  rfl

/-- The sector derivation of a one-particle operator in degree one is that operator. -/
theorem sectorOp_one (A : D →ₗ[ℂ] Hs.carrier) (a : D) :
    sectorOp Hs D A 1 (⟨(a : Hs.carrier) ⊗ₜ[ℂ] (1 : ℂ), ⟨a ⊗ₜ[ℂ] (1 : ℂ), rfl⟩⟩ :
      sectorDom Hs D 1) = (A a) ⊗ₜ[ℂ] (1 : ℂ) := by
  rw [sectorOp_apply Hs D A 1 _ (a ⊗ₜ[ℂ] (1 : ℂ)) rfl, derPow_one]

/-- **The one-particle sector action**: on a degree-one state built from a core vector `a`,
the symmetrized sector derivation acts as the one-particle operator `A` itself. -/
theorem cbosonicSectorOp_oneParticle (A : D →ₗ[ℂ] Hs.carrier) (a : D)
    (x : redDom (cbosonicProj Hs 1) (fockSectorDom Hs D 1))
    (hx : (x : fockSector Hs 1) = sectorEmb Hs 1 (inclPow Hs D 1 (a ⊗ₜ[ℂ] (1 : ℂ)))) :
    (cbosonicSectorOp Hs D A 1 x : fockSector Hs 1)
      = sectorEmb Hs 1 ((A a) ⊗ₜ[ℂ] (1 : ℂ)) := by
  have hx' : (x : fockSector Hs 1) = sectorEmb Hs 1 ((a : Hs.carrier) ⊗ₜ[ℂ] (1 : ℂ)) := by
    rw [hx, inclPow_one]
  calc (cbosonicSectorOp Hs D A 1 x : fockSector Hs 1)
      = fockSectorOp Hs D A 1
          (redIncl (cbosonicProj Hs 1) (fockSectorDom Hs D 1) x) := by
        rw [cbosonicSectorOp, redOp_coe]
    _ = sectorEmb Hs 1 (sectorOp Hs D A 1
          ⟨(a : Hs.carrier) ⊗ₜ[ℂ] (1 : ℂ), ⟨a ⊗ₜ[ℂ] (1 : ℂ), rfl⟩⟩) := by
        refine pushOp_apply (sectorEmb Hs 1) (sectorOp Hs D A 1) _ _ ?_
        rw [redIncl_coe]
        exact hx'
    _ = sectorEmb Hs 1 ((A a) ⊗ₜ[ℂ] (1 : ℂ)) := by
        rw [sectorOp_one]

end OneParticle

section Commutator

variable {Hs : IPSpace} {D : Submodule ℂ Hs.carrier}

/-- The tensor-power derivation `dΓ(A)⁽ⁿ⁾` for an endomorphism `A` of the one-particle
core `D`, acting inside `D^{⊗n}` by the Leibniz recursion. -/
def coreDer (Hs : IPSpace) (D : Submodule ℂ Hs.carrier) (A : D →ₗ[ℂ] D) :
    ∀ n : ℕ, ((domSpace Hs D).pow n) →ₗ[ℂ] ((domSpace Hs D).pow n)
  | 0 => 0
  | n + 1 =>
      TensorProduct.map A
          (LinearMap.id : ((domSpace Hs D).pow n) →ₗ[ℂ] ((domSpace Hs D).pow n))
        + TensorProduct.map (LinearMap.id : D →ₗ[ℂ] D) (coreDer Hs D A n)

@[simp] theorem coreDer_tmul (A : D →ₗ[ℂ] D) (n : ℕ) (a : D)
    (b : ((domSpace Hs D).pow n)) :
    coreDer Hs D A (n + 1) (a ⊗ₜ[ℂ] b) =
      (A a) ⊗ₜ[ℂ] b + a ⊗ₜ[ℂ] coreDer Hs D A n b := by
  change TensorProduct.map A (LinearMap.id) (a ⊗ₜ[ℂ] b)
      + TensorProduct.map (LinearMap.id : D →ₗ[ℂ] D) (coreDer Hs D A n) (a ⊗ₜ[ℂ] b) = _
  simp [TensorProduct.map_tmul]

/-- The extended tensor derivation `derPow` of `D.subtype ∘ A` is the isometric inclusion
of the core derivation `coreDer A`. -/
theorem derPow_coreDer (A : D →ₗ[ℂ] D) (n : ℕ) :
    derPow Hs D (D.subtype.comp A) n =
      (inclPow Hs D n).toLinearMap.comp (coreDer Hs D A n) := by
  induction n with
  | zero =>
      apply LinearMap.ext
      intro x
      simp [derPow, coreDer]
  | succ n ih =>
      refine TensorProduct.ext' fun a b => ?_
      change derPow Hs D (D.subtype.comp A) (n + 1) (a ⊗ₜ[ℂ] b) =
        inclPow Hs D (n + 1) (coreDer Hs D A (n + 1) (a ⊗ₜ[ℂ] b))
      rw [derPow_tmul Hs D (D.subtype.comp A) n a b]
      rw [coreDer_tmul]
      simp only [map_add, inclPow_tmul]
      have hb : derPow Hs D (D.subtype.comp A) n b =
          inclPow Hs D n (coreDer Hs D A n b) := by
        have := congrArg (fun f => f b) ih
        simpa [LinearMap.comp_apply] using this
      rw [hb]
      rfl

/-- Head and tail tensor maps commute. -/
theorem tensor_map_head_tail (A : D →ₗ[ℂ] D) {X : Type*}
    [AddCommGroup X] [Module ℂ X] (f : X →ₗ[ℂ] X) :
    (TensorProduct.map A (LinearMap.id : X →ₗ[ℂ] X)).comp
        (TensorProduct.map (LinearMap.id : D →ₗ[ℂ] D) f) =
      (TensorProduct.map (LinearMap.id : D →ₗ[ℂ] D) f).comp
        (TensorProduct.map A (LinearMap.id : X →ₗ[ℂ] X)) := by
  refine TensorProduct.ext' fun a x => ?_
  simp

/-- The tensor derivations commute as derivations: `[dΓ(A), dΓ(B)] = dΓ([A, B])`. -/
theorem coreDer_comm (A B : D →ₗ[ℂ] D) (n : ℕ) :
    (coreDer Hs D A n).comp (coreDer Hs D B n) -
        (coreDer Hs D B n).comp (coreDer Hs D A n) =
      coreDer Hs D (A.comp B - B.comp A) n := by
  induction n with
  | zero =>
      apply LinearMap.ext
      intro x
      simp [coreDer]
  | succ n ih =>
      set PA : _ →ₗ[ℂ] _ :=
        TensorProduct.map A (LinearMap.id : ((domSpace Hs D).pow n) →ₗ[ℂ] _) with hPA
      set PB : _ →ₗ[ℂ] _ :=
        TensorProduct.map B (LinearMap.id : ((domSpace Hs D).pow n) →ₗ[ℂ] _) with hPB
      set QA : _ →ₗ[ℂ] _ :=
        TensorProduct.map (LinearMap.id : D →ₗ[ℂ] D) (coreDer Hs D A n) with hQA
      set QB : _ →ₗ[ℂ] _ :=
        TensorProduct.map (LinearMap.id : D →ₗ[ℂ] D) (coreDer Hs D B n) with hQB
      have hcomm1 : PA.comp QB = QB.comp PA := tensor_map_head_tail (Hs := Hs) (D := D) A _
      have hcomm2 : QA.comp PB = PB.comp QA := by
        rw [hQA, hPB]
        exact (tensor_map_head_tail (Hs := Hs) (D := D) B (coreDer Hs D A n)).symm
      have hhead : PA.comp PB - PB.comp PA =
          TensorProduct.map (A.comp B - B.comp A)
            (LinearMap.id : ((domSpace Hs D).pow n) →ₗ[ℂ] _) := by
        rw [hPA, hPB]
        refine TensorProduct.ext' fun a b => ?_
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, TensorProduct.map_tmul,
          LinearMap.id_apply]
        rw [← TensorProduct.sub_tmul]
      have htail : QA.comp QB - QB.comp QA =
          TensorProduct.map (LinearMap.id : D →ₗ[ℂ] D)
            (coreDer Hs D (A.comp B - B.comp A) n) := by
        rw [hQA, hQB]
        refine TensorProduct.ext' fun a b => ?_
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, TensorProduct.map_tmul,
          LinearMap.id_apply]
        rw [← TensorProduct.tmul_sub]
        congr 1
        have := congrArg (fun f => f b) ih
        simpa [LinearMap.comp_apply, LinearMap.sub_apply] using this
      change (PA + QA).comp (PB + QB) - (PB + QB).comp (PA + QA) = _
      have hexp : (PA + QA).comp (PB + QB) - (PB + QB).comp (PA + QA) =
          (PA.comp PB - PB.comp PA) + (QA.comp QB - QB.comp QA)
            + (PA.comp QB - QB.comp PA) + (QA.comp PB - PB.comp QA) := by
        simp only [LinearMap.comp_add, LinearMap.add_comp]
        abel
      rw [hexp, hcomm1, hcomm2]
      simp only [sub_self, add_zero]
      rw [hhead, htail]
      have hsum : TensorProduct.map (A.comp B - B.comp A)
            (LinearMap.id : ((domSpace Hs D).pow n) →ₗ[ℂ] _)
          + TensorProduct.map (LinearMap.id : D →ₗ[ℂ] D)
            (coreDer Hs D (A.comp B - B.comp A) n) =
          coreDer Hs D (A.comp B - B.comp A) (n + 1) := rfl
      exact hsum

/-- Every core tensor maps into the completed sector domain. -/
theorem mem_fockSectorDom_of_core (n : ℕ)
    (y : ((domSpace Hs D).pow n)) :
    sectorEmb Hs n (inclPow Hs D n y) ∈ fockSectorDom Hs D n :=
  mem_pushDom (sectorEmb Hs n)
    (⟨inclPow Hs D n y, ⟨y, rfl⟩⟩ : sectorDom Hs D n)

/-- The completed sector derivation of an endomorphism `A` of the core acts on a core
representative by `coreDer A`. -/
theorem fockSectorOp_apply_of_coreRep (A : D →ₗ[ℂ] D) (n : ℕ)
    (x : fockSectorDom Hs D n) (y : ((domSpace Hs D).pow n))
    (hx : (x : fockSector Hs n) = sectorEmb Hs n (inclPow Hs D n y)) :
    fockSectorOp Hs D (D.subtype.comp A) n x =
      sectorEmb Hs n (inclPow Hs D n (coreDer Hs D A n y)) := by
  let v : sectorDom Hs D n := ⟨inclPow Hs D n y, ⟨y, rfl⟩⟩
  have h1 : fockSectorOp Hs D (D.subtype.comp A) n x =
      sectorEmb Hs n (sectorOp Hs D (D.subtype.comp A) n v) :=
    pushOp_apply (sectorEmb Hs n) (sectorOp Hs D (D.subtype.comp A) n) x v hx
  rw [h1, sectorOp_apply Hs D (D.subtype.comp A) n v y rfl, derPow_coreDer]
  rfl

/-- Every core-representative `x` has a core representative `y` with
`x = sectorEmb (inclPow y)`. -/
theorem exists_coreRep_of_mem_fockSectorDom (n : ℕ) (x : fockSectorDom Hs D n) :
    ∃ y : ((domSpace Hs D).pow n),
      (x : fockSector Hs n) = sectorEmb Hs n (inclPow Hs D n y) := by
  obtain ⟨v, hv, hvx⟩ := x.2
  obtain ⟨y, hy⟩ := hv
  refine ⟨y, ?_⟩
  rw [← hvx, ← hy]
  rfl

/-- The completed sector derivation preserves the sector domain for a core-preserving
one-particle operator. -/
theorem fockSectorOp_mem_fockSectorDom (A : D →ₗ[ℂ] D) (n : ℕ)
    (x : fockSectorDom Hs D n) :
    fockSectorOp Hs D (D.subtype.comp A) n x ∈ fockSectorDom Hs D n := by
  obtain ⟨y, hy⟩ := exists_coreRep_of_mem_fockSectorDom (Hs := Hs) (D := D) n x
  rw [fockSectorOp_apply_of_coreRep A n x y hy]
  exact mem_fockSectorDom_of_core n (coreDer Hs D A n y)

/-- **Commutator of sector derivations** on the completed sector domain:
`[dΓ(A), dΓ(B)] = dΓ([A, B])`. -/
theorem fockSectorOp_comm (A B : D →ₗ[ℂ] D) (n : ℕ) (x : fockSectorDom Hs D n) :
    fockSectorOp Hs D (D.subtype.comp A) n
        ⟨fockSectorOp Hs D (D.subtype.comp B) n x,
          fockSectorOp_mem_fockSectorDom B n x⟩
      - fockSectorOp Hs D (D.subtype.comp B) n
        ⟨fockSectorOp Hs D (D.subtype.comp A) n x,
          fockSectorOp_mem_fockSectorDom A n x⟩
      = fockSectorOp Hs D (D.subtype.comp (A.comp B - B.comp A)) n x := by
  obtain ⟨y, hy⟩ := exists_coreRep_of_mem_fockSectorDom (Hs := Hs) (D := D) n x
  have hA : fockSectorOp Hs D (D.subtype.comp A) n x =
      sectorEmb Hs n (inclPow Hs D n (coreDer Hs D A n y)) :=
    fockSectorOp_apply_of_coreRep A n x y hy
  have hB : fockSectorOp Hs D (D.subtype.comp B) n x =
      sectorEmb Hs n (inclPow Hs D n (coreDer Hs D B n y)) :=
    fockSectorOp_apply_of_coreRep B n x y hy
  have hAB : fockSectorOp Hs D (D.subtype.comp (A.comp B - B.comp A)) n x =
      sectorEmb Hs n (inclPow Hs D n
        (coreDer Hs D (A.comp B - B.comp A) n y)) :=
    fockSectorOp_apply_of_coreRep (A.comp B - B.comp A) n x y hy
  have hAval : (⟨fockSectorOp Hs D (D.subtype.comp A) n x,
      fockSectorOp_mem_fockSectorDom A n x⟩ : fockSectorDom Hs D n) =
      ⟨sectorEmb Hs n (inclPow Hs D n (coreDer Hs D A n y)),
        mem_fockSectorDom_of_core n _⟩ := Subtype.ext hA
  have hBval : (⟨fockSectorOp Hs D (D.subtype.comp B) n x,
      fockSectorOp_mem_fockSectorDom B n x⟩ : fockSectorDom Hs D n) =
      ⟨sectorEmb Hs n (inclPow Hs D n (coreDer Hs D B n y)),
        mem_fockSectorDom_of_core n _⟩ := Subtype.ext hB
  rw [hAval, hBval]
  rw [fockSectorOp_apply_of_coreRep A n _ _ rfl,
    fockSectorOp_apply_of_coreRep B n _ _ rfl, hAB]
  have hcomm' : coreDer Hs D A n (coreDer Hs D B n y)
      - coreDer Hs D B n (coreDer Hs D A n y) =
      coreDer Hs D (A.comp B - B.comp A) n y := by
    have hcomm := congrArg (fun f => f y) (coreDer_comm (Hs := Hs) (D := D) A B n)
    simpa [LinearMap.comp_apply, LinearMap.sub_apply] using hcomm
  rw [← map_sub (sectorEmb Hs n), ← map_sub (inclPow Hs D n)]
  rw [hcomm']

/-- The symmetrized sector derivation preserves the sector domain. -/
theorem cbosonicSectorOp_mem_fockSectorDom (A : D →ₗ[ℂ] D) (n : ℕ)
    (x : redDom (cbosonicProj Hs n) (fockSectorDom Hs D n)) :
    (cbosonicSectorOp Hs D (D.subtype.comp A) n x : fockSector Hs n)
      ∈ fockSectorDom Hs D n := by
  simp only [cbosonicSectorOp, redOp_coe]
  exact fockSectorOp_mem_fockSectorDom A n
    (redIncl (cbosonicProj Hs n) (fockSectorDom Hs D n) x)

/-- **Commutator of symmetrized sector derivations** on the bosonic domain:
`[dΓ(A), dΓ(B)] = dΓ([A, B])`. -/
theorem cbosonicSectorOp_comm (A B : D →ₗ[ℂ] D) (n : ℕ)
    (x : redDom (cbosonicProj Hs n) (fockSectorDom Hs D n)) :
    cbosonicSectorOp Hs D (D.subtype.comp A) n
        ⟨cbosonicSectorOp Hs D (D.subtype.comp B) n x,
          cbosonicSectorOp_mem_fockSectorDom B n x⟩
      - cbosonicSectorOp Hs D (D.subtype.comp B) n
        ⟨cbosonicSectorOp Hs D (D.subtype.comp A) n x,
          cbosonicSectorOp_mem_fockSectorDom A n x⟩
      = cbosonicSectorOp Hs D (D.subtype.comp (A.comp B - B.comp A)) n x := by
  apply Subtype.ext
  simp only [Submodule.coe_sub, cbosonicSectorOp, redOp_coe]
  exact fockSectorOp_comm (Hs := Hs) (D := D) A B n
    (redIncl (cbosonicProj Hs n) (fockSectorDom Hs D n) x)

/-- Component formula for the bosonic Fock derivation. -/
theorem hbosonicFockOp_apply (A : D →ₗ[ℂ] Hs.carrier) (Φ : hbosonicFockDom Hs D) (n : ℕ) :
    ((hbosonicFockOp Hs D A Φ : hbosonicFock Hs) n) =
      cbosonicSectorOp Hs D A n ⟨((Φ : hbosonicFock Hs) : ∀ n, _) n, Φ.2.2 n⟩ := rfl

/-- The bosonic Fock derivation `dΓ(A)` preserves the Fock domain when `A` preserves the
one-particle core. -/
theorem hbosonicFockOp_mem_dom (A : D →ₗ[ℂ] D)
    (Φ : hbosonicFockDom Hs D) :
    hbosonicFockOp Hs D (D.subtype.comp A) Φ ∈ hbosonicFockDom Hs D := by
  change (hbosonicFockOp Hs D (D.subtype.comp A) Φ) ∈ dsCore _
  rw [mem_dsCore]
  have hΦmem : (Φ : hbosonicFock Hs) ∈ dsCore _ := Φ.2
  rw [mem_dsCore] at hΦmem
  obtain ⟨hfin, hmem⟩ := hΦmem
  constructor
  · refine Set.Finite.subset hfin (fun n hn h0 => ?_)
    apply hn
    simp only [Set.mem_setOf_eq] at hn ⊢
    rw [hbosonicFockOp_apply]
    have hsub : (⟨((Φ : hbosonicFock Hs) : ∀ n, _) n, hmem n⟩ :
        redDom (cbosonicProj Hs n) (fockSectorDom Hs D n)) = 0 := Subtype.ext h0
    rw [hsub, map_zero]
  · intro n
    rw [hbosonicFockOp_apply]
    exact cbosonicSectorOp_mem_fockSectorDom A n
      ⟨((Φ : hbosonicFock Hs) : ∀ n, _) n, hmem n⟩

/-- **The Lie-algebra homomorphism** `[dΓ(A), dΓ(B)] = dΓ([A, B])` on the completed
bosonic Fock domain, for core-preserving one-particle operators `A` and `B`. -/
theorem hbosonicFockOp_comm (A B : D →ₗ[ℂ] D)
    (Φ : hbosonicFockDom Hs D) :
    hbosonicFockOp Hs D (D.subtype.comp A)
        ⟨hbosonicFockOp Hs D (D.subtype.comp B) Φ, hbosonicFockOp_mem_dom B Φ⟩
      - hbosonicFockOp Hs D (D.subtype.comp B)
        ⟨hbosonicFockOp Hs D (D.subtype.comp A) Φ, hbosonicFockOp_mem_dom A Φ⟩
      = hbosonicFockOp Hs D (D.subtype.comp (A.comp B - B.comp A)) Φ := by
  apply lp.ext
  funext n
  apply Subtype.ext
  simpa only [lp.coeFn_sub, Pi.sub_apply, hbosonicFockOp_apply] using
    congrArg (fun z : sector (cbosonicProj Hs n) => (z : fockSector Hs n))
      (cbosonicSectorOp_comm (Hs := Hs) (D := D) A B n
        ⟨((Φ : hbosonicFock Hs) : ∀ n, _) n, Φ.2.2 n⟩)

end Commutator

section Model

variable {d k r : ℕ} (M : Model d k r)

/-- **The shift law for the scalar outer Hamiltonian**: `dΓ(h + c·1) = dΓ(h) + c·N_out`
on the completed symmetric outer Fock core, where `N_out` is `outerNumber`. -/
theorem outerHam_add_const (c : ℝ)
    (x : hbosonicFockDom (L2dSpace d) (polyGaussCore (d := d))) :
    hbosonicFockOp (L2dSpace d) (polyGaussCore (d := d))
        (M.innerHam + (c : ℂ) • (polyGaussCore (d := d)).subtype) x
      = M.outerHam x
        + (c : ℂ) • outerNumber (L2dSpace d) (polyGaussCore (d := d)) x :=
  hbosonicFockOp_add_scalar (Hs := L2dSpace d) (D := polyGaussCore (d := d)) M.innerHam c x

/-- The degree-one component of the outer core, for a one-particle core vector. -/
private def oneParticleComponent (u : polyGaussCore (d := d)) :
    redDom (cbosonicProj (L2dSpace d) 1)
      (fockSectorDom (L2dSpace d) (polyGaussCore (d := d)) 1) := by
  let Hs := L2dSpace d
  let D := polyGaussCore (d := d)
  let z := inclPow Hs D 1 (u ⊗ₜ[ℂ] (1 : ℂ))
  have hz : z ∈ sectorDom Hs D 1 := ⟨u ⊗ₜ[ℂ] (1 : ℂ), rfl⟩
  refine ⟨⟨sectorEmb Hs 1 z, (mem_cbosonicSector_iff Hs 1).mpr ?_⟩,
    mem_pushDom (sectorEmb Hs 1) (⟨z, hz⟩ : sectorDom Hs D 1)⟩
  intro σ
  rw [Subsingleton.elim σ 1, (cpermRep Hs 1).act_one]

/-- The one-particle outer state determined by a one-particle core vector. -/
def oneParticle (u : polyGaussCore (d := d)) :
    hbosonicFockDom (L2dSpace d) (polyGaussCore (d := d)) :=
  ⟨lp.single (E := fun n => ↥(sector (cbosonicProj (L2dSpace d) n))) 2 1
      (oneParticleComponent u).val,
    single_mem_dsCore (D := fun n =>
      redDom (cbosonicProj (L2dSpace d) n)
        (fockSectorDom (L2dSpace d) (polyGaussCore (d := d)) n)) 1 (oneParticleComponent u)⟩

set_option maxHeartbeats 1000000 in
-- the component comparison unfolds the outer `dsOp` at degree one
/-- **The one-particle sector**: in degree one the outer Hamiltonian acts as the
one-particle Hamiltonian `M.innerHam`. -/
theorem outerHam_oneParticle_eq (u : polyGaussCore (d := d)) :
    ((M.outerHam (oneParticle u) : hbosonicFock (L2dSpace d)) 1 :
        fockSector (L2dSpace d) 1)
      = sectorEmb (L2dSpace d) 1 ((M.innerHam u) ⊗ₜ[ℂ] (1 : ℂ)) := by
  have h₁ : ((oneParticle u : hbosonicFock (L2dSpace d)) 1)
      = (oneParticleComponent u).val := by
    simp [oneParticle]
  have hx : ((⟨(oneParticle u : hbosonicFock (L2dSpace d)) 1,
        (oneParticle u).2.2 1⟩ :
      redDom (cbosonicProj (L2dSpace d) 1)
        (fockSectorDom (L2dSpace d) (polyGaussCore (d := d)) 1)) :
          fockSector (L2dSpace d) 1)
      = sectorEmb (L2dSpace d) 1
          (inclPow (L2dSpace d) (polyGaussCore (d := d)) 1 (u ⊗ₜ[ℂ] (1 : ℂ))) := by
    change ((oneParticle u : hbosonicFock (L2dSpace d)) 1 : fockSector (L2dSpace d) 1)
      = sectorEmb (L2dSpace d) 1
          (inclPow (L2dSpace d) (polyGaussCore (d := d)) 1 (u ⊗ₜ[ℂ] (1 : ℂ)))
    rw [h₁]
    rfl
  exact cbosonicSectorOp_oneParticle (Hs := L2dSpace d) (D := polyGaussCore (d := d))
    M.innerHam u ⟨(oneParticle u : hbosonicFock (L2dSpace d)) 1, (oneParticle u).2.2 1⟩ hx

/-- The polynomial-level one-particle Hamiltonian of a model `M`. -/
def innerHamPoly : Module.End ℂ (MvPolynomial (Fin d) ℂ) :=
  ((1 / 2 : ℝ) : ℂ) • ((∑ i, momOp (M.momentum i) * momOp (M.momentum i))
    + ∑ j, mulOp (M.form j) * mulOp (M.form j))

/-- The one-particle Hamiltonian `M.innerHam` as a core-preserving endomorphism of
`polyGaussCore`. -/
def innerHamCore : polyGaussCore (d := d) →ₗ[ℂ] polyGaussCore (d := d) :=
  (coreRepPoly d).op (M.innerHamPoly)

/-- The core endomorphism `innerHamCore M` has the same `L²` action as `M.innerHam`. -/
theorem innerHamCore_coe (u : polyGaussCore (d := d)) :
    ((M.innerHamCore u : polyGaussCore (d := d)) : L2d d) = M.innerHam u := by
  let q : MvPolynomial (Fin d) ℂ := (coreRepPoly d).equiv.symm u
  have hq : (⟨pgLp q, pgLp_mem_core q⟩ : polyGaussCore (d := d)) = u :=
    Subtype.ext ((coreRepPoly d).coe_symm u).symm
  have hinner : M.innerHam u = pgLp (((1 / 2 : ℝ) : ℂ) •
      ((∑ i, momOp (M.momentum i) (momOp (M.momentum i) q))
        + ∑ j, M.form j * (M.form j * q))) := by
    rw [← hq]
    exact innerHam_pgLp (M := M) q
  change pgLp (M.innerHamPoly q) = M.innerHam u
  rw [hinner]
  congr 1
  simp [innerHamPoly, mulOp_apply]

/-- The linear map `innerHamCore M` extends to `M.innerHam`. -/
theorem subtype_innerHamCore (u : polyGaussCore (d := d)) :
    (polyGaussCore (d := d)).subtype (M.innerHamCore u) = M.innerHam u :=
  M.innerHamCore_coe u

/-- The outer Hamiltonian equals `dΓ` of the core endomorphism `innerHamCore M`. -/
theorem outerHam_eq_hbosonicFockOp_core
    (Φ : hbosonicFockDom (L2dSpace d) (polyGaussCore (d := d))) :
    M.outerHam Φ = hbosonicFockOp (L2dSpace d) (polyGaussCore (d := d))
      ((polyGaussCore (d := d)).subtype.comp M.innerHamCore) Φ := by
  have hmap : ((polyGaussCore (d := d)).subtype.comp M.innerHamCore) = M.innerHam := by
    apply LinearMap.ext
    intro u
    exact M.subtype_innerHamCore u
  rw [hmap]
  rfl

end Model

end

end BookProof.Phi4.Model

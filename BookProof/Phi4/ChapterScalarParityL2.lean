import BookProof.Phi4.ChapterScalarMomentumGap

/-!
# The `L²` parity unitary of the continuous-momentum scalar model

`coreRot O` acts only on the Gaussian core `polyGaussCore`, so the parity commutation proved in
`ChapterScalarMomentumGap` is an identity about the core and cannot be compared with the closed
extension `clExt`. This chapter supplies the missing object: the orthogonal matrix acts on `ℝᵈ`
through the measure-preserving isometry `rotIso`, and composing `L²` functions with it is a linear
isometry `parityL2` of the whole Hilbert space. `pgFun_rotPoly` identifies `parityL2` with
`coreRot` on the core, so each core function has a unique extension to a unitary, and the closed
commutation `clExt T ∘ U = U ∘ clExt T` becomes a statement about `fieldParityL2` and `clExt`
instead of about `coreRot` alone.
-/

namespace BookProof.Phi4

open MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis BookProof.QuadraticRotation
open BookProof.YangMillsNonAbelianEsa BookProof.YangMillsHermite
open scoped Matrix InnerProductSpace

noncomputable section

variable {d : ℕ}

/-- The rotation `rotIso` acting by composition on `L²(ℝᵈ)`: a linear isometry, hence unitary. -/
def parityL2 {O : Matrix (Fin d) (Fin d) ℝ} (hO : Oᵀ * O = 1) :
    L2d d →ₗᵢ[ℂ] L2d d :=
  Lp.compMeasurePreservingₗᵢ ℂ (rotIso hO) (rotIso hO).measurePreserving

/-- On a Gaussian-core vector `pgLp p` the unitary acts as the polynomial substitution. -/
theorem parityL2_pgLp {O : Matrix (Fin d) (Fin d) ℝ} (hO : Oᵀ * O = 1)
    (p : MvPolynomial (Fin d) ℂ) :
    parityL2 hO (pgLp p) = pgLp (rotPoly O p) := by
  rw [pgLp, pgLp]
  change (Lp.compMeasurePreserving (rotIso hO) (rotIso hO).measurePreserving)
      (MemLp.toLp (pgFun p) (memLp_pgFun p)) =
    MemLp.toLp (pgFun (rotPoly O p)) (memLp_pgFun (rotPoly O p))
  rw [MeasureTheory.Lp.toLp_compMeasurePreserving (memLp_pgFun p)
    (rotIso hO).measurePreserving]
  exact MeasureTheory.MemLp.toLp_congr _ _
    (Filter.Eventually.of_forall fun x => (pgFun_rotPoly hO p x).symm)

/-- **`parityL2` extends `coreRot`.**  On the Gaussian core the unitary is the polynomial
substitution, so it restricts to the core endomorphism `coreRot O`. -/
theorem parityL2_coreRot {O : Matrix (Fin d) (Fin d) ℝ} (hO : Oᵀ * O = 1)
    (ψ : polyGaussCore (d := d)) :
    parityL2 hO (ψ : L2d d) = (coreRot O ψ : L2d d) := by
  set q := (coreRepPoly d).equiv.symm ψ with hq
  have hψ : (coreRepPoly d).equiv q = ψ := LinearEquiv.apply_symm_apply _ _
  rw [← hψ, equiv_pgLp_d q, coreRot_pgLp, parityL2_pgLp]

/-- The field-reflection `ℤ₂` parity acting on the whole `L²` space. -/
def fieldParityL2 : L2d 4 →ₗᵢ[ℂ] L2d 4 :=
  parityL2 fieldReflMatrix_orth

/-- The spatial-parity `k ↦ −k` acting on the whole `L²` space. -/
def spatialParityL2 : L2d 4 →ₗᵢ[ℂ] L2d 4 :=
  parityL2 spatialReflMatrix_orth

/-- Field reflection on `L²` restricts to `fieldParity` on the Gaussian core. -/
theorem fieldParityL2_extends (ψ : polyGaussCore (d := 4)) :
    fieldParityL2 (ψ : L2d 4) = (fieldParity ψ : L2d 4) :=
  parityL2_coreRot fieldReflMatrix_orth ψ

/-- Spatial parity on `L²` restricts to `spatialParity` on the Gaussian core. -/
theorem spatialParityL2_extends (ψ : polyGaussCore (d := 4)) :
    spatialParityL2 (ψ : L2d 4) = (spatialParity ψ : L2d 4) :=
  parityL2_coreRot spatialReflMatrix_orth ψ

/-- **The parity commutation as an identity in `L²`.**  Field reflection commutes with the
continuous-momentum inner Hamiltonian: the core identity `fieldParity_comm_innerHam`, read through
the extension `fieldParityL2_extends`.  This is the statement that was not expressible before the
`L²` unitary existed. -/
theorem fieldParityL2_comm_innerHam (p : Parameters) (ψ : polyGaussCore (d := 4)) :
    fieldParityL2 ((momContInnerDom p ψ : polyGaussCore (d := 4)) : L2d 4) =
      ((momContInnerDom p (fieldParity ψ) : polyGaussCore (d := 4)) : L2d 4) := by
  rw [fieldParityL2_extends, fieldParity_comm_innerHam]

/-- Spatial parity commutes with the continuous-momentum inner Hamiltonian, in `L²`. -/
theorem spatialParityL2_comm_innerHam (p : Parameters) (ψ : polyGaussCore (d := 4)) :
    spatialParityL2 ((momContInnerDom p ψ : polyGaussCore (d := 4)) : L2d 4) =
      ((momContInnerDom p (spatialParity ψ) : polyGaussCore (d := 4)) : L2d 4) := by
  rw [spatialParityL2_extends, spatialParity_comm_innerHam]

/-! ## Transport of the closed operator domain

The core identities above say nothing about the closed extension.  A bounded map that
intertwines the core operator with itself preserves the graph closure, so each `L²` parity
carries `clDom innerHam` into itself and conjugates `clExt innerHam`. -/

/-- Field parity maps the Gaussian core into itself on `L²`. -/
private theorem fieldParityL2_mem_core (v : polyGaussCore (d := 4)) :
    fieldParityL2 (v : L2d 4) ∈ polyGaussCore (d := 4) := by
  rw [fieldParityL2_extends]
  exact (fieldParity v).2

/-- Field parity intertwines the inner Hamiltonian with itself on the core. -/
private theorem fieldParityL2_intertwines (p : Parameters) (v : polyGaussCore (d := 4)) :
    fieldParityL2 ((momContModel p).innerHam v) =
      (momContModel p).innerHam ⟨fieldParityL2 (v : L2d 4), fieldParityL2_mem_core v⟩ := by
  change fieldParityL2 ((momContInnerDom p v : polyGaussCore (d := 4)) : L2d 4) =
    ((momContInnerDom p ⟨fieldParityL2 (v : L2d 4), fieldParityL2_mem_core v⟩ :
      polyGaussCore (d := 4)) : L2d 4)
  rw [fieldParityL2_comm_innerHam,
    show (⟨fieldParityL2 (v : L2d 4), fieldParityL2_mem_core v⟩ : polyGaussCore (d := 4)) =
      fieldParity v from Subtype.ext (fieldParityL2_extends v)]

/-- **Field parity preserves the closed domain** of the inner Hamiltonian. -/
theorem fieldParityL2_mem_clDom (p : Parameters) {x : L2d 4}
    (hx : x ∈ BookProof.EsaClosure.clDom (momContModel p).innerHam) :
    fieldParityL2 x ∈ BookProof.EsaClosure.clDom (momContModel p).innerHam :=
  mem_clDom_of_bounded_intertwines (momContModel p).innerHam (momContModel p).innerHam
    fieldParityL2.toContinuousLinearMap fieldParityL2_mem_core (fieldParityL2_intertwines p) hx

/-- **Field parity conjugates the closed inner Hamiltonian.** -/
theorem fieldParityL2_clExt (p : Parameters) (x : BookProof.EsaClosure.clDom
    (momContModel p).innerHam) :
    BookProof.EsaClosure.clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
        (momContModel p).symmetric
        ⟨fieldParityL2 (x : L2d 4), fieldParityL2_mem_clDom p x.2⟩ =
      fieldParityL2 (BookProof.EsaClosure.clExt (momContModel p).innerHam
        (polyGaussCore_dense (d := 4)) (momContModel p).symmetric x) :=
  clExt_comp_of_bounded_intertwines (momContModel p).innerHam (momContModel p).innerHam
    (polyGaussCore_dense (d := 4)) (momContModel p).symmetric (momContModel p).symmetric
    fieldParityL2.toContinuousLinearMap fieldParityL2_mem_core (fieldParityL2_intertwines p) x

/-- Spatial parity maps the Gaussian core into itself on `L²`. -/
private theorem spatialParityL2_mem_core (v : polyGaussCore (d := 4)) :
    spatialParityL2 (v : L2d 4) ∈ polyGaussCore (d := 4) := by
  rw [spatialParityL2_extends]
  exact (spatialParity v).2

/-- Spatial parity intertwines the inner Hamiltonian with itself on the core. -/
private theorem spatialParityL2_intertwines (p : Parameters) (v : polyGaussCore (d := 4)) :
    spatialParityL2 ((momContModel p).innerHam v) =
      (momContModel p).innerHam ⟨spatialParityL2 (v : L2d 4), spatialParityL2_mem_core v⟩ := by
  change spatialParityL2 ((momContInnerDom p v : polyGaussCore (d := 4)) : L2d 4) =
    ((momContInnerDom p ⟨spatialParityL2 (v : L2d 4), spatialParityL2_mem_core v⟩ :
      polyGaussCore (d := 4)) : L2d 4)
  rw [spatialParityL2_comm_innerHam,
    show (⟨spatialParityL2 (v : L2d 4), spatialParityL2_mem_core v⟩ : polyGaussCore (d := 4)) =
      spatialParity v from Subtype.ext (spatialParityL2_extends v)]

/-- **Spatial parity preserves the closed domain** of the inner Hamiltonian. -/
theorem spatialParityL2_mem_clDom (p : Parameters) {x : L2d 4}
    (hx : x ∈ BookProof.EsaClosure.clDom (momContModel p).innerHam) :
    spatialParityL2 x ∈ BookProof.EsaClosure.clDom (momContModel p).innerHam :=
  mem_clDom_of_bounded_intertwines (momContModel p).innerHam (momContModel p).innerHam
    spatialParityL2.toContinuousLinearMap spatialParityL2_mem_core
    (spatialParityL2_intertwines p) hx

/-- **Spatial parity conjugates the closed inner Hamiltonian.** -/
theorem spatialParityL2_clExt (p : Parameters) (x : BookProof.EsaClosure.clDom
    (momContModel p).innerHam) :
    BookProof.EsaClosure.clExt (momContModel p).innerHam (polyGaussCore_dense (d := 4))
        (momContModel p).symmetric
        ⟨spatialParityL2 (x : L2d 4), spatialParityL2_mem_clDom p x.2⟩ =
      spatialParityL2 (BookProof.EsaClosure.clExt (momContModel p).innerHam
        (polyGaussCore_dense (d := 4)) (momContModel p).symmetric x) :=
  clExt_comp_of_bounded_intertwines (momContModel p).innerHam (momContModel p).innerHam
    (polyGaussCore_dense (d := 4)) (momContModel p).symmetric (momContModel p).symmetric
    spatialParityL2.toContinuousLinearMap spatialParityL2_mem_core
    (spatialParityL2_intertwines p) x

/-! ## The Gaussian vacuum is parity-even

The Fock vacuum of the Gauss–polynomial core is the constant polynomial against the Gaussian
weight, `pgLp 1`.  Both reflection matrices fix it, because `rotPoly` fixes constants, and the
closed commutation above then turns that into a statement about `clExt`: the closed extension's
value at the vacuum is itself parity-even. -/

/-- The Gaussian (Fock) vacuum of the polynomial core. -/
def vacuumCore : polyGaussCore (d := 4) :=
  ⟨pgLp (1 : MvPolynomial (Fin 4) ℂ), pgLp_mem_core 1⟩

/-- Field reflection fixes the vacuum on the core. -/
theorem fieldParity_vacuumCore : fieldParity vacuumCore = vacuumCore := by
  change coreRot fieldReflMatrix ⟨pgLp (1 : MvPolynomial (Fin 4) ℂ), pgLp_mem_core 1⟩ =
    ⟨pgLp (1 : MvPolynomial (Fin 4) ℂ), pgLp_mem_core 1⟩
  rw [coreRot_pgLp, map_one]

/-- Spatial parity fixes the vacuum on the core. -/
theorem spatialParity_vacuumCore : spatialParity vacuumCore = vacuumCore := by
  change coreRot spatialReflMatrix ⟨pgLp (1 : MvPolynomial (Fin 4) ℂ), pgLp_mem_core 1⟩ =
    ⟨pgLp (1 : MvPolynomial (Fin 4) ℂ), pgLp_mem_core 1⟩
  rw [coreRot_pgLp, map_one]

/-- **The vacuum is field-parity-even in `L²`.** -/
theorem fieldParityL2_vacuumCore :
    fieldParityL2 (vacuumCore : L2d 4) = (vacuumCore : L2d 4) := by
  rw [fieldParityL2_extends, fieldParity_vacuumCore]

/-- **The vacuum is spatial-parity-even in `L²`.** -/
theorem spatialParityL2_vacuumCore :
    spatialParityL2 (vacuumCore : L2d 4) = (vacuumCore : L2d 4) := by
  rw [spatialParityL2_extends, spatialParity_vacuumCore]

/-- The vacuum, regarded as an element of the closed domain, is fixed by field parity. -/
theorem fieldParityL2_vacuumCore_clDom (p : Parameters) :
    (⟨fieldParityL2 (vacuumCore : L2d 4), fieldParityL2_mem_clDom p
        (BookProof.EsaClosure.coe_mem_clDom (momContModel p).innerHam vacuumCore)⟩ :
      BookProof.EsaClosure.clDom (momContModel p).innerHam) =
    ⟨(vacuumCore : L2d 4),
      BookProof.EsaClosure.coe_mem_clDom (momContModel p).innerHam vacuumCore⟩ :=
  Subtype.ext fieldParityL2_vacuumCore

/-- **The vacuum is parity-even under the closed extension.**  This is a corollary of
`fieldParityL2_clExt`: the closed commutation says `clExt (U x) = U (clExt x)`, and on the vacuum
`U` fixes the argument, so `clExt`'s value at the vacuum is fixed by `U` as well. -/
theorem fieldParityL2_clExt_vacuumCore (p : Parameters) :
    fieldParityL2 (BookProof.EsaClosure.clExt (momContModel p).innerHam
        (polyGaussCore_dense (d := 4)) (momContModel p).symmetric
        ⟨(vacuumCore : L2d 4),
          BookProof.EsaClosure.coe_mem_clDom (momContModel p).innerHam vacuumCore⟩) =
      BookProof.EsaClosure.clExt (momContModel p).innerHam
        (polyGaussCore_dense (d := 4)) (momContModel p).symmetric
        ⟨(vacuumCore : L2d 4),
          BookProof.EsaClosure.coe_mem_clDom (momContModel p).innerHam vacuumCore⟩ := by
  have h := fieldParityL2_clExt p ⟨(vacuumCore : L2d 4),
    BookProof.EsaClosure.coe_mem_clDom (momContModel p).innerHam vacuumCore⟩
  rw [fieldParityL2_vacuumCore_clDom p] at h
  exact h.symm

/-- The same statement for spatial parity. -/
theorem spatialParityL2_clExt_vacuumCore (p : Parameters) :
    spatialParityL2 (BookProof.EsaClosure.clExt (momContModel p).innerHam
        (polyGaussCore_dense (d := 4)) (momContModel p).symmetric
        ⟨(vacuumCore : L2d 4),
          BookProof.EsaClosure.coe_mem_clDom (momContModel p).innerHam vacuumCore⟩) =
      BookProof.EsaClosure.clExt (momContModel p).innerHam
        (polyGaussCore_dense (d := 4)) (momContModel p).symmetric
        ⟨(vacuumCore : L2d 4),
          BookProof.EsaClosure.coe_mem_clDom (momContModel p).innerHam vacuumCore⟩ := by
  have h := spatialParityL2_clExt p ⟨(vacuumCore : L2d 4),
    BookProof.EsaClosure.coe_mem_clDom (momContModel p).innerHam vacuumCore⟩
  have hfix : (⟨spatialParityL2 (vacuumCore : L2d 4),
      spatialParityL2_mem_clDom p
        (BookProof.EsaClosure.coe_mem_clDom (momContModel p).innerHam vacuumCore)⟩ :
      BookProof.EsaClosure.clDom (momContModel p).innerHam) =
    ⟨(vacuumCore : L2d 4),
      BookProof.EsaClosure.coe_mem_clDom (momContModel p).innerHam vacuumCore⟩ :=
    Subtype.ext spatialParityL2_vacuumCore
  rw [hfix] at h
  exact h.symm

set_option maxHeartbeats 800000 in
/-- Field reflection is an involution on the whole `L²` space, not only the core. -/
theorem fieldParityL2_involutive (ψ : L2d 4) :
    fieldParityL2 (fieldParityL2 ψ) = ψ := by
  have heq : (fun v : L2d 4 => fieldParityL2 (fieldParityL2 v)) = fun v => v := by
    apply Continuous.ext_on polyGaussCore_dense
    · fun_prop
    · fun_prop
    · intro v hv
      let w : polyGaussCore (d := 4) := ⟨v, hv⟩
      change fieldParityL2 (fieldParityL2 (w : L2d 4)) = (w : L2d 4)
      rw [fieldParityL2_extends, fieldParityL2_extends]
      rw [fieldParity_involutive]
  exact congrFun heq ψ

set_option maxHeartbeats 800000 in
/-- Spatial parity is an involution on the whole `L²` space. -/
theorem spatialParityL2_involutive (ψ : L2d 4) :
    spatialParityL2 (spatialParityL2 ψ) = ψ := by
  have heq : (fun v : L2d 4 => spatialParityL2 (spatialParityL2 v)) = fun v => v := by
    apply Continuous.ext_on polyGaussCore_dense
    · fun_prop
    · fun_prop
    · intro v hv
      let w : polyGaussCore (d := 4) := ⟨v, hv⟩
      change spatialParityL2 (spatialParityL2 (w : L2d 4)) = (w : L2d 4)
      rw [spatialParityL2_extends, spatialParityL2_extends]
      rw [spatialParity_involutive]
  exact congrFun heq ψ

end

end BookProof.Phi4

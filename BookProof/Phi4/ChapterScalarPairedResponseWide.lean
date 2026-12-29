import BookProof.Phi4.ChapterScalarPairedResponseWindow

/-!
# Dimensionless wide Mehler model for the `spread` paired-response cell (`X3c`)

The `spread` cell uses `width_k = 1.5`.  In the Rust continuous-momentum
exporter, `width_k` enters through the dimensionless Mehler coordinates
`q_r = k_r / width_k`: the gradient form is multiplied by `width_k`.  The
model below records that factor in the standard four-dimensional Hermite
coordinates.  At `w = 1` it has the same inner operator as `momContModel`; at
`w = 3 / 2` its angular forms carry the `width_k = 1.5` coefficient, while the
basis remains the standard Hermite window of `ChapterScalarPairedResponseWindow`.

Everything is `sorry`-free and `axiom`-free.
-/

namespace BookProof.Phi4.PairedResponseWide

open MvPolynomial BookProof.HermiteProductCore BookProof.YangMillsHermite
open BookProof.YangMillsNonAbelianEsa
open BookProof.ChapterStoneResolvent BookProof.EsaClosure BookProof.StoneBridge
open BookProof.Phi4

/-- The continuous scalar model in dimensionless Mehler coordinates with
momentum-width factor `w`; `w = 1` is `momContModel`. -/
noncomputable def pairedWideModel (p : Parameters) (w : ℝ) : Model 4 1 4 where
  momentum := fun _ => 0
  distinct := fun _ _ _ => Subsingleton.elim _ _
  form := Fin.cases (wall 0 (Real.sqrt (p.coupling / 2)) (p.vev ^ 2))
    (fun i => (w : ℂ) • (X i.succ * X 0))
  real_form := Fin.cases (real_wall ..)
    (fun i => RealCoeff.smul ((realCoeff_X i.succ).mul (realCoeff_X 0)))

theorem pairedWideModel_one_form (p : Parameters) :
    (pairedWideModel p 1).form = (momContModel p).form := by
  funext j
  fin_cases j <;> simp [pairedWideModel, momContModel]

theorem pairedWideModel_one_innerHam (p : Parameters) :
    (pairedWideModel p 1).innerHam = (momContModel p).innerHam := by
  change weylPoly (fun _ : Fin 1 => (0 : Fin 4)) (pairedWideModel p 1).form =
    weylPoly (fun _ : Fin 1 => (0 : Fin 4)) (momContModel p).form
  rw [pairedWideModel_one_form p]

theorem pairedWideModel_form_succ (p : Parameters) (w : ℝ) (i : Fin 3) :
    (pairedWideModel p w).form i.succ =
      (w : ℂ) • (X i.succ * X 0) := rfl

/-- The `spread` cell's `width_k = 1.5` enters each angular form with
coefficient `3 / 2`. -/
theorem pairedSpreadModel_gradient_form (p : Parameters) (i : Fin 3) :
    (pairedWideModel p (3 / 2)).form i.succ =
      (((3 / 2 : ℝ) : ℂ)) • (X i.succ * X 0) := rfl

/-- The bundled self-adjoint extension of the wide inner Hamiltonian. -/
noncomputable def pairedWideSelfAdjoint (p : Parameters) (w : ℝ) :
    UnboundedSelfAdjoint (L2d 4) :=
  ((pairedWideModel p w).inner_flow).choose

/-- The Stone flow of `pairedWideSelfAdjoint`. -/
noncomputable def pairedWideStoneFlow (p : Parameters) (w : ℝ) :
    ℝ → (L2d 4 →L[ℂ] L2d 4) :=
  ((pairedWideModel p w).inner_flow).choose_spec.choose

/-- The wide flow extends the wide inner Hamiltonian on the polynomial core. -/
theorem pairedWideStoneFlow_isSelfAdjointExtension (p : Parameters) (w : ℝ) :
    IsSelfAdjointExtension (pairedWideModel p w).innerHam
      (pairedWideSelfAdjoint p w).op :=
  ((pairedWideModel p w).inner_flow).choose_spec.choose_spec.1

/-- The wide flow is a Stone flow. -/
theorem pairedWideStoneFlow_isStoneFlow (p : Parameters) (w : ℝ) :
    IsStoneFlow (pairedWideSelfAdjoint p w) (pairedWideStoneFlow p w) :=
  ((pairedWideModel p w).inner_flow).choose_spec.choose_spec.2

end BookProof.Phi4.PairedResponseWide

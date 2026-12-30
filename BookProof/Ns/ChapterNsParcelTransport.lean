import BookProof.ChapterL2TensorPowerUnitary
import BookProof.Toolbox.ChapterTensorPermutation
import BookProof.Ns.ChapterNsFourierElimination
import BookProof.Ns.ChapterNsOneBodyDGamma
import BookProof.Qym.ChapterYangMillsMomCont

/-!
# Operator-level parcel-sector transport for Navier–Stokes

The parcel-sector unitary
`nsParcelSectorUnitary n : L²(ℝ⁶)^{⊗̂n} ≃ L²(ℝ^{6n})` was identified at the
Hilbert-space level in `ChapterL2TensorPowerUnitary`.  This module proves the
pure-tensor formula and the Gauss–polynomial core transport needed to compare
operators on the `n`-parcel sector.
-/

namespace BookProof.NsParcelTransport

open MeasureTheory
open scoped TensorProduct
open BookProof.TensorCore BookProof.TensorPerm BookProof.HermiteProductCore
open BookProof.YangMillsHermite BookProof.YangMillsNonAbelianEsa BookProof.YangMillsMomCont
open BookProof.YangMillsFriedrichs
open BookProof.SecondQuantizationCore BookProof.L2TensorPower
open BookProof.NsFullEuler BookProof.NsOneBody

noncomputable section

/-! ## Pure tensors under the sector unitary -/

/-- The tail map on product coordinates is quasi-measure-preserving (the product
measure of an infinite σ-finite measure is not preserved by projection, but null
sets still pull back to null sets). -/
theorem quasiMeasurePreserving_piTail {V : Type} [MeasurableSpace V]
    (μ : Measure V) [SigmaFinite μ] (n : ℕ) :
    MeasureTheory.Measure.QuasiMeasurePreserving
      (Fin.tail : (Fin (n + 1) → V) → (Fin n → V))
      (piMeasure μ (n + 1)) (piMeasure μ n) := by
  have hfun : (Fin.tail : (Fin (n + 1) → V) → (Fin n → V)) =
      Prod.snd ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => V) 0) := by
    funext x
    simp [MeasurableEquiv.piFinSuccAbove_apply]
  rw [hfun]
  have hsplit : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => V) 0)
      (piMeasure μ (n + 1)) (μ.prod (piMeasure μ n)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
  exact (MeasureTheory.Measure.quasiMeasurePreserving_snd
    (μ := μ) (ν := piMeasure μ n)).comp hsplit.quasiMeasurePreserving

/-- `tensorPowUnitary` on a pure tensor is the product of the component functions. -/
theorem tensorPowUnitary_purePow_ae {V : Type} [MeasurableSpace V]
    (μ : Measure V) [SigmaFinite μ] (n : ℕ) (f : Fin n → Lp ℂ 2 μ) :
    (tensorPowUnitary μ n
        (purePow (L2Space μ) n f) : (Fin n → V) → ℂ)
      =ᵐ[piMeasure μ n] fun x => ∏ i, (f i : V → ℂ) (x i) := by
  induction n with
  | zero =>
      have hco : tensorPowUnitary μ 0 (purePow (L2Space μ) 0 f) =
          embPow μ 0 (purePow (L2Space μ) 0 f) := tensorPowUnitary_coe μ 0 _
      rw [hco]
      have h1 : embPow μ 0 (purePow (L2Space μ) 0 f) = onePt μ := by
        rw [show purePow (L2Space μ) 0 f = (1 : ℂ) from rfl]
        change LinearIsometry.toSpanSingleton ℂ
          (Lp ℂ 2 (piMeasure μ 0)) (norm_onePt μ) (1 : ℂ) = onePt μ
        rw [LinearIsometry.toSpanSingleton_apply]
        simp
      rw [h1]
      have h2 : (onePt μ : (Fin 0 → V) → ℂ) =ᵐ[piMeasure μ 0]
          Set.indicator Set.univ fun _ => 1 := indicatorConstLp_coeFn
      filter_upwards [h2] with x hx
      simp [hx]
  | succ n ih =>
      have hco : tensorPowUnitary μ (n + 1) (purePow (L2Space μ) (n + 1) f) =
          embPow μ (n + 1) (purePow (L2Space μ) (n + 1) f) :=
        tensorPowUnitary_coe μ (n + 1) _
      rw [hco, purePow_succ]
      have ihEmb : (embPow μ n (purePow (L2Space μ) n (Fin.tail f)) :
          (Fin n → V) → ℂ) =ᵐ[piMeasure μ n]
          fun y => ∏ i : Fin n, ((Fin.tail f i : Lp ℂ 2 μ) : V → ℂ) (y i) := by
        simpa only [tensorPowUnitary_coe] using ih (Fin.tail f)
      have htail : ((fun x : Fin (n + 1) → V =>
          (embPow μ n (purePow (L2Space μ) n (Fin.tail f)) : (Fin n → V) → ℂ)
            (Fin.tail x)) : (Fin (n + 1) → V) → ℂ)
          =ᵐ[piMeasure μ (n + 1)]
          fun x => ∏ i : Fin n, (f i.succ : V → ℂ) (x i.succ) := by
        have hcomp := (quasiMeasurePreserving_piTail μ n).ae_eq_comp ihEmb
        filter_upwards [hcomp] with x hx
        simpa [Fin.tail] using hx
      have h1 := embPow_succ_tmul_ae (μ := μ) n (f 0)
        (purePow (L2Space μ) n (Fin.tail f))
      filter_upwards [h1, htail] with x hx hxt
      rw [hx, hxt, Fin.prod_univ_succ]

/-- The pure-tensor formula for the Navier–Stokes parcel-sector unitary. -/
theorem nsParcelSectorUnitary_purePow_ae (n : ℕ) (f : Fin n → L2d 6) :
    (nsParcelSectorUnitary n
        (sectorEmb (BookProof.YangMillsNonAbelianEsa.L2dSpace 6) n
          (purePow (BookProof.YangMillsNonAbelianEsa.L2dSpace 6) n f)) :
        Vd (n * 6) → ℂ)
      =ᵐ[volume]
      fun v => ∏ i, (f i : Vd 6 → ℂ) (blockSplit n 6 v i) := by
  let h : Lp ℂ 2 (volume : Measure (Fin n → Vd 6)) :=
    l2dSectorUnitary 6 n
      (sectorEmb (BookProof.YangMillsNonAbelianEsa.L2dSpace 6) n
        (purePow (BookProof.YangMillsNonAbelianEsa.L2dSpace 6) n f))
  have hrel := mpEquivUnitary_apply (blockSplit n 6) (blockJoin n 6)
    (measurePreserving_blockSplit n 6) (measurePreserving_blockJoin n 6)
    (blockJoin_blockSplit n 6) h
  have hinner : (h : (Fin n → Vd 6) → ℂ) =ᵐ[(volume : Measure (Fin n → Vd 6))]
      fun x => ∏ i, (f i : Vd 6 → ℂ) (x i) := by
    have hEq : h = tensorPowUnitary (volume : Measure (Vd 6)) n
        (purePow (L2Space (volume : Measure (Vd 6))) n f) := by
      change tensorPowUnitary (volume : Measure (Vd 6)) n
        ((sectorEmb (BookProof.YangMillsNonAbelianEsa.L2dSpace 6) n
          (purePow (BookProof.YangMillsNonAbelianEsa.L2dSpace 6) n f) :
            fockSector (BookProof.YangMillsNonAbelianEsa.L2dSpace 6) n)) =
        tensorPowUnitary (volume : Measure (Vd 6)) n
          (purePow (L2Space (volume : Measure (Vd 6))) n f)
      rfl
    rw [hEq]
    simpa [piMeasure] using tensorPowUnitary_purePow_ae (volume : Measure (Vd 6)) n f
  have hcomp := (measurePreserving_blockSplit n 6).quasiMeasurePreserving.ae_eq_comp hinner
  have hleft : (nsParcelSectorUnitary n
      (sectorEmb (BookProof.YangMillsNonAbelianEsa.L2dSpace 6) n
        (purePow (BookProof.YangMillsNonAbelianEsa.L2dSpace 6) n f)) :
        Vd (n * 6) → ℂ)
      =ᵐ[volume]
      fun v => (h : (Fin n → Vd 6) → ℂ) (blockSplit n 6 v) := by
    simpa only [nsParcelSectorUnitary, parcelSectorUnitary, h, parcelRelabel,
      LinearIsometryEquiv.trans_apply] using hrel
  filter_upwards [hleft, hcomp] with v hv hc
  simp only [Function.comp_apply] at hc
  rw [hv, hc]

/-- Evaluation of a lifted one-parcel polynomial at an `n`-parcel vector. -/
theorem eval_liftParcel {n : ℕ} (p : Fin n) (f : MvPolynomial (Fin 6) ℂ)
    (v : Vd (n * 6)) :
    MvPolynomial.eval (fun k : Fin (n * 6) => ((v k : ℝ) : ℂ))
        (liftParcel (n := n) p f)
      = MvPolynomial.eval
          (fun j : Fin 6 => ((v (redIdx p j) : ℝ) : ℂ)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [liftParcel]
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f j hf =>
      simp only [map_mul, hf, MvPolynomial.eval_X]
      simp [liftParcel]

/-- The Gaussian factor splits across parcel blocks. -/
theorem gaussD_blockSplit (n : ℕ) (v : Vd (n * 6)) :
    gaussD v = ∏ p : Fin n, gaussD (blockSplit n 6 v p) := by
  have hsq : ∑ p : Fin n, ‖blockSplit n 6 v p‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq_sum v]
    calc ∑ p : Fin n, ‖blockSplit n 6 v p‖ ^ 2
        = ∑ p : Fin n, ∑ j : Fin 6, (v (redIdx p j)) ^ 2 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [norm_sq_eq_sum]
          rfl
      _ = ∑ q : Fin n × Fin 6, (v (finProdFinEquiv q)) ^ 2 := by
          rw [Fintype.sum_prod_type]
          rfl
      _ = ∑ k : Fin (n * 6), (v k) ^ 2 :=
          Equiv.sum_comp finProdFinEquiv (fun k : Fin (n * 6) => (v k) ^ 2)
  simp only [gaussD]
  rw [← Real.exp_sum Finset.univ (fun p : Fin n => -‖blockSplit n 6 v p‖ ^ 2 / 4)]
  congr 1
  rw [← Finset.sum_div, Finset.sum_neg_distrib, hsq]

/-- The product polynomial of parcelwise Gauss–polynomials evaluates to the product
of the one-parcel Gauss–polynomials on the block coordinates. -/
theorem pgFun_prod_liftParcel (n : ℕ)
    (f : Fin n → MvPolynomial (Fin 6) ℂ) (v : Vd (n * 6)) :
    pgFun (∏ p : Fin n, liftParcel (n := n) p (f p)) v
      = ∏ p : Fin n, pgFun (f p) (blockSplit n 6 v p) := by
  unfold pgFun
  have heval : MvPolynomial.eval (fun k : Fin (n * 6) => ((v k : ℝ) : ℂ))
        (∏ p : Fin n, liftParcel (n := n) p (f p))
      = ∏ p : Fin n, MvPolynomial.eval
          (fun j : Fin 6 => ((blockSplit n 6 v p j : ℝ) : ℂ)) (f p) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [eval_liftParcel (n := n) p (f p) v]
    congr 1
  rw [heval, gaussD_blockSplit n v, Complex.ofReal_prod, Finset.prod_mul_distrib]

/-- The parcel-sector unitary maps the pure tensor of Gauss–polynomials to the
`n`-parcel Gauss–polynomial of the product polynomial. -/
theorem nsParcelSectorUnitary_purePow_pgLp (n : ℕ)
    (f : Fin n → MvPolynomial (Fin 6) ℂ) :
    nsParcelSectorUnitary n
        (sectorEmb (BookProof.YangMillsNonAbelianEsa.L2dSpace 6) n
          (purePow (BookProof.YangMillsNonAbelianEsa.L2dSpace 6) n
            (fun i => pgLp (f i))))
      = pgLp (∏ i : Fin n, liftParcel (n := n) i (f i)) := by
  refine Lp.ext ?_
  have hpure := nsParcelSectorUnitary_purePow_ae n (fun i => pgLp (f i))
  have hpg := pgLp_coeFn (d := n * 6)
    (∏ i : Fin n, liftParcel (n := n) i (f i))
  have hcoord : ∀ i : Fin n, MeasureTheory.Measure.QuasiMeasurePreserving
      (fun v : Vd (n * 6) => blockSplit n 6 v i) volume volume := by
    intro i
    have heval := MeasureTheory.Measure.quasiMeasurePreserving_eval
      (μ := fun _ : Fin n => (volume : Measure (Vd 6))) i
    exact heval.comp (measurePreserving_blockSplit n 6).quasiMeasurePreserving
  have hf_ae : ∀ i : Fin n,
      ((fun v : Vd (n * 6) => (pgLp (f i) : Vd 6 → ℂ) (blockSplit n 6 v i)) :
        Vd (n * 6) → ℂ)
        =ᵐ[volume] fun v => pgFun (f i) (blockSplit n 6 v i) := by
    intro i
    exact (hcoord i).ae_eq_comp (pgLp_coeFn (d := 6) (f i))
  have hall : ∀ s : Finset (Fin n),
      (∀ᵐ v ∂volume, ∀ i ∈ s,
        (pgLp (f i) : Vd 6 → ℂ) (blockSplit n 6 v i)
          = pgFun (f i) (blockSplit n 6 v i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
        filter_upwards [hf_ae i, ih] with v hv hvs
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · exact hv
        · exact hvs j hjs
  have hprod_ae :
      ((fun v : Vd (n * 6) =>
          ∏ i : Fin n, (pgLp (f i) : Vd 6 → ℂ) (blockSplit n 6 v i)) :
        Vd (n * 6) → ℂ)
        =ᵐ[volume] fun v =>
          ∏ i : Fin n, pgFun (f i) (blockSplit n 6 v i) := by
    filter_upwards [hall Finset.univ] with v hv
    refine Finset.prod_congr rfl fun i _ => hv i (Finset.mem_univ i)
  have hRhs : (pgLp (∏ i : Fin n, liftParcel (n := n) i (f i)) :
        Vd (n * 6) → ℂ)
      =ᵐ[volume] fun v =>
        ∏ i : Fin n, (pgLp (f i) : Vd 6 → ℂ) (blockSplit n 6 v i) := by
    filter_upwards [hpg, hprod_ae] with v hvR hvP
    rw [hvR, pgFun_prod_liftParcel]
    exact hvP.symm
  filter_upwards [hpure, hRhs] with v hv hR
  exact hv.trans hR.symm

/-! ## The algebraic tensor-power derivation on pure tensors -/

/-- The inclusion `D₂^{⊗n} → H^{⊗n}` sends a pure tensor to a pure tensor. -/
theorem inclPow_purePow {Hs : IPSpace} {D₂ : Submodule ℂ Hs.carrier} (n : ℕ)
    (f : Fin n → D₂) :
    inclPow Hs D₂ n (purePow (domSpace Hs D₂) n f)
      = purePow Hs n (fun i => (f i : Hs.carrier)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [purePow_succ, inclPow_tmul, purePow_succ]
      congr 1
      exact ih (Fin.tail f)

/-- On a pure tensor, the sector derivation is the sum over slots of the one-particle
operator in that slot. -/
theorem derPow_purePow {Hs : IPSpace} {D₂ : Submodule ℂ Hs.carrier}
    (A : D₂ →ₗ[ℂ] Hs.carrier) (n : ℕ) (f : Fin n → D₂) :
    derPow Hs D₂ A n (purePow (domSpace Hs D₂) n f)
      = ∑ p : Fin n,
          purePow Hs n (fun i : Fin n =>
            if i = p then A (f i) else (f i : Hs.carrier)) := by
  induction n with
  | zero => simp [derPow, purePow]
  | succ n ih =>
      rw [purePow_succ, derPow_tmul, inclPow_purePow, ih, Fin.sum_univ_succ]
      have hhead : A (f 0) ⊗ₜ[ℂ] purePow Hs n
          (fun i : Fin n => ((Fin.tail f i : D₂) : Hs.carrier))
          = purePow Hs (n + 1) (fun i : Fin (n + 1) =>
              if i = 0 then A (f i) else (f i : Hs.carrier)) := by
        rw [purePow_succ]
        congr 2
      rw [hhead]
      congr 1
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [purePow_succ]
      have h0 : ¬ ((0 : Fin (n + 1)) = q.succ) := by
        intro h
        exact Fin.succ_ne_zero q h.symm
      simp only [if_neg h0]
      congr 1
      congr 1
      funext i
      simp only [Fin.tail]
      by_cases hi : i = q
      · subst hi
        simp
      · simp [hi, Fin.succ_inj]

/-! ## Parcel-polynomial algebra -/

/-- The product polynomial attached to one polynomial per parcel. -/
def parcelPoly (n : ℕ) (f : Fin n → MvPolynomial (Fin 6) ℂ) :
    MvPolynomial (Fin (n * 6)) ℂ :=
  ∏ i : Fin n, liftParcel (n := n) i (f i)

/-- A lifted polynomial depends only on its own parcel block, so a derivative in another
parcel's block vanishes. -/
theorem pderiv_liftParcel_of_ne {n : ℕ} {p i : Fin n} (hpi : i ≠ p)
    (j : Fin 6) (f : MvPolynomial (Fin 6) ℂ) :
    MvPolynomial.pderiv (redIdx p j) (liftParcel (n := n) i f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [liftParcel]
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f r hf =>
      rw [map_mul (liftParcel (n := n) i) f (MvPolynomial.X r),
        MvPolynomial.pderiv_mul, hf, liftParcel_X]
      have hne : redIdx p j ≠ redIdx i r := by
        intro h
        have hpair := finProdFinEquiv.injective h
        exact hpi (congrArg Prod.fst hpair).symm
      rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hne)]
      simp

/-- Lifting commutes with partial differentiation in the matching coordinates. -/
theorem pderiv_liftParcel {n : ℕ} (p : Fin n) (j : Fin 6)
    (f : MvPolynomial (Fin 6) ℂ) :
    MvPolynomial.pderiv (redIdx p j) (liftParcel (n := n) p f)
      = liftParcel (n := n) p (MvPolynomial.pderiv j f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [liftParcel]
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f r hf =>
      have hX : MvPolynomial.pderiv (redIdx p j)
          (liftParcel (n := n) p (MvPolynomial.X r))
          = liftParcel (n := n) p (MvPolynomial.pderiv j (MvPolynomial.X r)) := by
        by_cases hjr : j = r
        · subst hjr
          simp [liftParcel]
        · have hne : redIdx p j ≠ redIdx p r := by
            intro h
            exact hjr (congrArg Prod.snd (finProdFinEquiv.injective h))
          rw [liftParcel_X, MvPolynomial.pderiv_X_of_ne (Ne.symm hne),
            MvPolynomial.pderiv_X_of_ne (fun h => hjr h.symm)]
          simp [liftParcel]
      calc MvPolynomial.pderiv (redIdx p j)
            (liftParcel (n := n) p (f * MvPolynomial.X r))
          = MvPolynomial.pderiv (redIdx p j)
              (liftParcel (n := n) p f * liftParcel (n := n) p (MvPolynomial.X r)) := by
              rw [map_mul (liftParcel (n := n) p)]
        _ = MvPolynomial.pderiv (redIdx p j) (liftParcel (n := n) p f) *
              liftParcel (n := n) p (MvPolynomial.X r) +
            liftParcel (n := n) p f *
              MvPolynomial.pderiv (redIdx p j) (liftParcel (n := n) p (MvPolynomial.X r)) := by
              rw [MvPolynomial.pderiv_mul]
        _ = liftParcel (n := n) p (MvPolynomial.pderiv j f) *
              liftParcel (n := n) p (MvPolynomial.X r) +
            liftParcel (n := n) p f *
              liftParcel (n := n) p (MvPolynomial.pderiv j (MvPolynomial.X r)) := by
              rw [hf, hX]
        _ = liftParcel (n := n) p (MvPolynomial.pderiv j (f * MvPolynomial.X r)) := by
              rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul]

/-- Momentum `π_k` applied to a product whose second factor is independent of `x_k`. -/
theorem momOp_mul_of_pderiv_zero {d : ℕ} (k : Fin d) {A B : MvPolynomial (Fin d) ℂ}
    (hB : MvPolynomial.pderiv k B = 0) :
    momOp k (A * B) = momOp k A * B := by
  simp only [momOp_apply, MvPolynomial.pderiv_mul, hB, mul_zero, add_zero,
    MvPolynomial.smul_eq_C_mul]
  ring

theorem liftParcel_smul {n : ℕ} (p : Fin n) (c : ℂ)
    (f : MvPolynomial (Fin 6) ℂ) :
    liftParcel (n := n) p (c • f) = c • liftParcel (n := n) p f := by
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, liftParcel_C]

/-- Momentum in a parcel block commutes with the lift. -/
theorem momOp_liftParcel {n : ℕ} (p : Fin n) (j : Fin 6)
    (f : MvPolynomial (Fin 6) ℂ) :
    momOp (redIdx p j) (liftParcel (n := n) p f)
      = liftParcel (n := n) p (momOp j f) := by
  rw [momOp_apply, momOp_apply, pderiv_liftParcel]
  rw [liftParcel_smul, map_sub, liftParcel_smul, map_mul, liftParcel_X]

/-- The product polynomial splits as one lifted factor times the product of the others. -/
theorem parcelPoly_eq_mul_erase {n : ℕ} (f : Fin n → MvPolynomial (Fin 6) ℂ)
    (p : Fin n) :
    parcelPoly n f
      = liftParcel (n := n) p (f p) *
          Finset.prod (Finset.univ.erase p) (fun i => liftParcel (n := n) i (f i)) := by
  classical
  unfold parcelPoly
  exact (Finset.mul_prod_erase Finset.univ
    (fun i => liftParcel (n := n) i (f i)) (Finset.mem_univ p)).symm

/-- The other-parcel product is independent of a coordinate in parcel `p`. -/
theorem pderiv_prod_erase_liftParcel {n : ℕ} (f : Fin n → MvPolynomial (Fin 6) ℂ)
    (p : Fin n) (j : Fin 6) :
    MvPolynomial.pderiv (redIdx p j)
        (Finset.prod (Finset.univ.erase p)
          (fun i => liftParcel (n := n) i (f i))) = 0 := by
  classical
  have hmain : ∀ s : Finset (Fin n), s ⊆ Finset.univ.erase p →
      MvPolynomial.pderiv (redIdx p j)
        (Finset.prod s (fun i => liftParcel (n := n) i (f i))) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro _
        simp
    | insert a s ha ih =>
        intro hsub
        have hap : a ≠ p :=
          (Finset.mem_erase.mp (hsub (Finset.mem_insert_self a s))).1
        have hs : s ⊆ Finset.univ.erase p := fun x hx =>
          hsub (Finset.mem_insert_of_mem hx)
        rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul,
          pderiv_liftParcel_of_ne hap, zero_mul, zero_add, ih hs, mul_zero]
  exact hmain (Finset.univ.erase p) (fun _ hx => hx)

/-- The polynomial-level one-parcel Hamiltonian `H_sp`. -/
def spHamPoly (nu : ℝ) (k : Fin 3 → ℝ) :
    Module.End ℂ (MvPolynomial (Fin 6) ℂ) :=
  (((1 / 2 : ℝ) : ℂ)) •
    ((∑ i : Fin 6, (momOp i).comp (momOp i)) +
      ∑ r : Fin 7, (mulOp (spFormPoly nu k r)).comp (mulOp (spFormPoly nu k r)))

/-- The `n`-parcel slot sum of a polynomial-level one-parcel operator. -/
def slotPoly (n : ℕ) (f : Fin n → MvPolynomial (Fin 6) ℂ)
    (W : Module.End ℂ (MvPolynomial (Fin 6) ℂ)) :
    MvPolynomial (Fin (n * 6)) ℂ :=
  ∑ p : Fin n, liftParcel (n := n) p (W (f p)) *
    Finset.prod (Finset.univ.erase p) (fun i => liftParcel (n := n) i (f i))

/-- `pgLp` is additive on finite sums. -/
theorem pgLp_sum {d : ℕ} {ι : Type*} [Fintype ι]
    (g : ι → MvPolynomial (Fin d) ℂ) :
    (∑ i, pgLp (g i)) = pgLp (∑ i, g i) := by
  rw [← HermiteProductCore.pgMap_apply, map_sum]
  rfl

/-- The one-parcel Hamiltonian acts on a Gauss polynomial by `spHamPoly`. -/
theorem spHam_pgLp (nu : ℝ) (k : Fin 3 → ℝ) (f : MvPolynomial (Fin 6) ℂ) :
    spHam (coreRepPoly 6) nu k ⟨pgLp f, pgLp_mem_core f⟩
      = pgLp (spHamPoly nu k f) := by
  have hsp : spHam (coreRepPoly 6) nu k =
      weylPoly (id : Fin 6 → Fin 6) (spFormPoly nu k) := rfl
  rw [hsp, weylPoly_apply_pgLp (d := 6) id (spFormPoly nu k) f]
  rfl

/-- `pgLp` is additive. -/
theorem pgLp_add {d : ℕ} (p q : MvPolynomial (Fin d) ℂ) :
    pgLp (p + q) = pgLp p + pgLp q := by
  rw [← HermiteProductCore.pgMap_apply, ← HermiteProductCore.pgMap_apply,
    ← HermiteProductCore.pgMap_apply, map_add]

/-- `pgLp` is complex-linear. -/
theorem pgLp_smul {d : ℕ} (c : ℂ) (p : MvPolynomial (Fin d) ℂ) :
    pgLp (c • p) = c • pgLp p := by
  rw [← HermiteProductCore.pgMap_apply, ← HermiteProductCore.pgMap_apply, map_smul]

theorem momOp_parcelPoly {n : ℕ} (f : Fin n → MvPolynomial (Fin 6) ℂ)
    (p : Fin n) (j : Fin 6) :
    momOp (redIdx p j) (parcelPoly n f)
      = liftParcel (n := n) p (momOp j (f p)) *
          Finset.prod (Finset.univ.erase p) (fun i => liftParcel (n := n) i (f i)) := by
  rw [parcelPoly_eq_mul_erase f p]
  rw [momOp_mul_of_pderiv_zero (redIdx p j) (pderiv_prod_erase_liftParcel f p j),
    momOp_liftParcel]

theorem momOp_momOp_parcelPoly {n : ℕ} (f : Fin n → MvPolynomial (Fin 6) ℂ)
    (p : Fin n) (j : Fin 6) :
    momOp (redIdx p j) (momOp (redIdx p j) (parcelPoly n f))
      = liftParcel (n := n) p (momOp j (momOp j (f p))) *
          Finset.prod (Finset.univ.erase p) (fun i => liftParcel (n := n) i (f i)) := by
  rw [momOp_parcelPoly f p j]
  rw [momOp_mul_of_pderiv_zero (redIdx p j) (pderiv_prod_erase_liftParcel f p j),
    momOp_liftParcel]

theorem liftParcel_mul_parcelPoly {n : ℕ} (f : Fin n → MvPolynomial (Fin 6) ℂ)
    (p : Fin n) (F : MvPolynomial (Fin 6) ℂ) :
    liftParcel (n := n) p F * parcelPoly n f
      = liftParcel (n := n) p (F * f p) *
          Finset.prod (Finset.univ.erase p) (fun i => liftParcel (n := n) i (f i)) := by
  rw [parcelPoly_eq_mul_erase f p, ← mul_assoc, ← map_mul (liftParcel (n := n) p)]

theorem liftParcel_mul_mul_parcelPoly {n : ℕ}
    (f : Fin n → MvPolynomial (Fin 6) ℂ) (p : Fin n)
    (F : MvPolynomial (Fin 6) ℂ) :
    liftParcel (n := n) p F * (liftParcel (n := n) p F * parcelPoly n f)
      = liftParcel (n := n) p (F * (F * f p)) *
          Finset.prod (Finset.univ.erase p) (fun i => liftParcel (n := n) i (f i)) := by
  rw [liftParcel_mul_parcelPoly f p F, ← mul_assoc, ← map_mul (liftParcel (n := n) p)]

theorem parcelPi_pgLp {n : ℕ} (p : Fin n) (i : Fin 6) (P : MvPolynomial (Fin (n * 6)) ℂ) :
    parcelPi n p i ⟨pgLp P, pgLp_mem_core P⟩
      = ⟨pgLp (momOp (redIdx p i) P), pgLp_mem_core _⟩ := by
  unfold parcelPi
  exact op_pgLp_d (momOp (redIdx p i)) P

theorem parcelField_pgLp (nu : ℝ) (k : Fin 3 → ℝ) (n : ℕ) (p : Fin n)
    (r : Fin 7) (P : MvPolynomial (Fin (n * 6)) ℂ) :
    parcelField nu k n p r ⟨pgLp P, pgLp_mem_core P⟩
      = ⟨pgLp (liftParcel (n := n) p (spFormPoly nu k r) * P), pgLp_mem_core _⟩ := by
  unfold parcelField
  simpa [mulOp_apply] using op_pgLp_d (mulOp (liftParcel (n := n) p (spFormPoly nu k r))) P

set_option maxHeartbeats 1000000 in
-- The Weyl sum over both the six moments and seven forms needs extra elaboration budget.
/-- **One parcel of `redHam` on a pure product polynomial.** -/
theorem redParcelHam_pgLp (nu : ℝ) (k : Fin 3 → ℝ) (n : ℕ)
    (f : Fin n → MvPolynomial (Fin 6) ℂ) (p : Fin n) :
    redParcelHam nu k n p ⟨pgLp (parcelPoly n f), pgLp_mem_core _⟩
      = pgLp (liftParcel (n := n) p (spHamPoly nu k (f p)) *
          Finset.prod (Finset.univ.erase p) (fun i => liftParcel (n := n) i (f i))) := by
  let rest : MvPolynomial (Fin (n * 6)) ℂ :=
    Finset.prod (Finset.univ.erase p) (fun i => liftParcel (n := n) i (f i))
  let x : polyGaussCore (d := n * 6) :=
    ⟨pgLp (parcelPoly n f), pgLp_mem_core _⟩
  have hpi : ∀ i : Fin 6,
      (((parcelPi n p i (parcelPi n p i x) : polyGaussCore (d := n * 6)) :
          L2d (n * 6)))
        = pgLp (liftParcel (n := n) p (momOp i (momOp i (f p))) * rest) := by
    intro i
    have h1 : parcelPi n p i x =
        ⟨pgLp (momOp (redIdx p i) (parcelPoly n f)), pgLp_mem_core _⟩ :=
      parcelPi_pgLp p i (parcelPoly n f)
    have h2 : parcelPi n p i (parcelPi n p i x) =
        ⟨pgLp (momOp (redIdx p i) (momOp (redIdx p i) (parcelPoly n f))),
          pgLp_mem_core _⟩ := by
      rw [h1]
      exact parcelPi_pgLp p i (momOp (redIdx p i) (parcelPoly n f))
    rw [h2]
    change pgLp (momOp (redIdx p i) (momOp (redIdx p i) (parcelPoly n f)))
      = pgLp (liftParcel (n := n) p (momOp i (momOp i (f p))) * rest)
    rw [momOp_momOp_parcelPoly]
  have hfi : ∀ r : Fin 7,
      (((parcelField nu k n p r (parcelField nu k n p r x) :
          polyGaussCore (d := n * 6)) : L2d (n * 6)))
        = pgLp (liftParcel (n := n) p
            (spFormPoly nu k r * (spFormPoly nu k r * f p)) * rest) := by
    intro r
    have h1 : parcelField nu k n p r x =
        ⟨pgLp (liftParcel (n := n) p (spFormPoly nu k r) * parcelPoly n f),
          pgLp_mem_core _⟩ :=
      parcelField_pgLp nu k n p r (parcelPoly n f)
    have h2 : parcelField nu k n p r (parcelField nu k n p r x) =
        ⟨pgLp (liftParcel (n := n) p (spFormPoly nu k r) *
            (liftParcel (n := n) p (spFormPoly nu k r) * parcelPoly n f)),
          pgLp_mem_core _⟩ := by
      rw [h1]
      exact parcelField_pgLp nu k n p r
        (liftParcel (n := n) p (spFormPoly nu k r) * parcelPoly n f)
    rw [h2]
    change pgLp (liftParcel (n := n) p (spFormPoly nu k r) *
      (liftParcel (n := n) p (spFormPoly nu k r) * parcelPoly n f))
        = pgLp (liftParcel (n := n) p
          (spFormPoly nu k r * (spFormPoly nu k r * f p)) * rest)
    rw [liftParcel_mul_mul_parcelPoly]
  have hpoly : liftParcel (n := n) p (spHamPoly nu k (f p)) * rest
      = (((1 / 2 : ℝ) : ℂ)) •
          ((∑ i : Fin 6,
              liftParcel (n := n) p (momOp i (momOp i (f p))) * rest) +
            ∑ r : Fin 7,
              liftParcel (n := n) p
                (spFormPoly nu k r * (spFormPoly nu k r * f p)) * rest) := by
    have hsp : spHamPoly nu k (f p)
        = (((1 / 2 : ℝ) : ℂ)) •
            ((∑ i : Fin 6, momOp i (momOp i (f p))) +
              ∑ r : Fin 7, spFormPoly nu k r * (spFormPoly nu k r * f p)) := by
      simp [spHamPoly]
    rw [hsp, liftParcel_smul, smul_mul_assoc, map_add, map_sum, map_sum,
      add_mul, Finset.sum_mul, Finset.sum_mul]
  unfold redParcelHam
  rw [weylOp_apply]
  change (((1 / 2 : ℝ) : ℂ)) •
      ((∑ i : Fin 6,
          ((parcelPi n p i (parcelPi n p i x) : polyGaussCore (d := n * 6)) :
            L2d (n * 6))) +
        ∑ r : Fin 7,
          ((parcelField nu k n p r (parcelField nu k n p r x) :
            polyGaussCore (d := n * 6)) : L2d (n * 6)))
      = pgLp (liftParcel (n := n) p (spHamPoly nu k (f p)) * rest)
  rw [Finset.sum_congr rfl fun i _ => hpi i,
    Finset.sum_congr rfl fun r _ => hfi r]
  rw [pgLp_sum, pgLp_sum, ← pgLp_add, ← pgLp_smul, hpoly]

/-- The full reduced `n`-parcel Hamiltonian on a pure product polynomial. -/
theorem redHam_pgLp_parcelPoly (nu : ℝ) (k : Fin 3 → ℝ) (n : ℕ)
    (f : Fin n → MvPolynomial (Fin 6) ℂ) :
    redHam nu k n ⟨pgLp (parcelPoly n f), pgLp_mem_core _⟩
      = pgLp (slotPoly n f (spHamPoly nu k)) := by
  rw [redHam_eq_sum_parcel, LinearMap.sum_apply]
  rw [Finset.sum_congr rfl fun p _ => redParcelHam_pgLp nu k n f p]
  unfold slotPoly
  rw [pgLp_sum]

/-- The Gauss–polynomial core element attached to one polynomial. -/
def pgCore (f : MvPolynomial (Fin 6) ℂ) : polyGaussCore (d := 6) :=
  ⟨pgLp f, pgLp_mem_core f⟩

/-- The algebraic `n`-fold tensor product of one-parcel Gauss–polynomial core elements. -/
def pgCorePow (n : ℕ) (f : Fin n → MvPolynomial (Fin 6) ℂ) :
    ((domSpace (L2dSpace 6) (polyGaussCore (d := 6))).pow n).carrier :=
  purePow (domSpace (L2dSpace 6) (polyGaussCore (d := 6))) n
    (fun i => pgCore (f i))

/-- The one-parcel Hamiltonian acting on the `n`-parcel core via the sector derivation. -/
def pgSectorOp (nu : ℝ) (k : Fin 3 → ℝ) (n : ℕ)
    (f : Fin n → MvPolynomial (Fin 6) ℂ) : ((L2dSpace 6).pow n).carrier :=
  sectorOp (L2dSpace 6) (polyGaussCore (d := 6)) (spHam (coreRepPoly 6) nu k) n
    ⟨inclPow (L2dSpace 6) (polyGaussCore (d := 6)) n (pgCorePow n f),
      ⟨pgCorePow n f, rfl⟩⟩

set_option maxHeartbeats 1000000 in
-- The nested pure-tensor and polynomial-slot rewrite needs extra elaboration budget.
/-- **The parcel-sector unitary carries the Fock sector derivation to `redHam`.**
On a pure product of Gauss–polynomial core vectors, the transported one-particle
derivation `Σ_p 1 ⊗ ⋯ ⊗ H_sp ⊗ ⋯ ⊗ 1` equals the reduced `n`-parcel Hamiltonian
`redHam nu k n` acting on the corresponding `n`-parcel Gauss polynomial. -/
theorem nsParcelSectorUnitary_pgSectorOp (nu : ℝ) (k : Fin 3 → ℝ) (n : ℕ)
    (f : Fin n → MvPolynomial (Fin 6) ℂ) :
    nsParcelSectorUnitary n
        (sectorEmb (L2dSpace 6) n (pgSectorOp nu k n f))
      = pgLp (slotPoly n f (spHamPoly nu k)) := by
  unfold pgSectorOp
  rw [sectorOp_apply (L2dSpace 6) (polyGaussCore (d := 6))
      (spHam (coreRepPoly 6) nu k) n _ (pgCorePow n f) rfl]
  unfold pgCorePow
  rw [derPow_purePow]
  have hstep : ∀ p : Fin n,
      nsParcelSectorUnitary n
        (sectorEmb (L2dSpace 6) n
          (purePow (L2dSpace 6) n (fun i : Fin n =>
            if i = p then spHam (coreRepPoly 6) nu k (pgCore (f i))
            else (pgCore (f i) : L2d 6))))
        = pgLp (liftParcel (n := n) p (spHamPoly nu k (f p)) *
            Finset.prod (Finset.univ.erase p)
              (fun i => liftParcel (n := n) i (f i))) := by
    intro p
    let rest : MvPolynomial (Fin (n * 6)) ℂ :=
      Finset.prod (Finset.univ.erase p) (fun i => liftParcel (n := n) i (f i))
    let gp : Fin n → MvPolynomial (Fin 6) ℂ :=
      fun i => if i = p then spHamPoly nu k (f p) else f i
    have hslot : (fun i : Fin n =>
        if i = p then spHam (coreRepPoly 6) nu k (pgCore (f i))
        else (pgCore (f i) : L2d 6)) = fun i => pgLp (gp i) := by
      funext i
      by_cases hip : i = p
      · subst hip
        simp [gp, pgCore, spHam_pgLp]
      · simp [gp, hip, pgCore]
    rw [hslot, nsParcelSectorUnitary_purePow_pgLp]
    congr 1
    have herase : Finset.prod (Finset.univ.erase p)
        (fun i => liftParcel (n := n) i (gp i)) =
        Finset.prod (Finset.univ.erase p)
          (fun i => liftParcel (n := n) i (f i)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hip : i ≠ p := (Finset.mem_erase.mp hi).1
      simp [gp, hip]
    have hprod : (∏ i : Fin n, liftParcel (n := n) i (gp i))
        = liftParcel (n := n) p (gp p) * rest := by
      change parcelPoly n gp = liftParcel (n := n) p (gp p) * rest
      rw [parcelPoly_eq_mul_erase gp p, herase]
    rw [hprod]
    have hgp : gp p = spHamPoly nu k (f p) := by simp [gp]
    rw [hgp]
  simp only [map_sum]
  trans (∑ p : Fin n,
      pgLp (liftParcel (n := n) p (spHamPoly nu k (f p)) *
        Finset.prod (Finset.univ.erase p)
          (fun i => liftParcel (n := n) i (f i))))
  · exact Finset.sum_congr rfl fun p _ => hstep p
  · rw [pgLp_sum]
    unfold slotPoly
    rfl

/-- The parcel-sector unitary maps the pure-product Fock sector derivation to `redHam`. -/
theorem nsParcelSectorUnitary_pgSectorOp_eq_redHam (nu : ℝ) (k : Fin 3 → ℝ) (n : ℕ)
    (f : Fin n → MvPolynomial (Fin 6) ℂ) :
    nsParcelSectorUnitary n
        (sectorEmb (L2dSpace 6) n (pgSectorOp nu k n f))
      = redHam nu k n ⟨pgLp (parcelPoly n f), pgLp_mem_core _⟩ := by
  rw [nsParcelSectorUnitary_pgSectorOp, redHam_pgLp_parcelPoly]

/-- **Operator-level parcel transport.**  The sector unitary conjugates the Fock
sector derivation generated by `spHam` on a pure product of Gauss polynomials to
the reduced `n`-parcel Hamiltonian `redHam` on the pure product polynomial. -/
theorem nsParcelSectorUnitary_sectorOp_purePow_pgLp (nu : ℝ) (k : Fin 3 → ℝ) (n : ℕ)
    (f : Fin n → MvPolynomial (Fin 6) ℂ) :
    nsParcelSectorUnitary n
        (sectorEmb (L2dSpace 6) n
          (sectorOp (L2dSpace 6) (polyGaussCore (d := 6))
            (spHam (coreRepPoly 6) nu k) n
            ⟨inclPow (L2dSpace 6) (polyGaussCore (d := 6)) n (pgCorePow n f),
              ⟨pgCorePow n f, rfl⟩⟩))
      = redHam nu k n ⟨pgLp (parcelPoly n f), pgLp_mem_core _⟩ := by
  simpa [pgSectorOp] using nsParcelSectorUnitary_pgSectorOp_eq_redHam nu k n f

end

end BookProof.NsParcelTransport

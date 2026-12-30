import BookProof.ChapterL2TensorPowerUnitary
import BookProof.Toolbox.ChapterTensorPermutation
import BookProof.Ns.ChapterNsFourierElimination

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
open BookProof.SecondQuantizationCore BookProof.L2TensorPower
open BookProof.NsFullEuler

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
      simp [liftParcel, liftParcel_X]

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
      · have hne : q.succ ≠ i.succ := by
          intro h
          exact hi (Fin.succ_inj.mp h).symm
        simp [hne, hi]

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
      simp only [map_mul, MvPolynomial.pderiv_mul, hf, zero_mul, add_zero]
      have hne : redIdx p j ≠ redIdx i r := by
        intro h
        have hpair := finProdFinEquiv.injective h
        exact hpi (congrArg Prod.fst hpair).symm
      rw [MvPolynomial.pderiv_X_of_ne hne, mul_zero]

/-- Lifting commutes with partial differentiation in the matching coordinates. -/
theorem pderiv_liftParcel {n : ℕ} (p : Fin n) (j : Fin 6)
    (f : MvPolynomial (Fin 6) ℂ) :
    MvPolynomial.pderiv (redIdx p j) (liftParcel (n := n) p f)
      = liftParcel (n := n) p (MvPolynomial.pderiv j f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [liftParcel]
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f r hf =>
      rw [map_mul, map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, hf]
      have hX : MvPolynomial.pderiv (redIdx p j)
          (MvPolynomial.X (redIdx p r) : MvPolynomial (Fin (n * 6)) ℂ)
          = liftParcel (n := n) p (MvPolynomial.pderiv j (MvPolynomial.X r)) := by
        by_cases hjr : j = r
        · subst hjr
          simp [liftParcel]
        · have hne : redIdx p j ≠ redIdx p r := by
            intro h
            exact hjr (congrArg Prod.snd (finProdFinEquiv.injective h))
          rw [MvPolynomial.pderiv_X_of_ne hne, MvPolynomial.pderiv_X_of_ne hjr]
          simp [liftParcel]
      rw [hX]
      simp only [map_add, map_mul, liftParcel_X]

/-- Momentum `π_k` applied to a product whose second factor is independent of `x_k`. -/
theorem momOp_mul_of_pderiv_zero {d : ℕ} (k : Fin d) {A B : MvPolynomial (Fin d) ℂ}
    (hB : MvPolynomial.pderiv k B = 0) :
    momOp k (A * B) = momOp k A * B := by
  simp only [momOp_apply, MvPolynomial.pderiv_mul, hB, mul_zero, add_zero,
    smul_mul_assoc, smul_sub, mul_sub, sub_mul]

/-- Momentum in a parcel block commutes with the lift. -/
theorem momOp_liftParcel {n : ℕ} (p : Fin n) (j : Fin 6)
    (f : MvPolynomial (Fin 6) ℂ) :
    momOp (redIdx p j) (liftParcel (n := n) p f)
      = liftParcel (n := n) p (momOp j f) := by
  simp only [momOp_apply, map_sub, map_smul, liftParcel_pderiv, liftParcel_X, map_mul]

/-- The product polynomial splits as one lifted factor times the product of the others. -/
theorem parcelPoly_eq_mul_erase {n : ℕ} (f : Fin n → MvPolynomial (Fin 6) ℂ)
    (p : Fin n) :
    parcelPoly n f
      = liftParcel (n := n) p (f p) *
          ∏ i in (Finset.univ.erase p), liftParcel (n := n) i (f i) := by
  classical
  unfold parcelPoly
  exact (Finset.mul_prod_erase Finset.univ
    (fun i => liftParcel (n := n) i (f i)) (Finset.mem_univ p)).symm

/-- The other-parcel product is independent of a coordinate in parcel `p`. -/
theorem pderiv_prod_erase_liftParcel {n : ℕ} (f : Fin n → MvPolynomial (Fin 6) ℂ)
    (p : Fin n) (j : Fin 6) :
    MvPolynomial.pderiv (redIdx p j)
        (∏ i in (Finset.univ.erase p), liftParcel (n := n) i (f i)) = 0 := by
  classical
  refine Finset.induction_on (Finset.univ.erase p) ?_ ?_
  · simp
  · intro a s ha ih
      rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul]
      have hap : a ≠ p := (Finset.mem_erase.mp ha).1
      rw [pderiv_liftParcel_of_ne hap, zero_mul, zero_add, ih]

end

end BookProof.NsParcelTransport

import BookProof.Phi4.ChapterScalarOuter
import BookProof.ChapterDirectSumEdge
import BookProof.Toolbox.ChapterTensorLowerBound

/-!
# Positivity of the scalar Hamiltonian on symmetric outer sectors

The one-particle energy pairing is a sum of inner products. Tensoring each
factor with the other particle slots gives the same identity for entangled
polynomial states. Taking a diagonal yields positivity on every outer sector.
-/
namespace BookProof.Phi4.Model

open TensorCore SecondQuantizationCore FockStatistics ReducedEsa GraphCore
open YangMillsNonAbelianEsa YangMillsHermite YangMillsFriedrichs HermiteProductCore
open FarisLavine FriedrichsExtension EsaClosure
open scoped TensorProduct InnerProductSpace

noncomputable section
variable {d k r : ℕ} (M : Model d k r)

private abbrev fieldDom (d : ℕ) := domSpace (L2dSpace d) polyGaussCore

private def factor : Fin k ⊕ Fin r → polyGaussCore (d := d) →ₗ[ℂ] L2d d :=
  Sum.elim (fun i => polyGaussCore.subtype.comp ((coreRepPoly d).op (momOp (M.momentum i))))
    (fun j => polyGaussCore.subtype.comp ((coreRepPoly d).op (mulOp (M.form j))))

private theorem inner_pair (x y : polyGaussCore (d := d)) :
    inner ℂ (x : L2d d) (M.innerHam y) = (1/2 : ℂ) *
      ∑ i, inner ℂ (factor M i x) (factor M i y) := by
  rw [innerHam, weylPoly, weylOp_apply, inner_smul_right, inner_add_right, inner_sum, inner_sum]
  conv_rhs => arg 2; rw [Fintype.sum_sum_type]
  have hpi (i : Fin k) := (coreRepPoly d).symmetricOn_op
    (momOp_polySym (M.momentum i)) x ((coreRepPoly d).op (momOp (M.momentum i)) y)
  have hf (j : Fin r) := (coreRepPoly d).symmetricOn_op
    (mulOp_polySym (M.real_form j)) x ((coreRepPoly d).op (mulOp (M.form j)) y)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at hpi hf
  simp only [factor, Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply, Submodule.subtype_apply,
    hpi, hf, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]

private def slot : ∀ (n : ℕ), Fin n → (Fin k ⊕ Fin r) →
    ((fieldDom d).pow n).carrier →ₗ[ℂ] ((L2dSpace d).pow n).carrier
  | 0, i => i.elim0
  | n+1, i => Fin.cases
      (fun j => TensorProduct.map (factor M j) (inclPow (L2dSpace d) polyGaussCore n).toLinearMap)
      (fun s j => TensorProduct.map polyGaussCore.subtype (slot n s j)) i

private theorem sector_pair (n : ℕ) (x y : ((fieldDom d).pow n).carrier) :
    inner ℂ (inclPow (L2dSpace d) polyGaussCore n x)
      (derPow (L2dSpace d) polyGaussCore M.innerHam n y) =
    (1/2 : ℂ) * ∑ s, ∑ j, inner ℂ (slot M n s j x) (slot M n s j y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x z hx hz =>
      simp only [map_add, inner_add_left, hx, hz, Finset.sum_add_distrib, mul_add]
    | tmul a b =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz =>
        simp only [map_add, inner_add_right, hy, hz, Finset.sum_add_distrib, mul_add]
      | tmul c e =>
        change polyGaussCore (d := d) at a c
        rw [inclPow_tmul, derPow_tmul, inner_add_right, TensorProduct.inner_tmul,
          TensorProduct.inner_tmul, Fin.sum_univ_succ]
        change _ = (1/2 : ℂ) * ((∑ j, inner ℂ
          ((factor M j a) ⊗ₜ[ℂ] inclPow (L2dSpace d) polyGaussCore n b)
          ((factor M j c) ⊗ₜ[ℂ] inclPow (L2dSpace d) polyGaussCore n e)) +
          ∑ s, ∑ j, inner ℂ ((a : L2d d) ⊗ₜ[ℂ] slot M n s j b)
            ((c : L2d d) ⊗ₜ[ℂ] slot M n s j e))
        simp only [TensorProduct.inner_tmul, LinearIsometry.inner_map_map]
        change inner ℂ (a : L2d d) (M.innerHam c) * inner ℂ b e +
          inner ℂ (a : L2d d) (c : L2d d) * inner ℂ
          (inclPow (L2dSpace d) polyGaussCore n b)
          (derPow (L2dSpace d) polyGaussCore M.innerHam n e) = _
        rw [inner_pair M a c, ih b e]
        rw [← Finset.sum_mul]
        have pull (q : ℂ) (f : Fin n → (Fin k ⊕ Fin r) → ℂ) :
            (∑ i, ∑ j, q * f i j) = q * ∑ i, ∑ j, f i j := by simp only [Finset.mul_sum]
        rw [pull (inner ℂ (a : L2d d) (c : L2d d))
          (fun i j => inner ℂ (slot M n i j b) (slot M n i j e))]
        ring


private theorem sector_nonneg (n : ℕ)
    (x : redDom (cbosonicProj (L2dSpace d) n) (fockSectorDom (L2dSpace d) polyGaussCore n)) :
    0 ≤ quadForm (cbosonicSectorOp (L2dSpace d) polyGaussCore M.innerHam n) x := by
  let Hs := L2dSpace d
  let D := polyGaussCore (d := d)
  let v := redIncl (cbosonicProj Hs n) (fockSectorDom Hs D n) x
  change 0 ≤ (inner ℂ (v : fockSector Hs n) (fockSectorOp Hs D M.innerHam n v)).re
  obtain ⟨z, hz, he⟩ := v.property
  rw [show fockSectorOp Hs D M.innerHam n v = sectorEmb Hs n
      (sectorOp Hs D M.innerHam n ⟨z, hz⟩) from pushOp_apply _ _ _ _ he.symm, ← he]
  change 0 ≤ (inner ℂ (sectorEmb Hs n z) (sectorEmb Hs n _)).re
  rw [LinearIsometry.inner_map_map]
  obtain ⟨s, hs⟩ := hz
  rw [sectorOp_apply Hs D M.innerHam n _ s hs.symm, ← hs]
  change 0 ≤ (inner ℂ (inclPow (L2dSpace d) polyGaussCore n s)
    (derPow (L2dSpace d) polyGaussCore M.innerHam n s)).re
  rw [sector_pair M n s s]
  rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  simp only [Complex.re_sum]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => inner_self_nonneg (𝕜 := ℂ))


/-- **The slotwise edge.**  At every position `s` of the `n`-fold tensor power, the column of
slot operators dominates `2 m` in squared norm.  The induction expands one factor at a time: at
position `0` the slot is `factor ⊗ inclPow` and the family tensor bound applies to the first
factor, while at every later position the slot is `subtype ⊗ slot` and the right-factor form of
the bound applies to the tail slot. -/
private theorem slot_edge {m : ℝ}
    (hone : ∀ u : polyGaussCore (d := d), 2 * m * ‖(u : L2d d)‖ ^ 2 ≤
      ∑ j, ‖(factor M j u : L2d d)‖ ^ 2) :
    ∀ (n : ℕ) (s : Fin n), ∀ z : ((fieldDom d).pow n).carrier,
      2 * m * ‖z‖ ^ 2 ≤ ∑ j, ‖slot M n s j z‖ ^ 2 := by
  intro n
  induction n with
  | zero => intro s; exact s.elim0
  | succ n ih =>
    intro s z
    refine Fin.cases ?_ (fun s' => ?_) s
    · have h := BookProof.TensorBound.sum_tensor_norm_lower_bound
        (E := polyGaussCore (d := d)) (F := ((fieldDom d).pow n).carrier)
        (F' := ((L2dSpace d).pow n).carrier)
        (A := fun j => factor M j) (S := inclPow (L2dSpace d) polyGaussCore n) hone z
      simpa only [slot, Fin.cases_zero] using h
    · have h := BookProof.TensorBound.sum_tensor_norm_lower_bound_right
        (E := polyGaussCore (d := d)) (F := ((fieldDom d).pow n).carrier)
        (E' := L2d d) (G := fun _ : Fin k ⊕ Fin r => ((L2dSpace d).pow n).carrier)
        (S := (polyGaussCore (d := d)).subtypeₗᵢ) (B := fun j => slot M n s' j)
        (fun v => ih s' v) z
      simpa only [slot, Fin.cases_succ, Submodule.subtypeₗᵢ_toLinearMap] using h

/-- Summing the slotwise edge over the `n` positions. -/
private theorem sector_gap_key {m : ℝ}
    (hslot : ∀ (n : ℕ) (s : Fin n), ∀ z : ((fieldDom d).pow n).carrier,
      2 * m * ‖z‖ ^ 2 ≤ ∑ j, ‖slot M n s j z‖ ^ 2) :
    ∀ (n : ℕ) (z : ((fieldDom d).pow n).carrier),
      (n : ℝ) * m * ‖z‖ ^ 2 ≤ (1 / 2) * ∑ s, ∑ j, ‖slot M n s j z‖ ^ 2 := by
  intro n z
  have h : (n : ℝ) * (2 * m * ‖z‖ ^ 2) ≤ ∑ s : Fin n, ∑ j, ‖slot M n s j z‖ ^ 2 := by
    calc (n : ℝ) * (2 * m * ‖z‖ ^ 2) = ∑ _s : Fin n, 2 * m * ‖z‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ s : Fin n, ∑ j, ‖slot M n s j z‖ ^ 2 :=
          Finset.sum_le_sum fun s _ => hslot n s z
  nlinarith [h]

/-- **The sectorwise gap.**  If the one-particle form dominates `2 m ‖u‖²`, then every outer
sector `n` has the edge `n * m`: this is the hypothesis `hsector` of `outer_gap_of_sector_gap`,
proved by expanding the sector derivation into its `n` slots (`sector_pair`) and bounding each
slot by `slot_edge`. -/
theorem sector_gap {m : ℝ}
    (hone : ∀ u : polyGaussCore (d := d), 2 * m * ‖(u : L2d d)‖ ^ 2 ≤
      ∑ j, ‖(factor M j u : L2d d)‖ ^ 2) :
    ∀ (n : ℕ) (x : redDom (cbosonicProj (L2dSpace d) n)
        (fockSectorDom (L2dSpace d) polyGaussCore n)),
      (n : ℝ) * m * ‖(x : fockSector (L2dSpace d) n)‖ ^ 2 ≤
        quadForm (cbosonicSectorOp (L2dSpace d) polyGaussCore M.innerHam n) x := by
  have hkey := sector_gap_key M (slot_edge M hone)
  intro n x
  let Hs := L2dSpace d
  let D := polyGaussCore (d := d)
  let v := redIncl (cbosonicProj Hs n) (fockSectorDom Hs D n) x
  change (n : ℝ) * m * ‖(v : fockSector Hs n)‖ ^ 2 ≤
    (inner ℂ (v : fockSector Hs n) (fockSectorOp Hs D M.innerHam n v)).re
  obtain ⟨z, hz, he⟩ := v.property
  rw [show fockSectorOp Hs D M.innerHam n v = sectorEmb Hs n
      (sectorOp Hs D M.innerHam n ⟨z, hz⟩) from pushOp_apply _ _ _ _ he.symm, ← he]
  change (n : ℝ) * m * ‖sectorEmb Hs n z‖ ^ 2 ≤
    (inner ℂ (sectorEmb Hs n z)
      (sectorEmb Hs n (sectorOp Hs D M.innerHam n ⟨z, hz⟩))).re
  rw [LinearIsometry.norm_map, LinearIsometry.inner_map_map]
  obtain ⟨s, hs⟩ := hz
  rw [sectorOp_apply Hs D M.innerHam n _ s hs.symm, ← hs]
  change (n : ℝ) * m * ‖inclPow (L2dSpace d) polyGaussCore n s‖ ^ 2 ≤
    (inner ℂ (inclPow (L2dSpace d) polyGaussCore n s)
      (derPow (L2dSpace d) polyGaussCore M.innerHam n s)).re
  rw [LinearIsometry.norm_map, sector_pair M n s s,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  have hnorm : ∀ x, (∑ i, (inner ℂ ((slot M n x i) s) ((slot M n x i) s)).re)
      = ∑ i, ‖(slot M n x i) s‖ ^ 2 :=
    fun x => Finset.sum_congr rfl fun i _ => inner_self_eq_norm_sq (𝕜 := ℂ) _
  simp only [Complex.re_sum, hnorm]
  exact hkey n s

/-- **The outer gap from the sectorwise gap.**  If every outer sector `n` has the edge `n * m`,
then the Fock-space operator has the edge `m` on vectors whose vacuum component vanishes.  This is
the gluing half of the plan's `Q2` item 2: the sector edge itself is the only remaining input. -/
theorem outer_gap_of_sector_gap {m : ℝ} (hm : 0 ≤ m)
    (hsector : ∀ n (x : redDom (cbosonicProj (L2dSpace d) n)
        (fockSectorDom (L2dSpace d) polyGaussCore n)),
      (n : ℝ) * m * ‖(x : fockSector (L2dSpace d) n)‖ ^ 2 ≤
        quadForm (cbosonicSectorOp (L2dSpace d) polyGaussCore M.innerHam n) x)
    (x : hbosonicFockDom (L2dSpace d) polyGaussCore)
    (hx0 : (x : hbosonicFock (L2dSpace d)) 0 = 0) :
    m * ‖(x : hbosonicFock (L2dSpace d))‖ ^ 2 ≤ quadForm M.outerHam x := by
  have houter : M.outerHam = DirectSumEsa.dsOp
      (fun n => cbosonicSectorOp (L2dSpace d) polyGaussCore M.innerHam n) := rfl
  rw [houter, BookProof.DirectSumEdge.quadForm_dsOp_eq_sum
      (fun n => cbosonicSectorOp (L2dSpace d) polyGaussCore M.innerHam n) x,
    BookProof.DirectSumEdge.norm_sq_dsCore_eq_sum x, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · have hzero : ((x : hbosonicFock (L2dSpace d)) : ∀ n, _) 0 = 0 := hx0
    simpa [hzero] using hsector 0 (⟨_, x.2.2 0⟩)
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hle : m ≤ (n : ℝ) * m := by
      simpa using mul_le_mul_of_nonneg_right hn1 hm
    exact le_trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (hsector n ⟨_, x.2.2 n⟩)

/-- **The outer gap off the vacuum, without a vanishing hypothesis.**  The same sectorwise
edge bounds the nested Hamiltonian by `m` times the squared norm of the zero-vacuum part
`‖x‖² − ‖x 0‖²`.  The vacuum sector contributes only a nonnegative term, so subtracting the
vacuum component is all that is needed; this is the form bound a gap on the closed
zero-vacuum subspace passes through the graph closure. -/
theorem outer_gap_of_sector_gap_sub {m : ℝ} (hm : 0 ≤ m)
    (hsector : ∀ n (x : redDom (cbosonicProj (L2dSpace d) n)
        (fockSectorDom (L2dSpace d) polyGaussCore n)),
      (n : ℝ) * m * ‖(x : fockSector (L2dSpace d) n)‖ ^ 2 ≤
        quadForm (cbosonicSectorOp (L2dSpace d) polyGaussCore M.innerHam n) x)
    (x : hbosonicFockDom (L2dSpace d) polyGaussCore) :
    m * (‖(x : hbosonicFock (L2dSpace d))‖ ^ 2 -
      ‖(x : hbosonicFock (L2dSpace d)) 0‖ ^ 2) ≤ quadForm M.outerHam x := by
  have houter : M.outerHam = DirectSumEsa.dsOp
      (fun n => cbosonicSectorOp (L2dSpace d) polyGaussCore M.innerHam n) := rfl
  rw [houter, BookProof.DirectSumEdge.quadForm_dsOp_eq_sum
      (fun n => cbosonicSectorOp (L2dSpace d) polyGaussCore M.innerHam n) x,
    BookProof.DirectSumEdge.norm_sq_dsCore_eq_sum x]
  set s := BookProof.DirectSumEdge.supportFinset x with hs
  set w : ℕ → ℝ := fun i => ‖((x : hbosonicFock (L2dSpace d)) : ∀ n, _) i‖ ^ 2 with hw
  set g : ℕ → ℝ := fun i =>
    quadForm (cbosonicSectorOp (L2dSpace d) polyGaussCore M.innerHam i)
      ⟨((x : hbosonicFock (L2dSpace d)) : ∀ n, _) i, x.2.2 i⟩ with hg
  have hsplit : ∑ i ∈ s, w i - w 0 = ∑ i ∈ s.erase 0, w i := by
    by_cases h0 : (0 : ℕ) ∈ s
    · rw [← Finset.sum_erase_add _ _ h0, add_sub_cancel_right]
    · have hzero : ((x : hbosonicFock (L2dSpace d)) : ∀ n, _) 0 = 0 :=
        BookProof.DirectSumEdge.coe_eq_zero_of_notMem_supportFinset h0
      have hw0 : w 0 = 0 := by rw [hw]; simp [hzero]
      rw [Finset.erase_eq_of_notMem h0, hw0, sub_zero]
  have hqf : ∑ i ∈ s, g i = ∑ i ∈ s.erase 0, g i + g 0 := by
    by_cases h0 : (0 : ℕ) ∈ s
    · rw [← Finset.sum_erase_add _ _ h0]
    · have hzero : ((x : hbosonicFock (L2dSpace d)) : ∀ n, _) 0 = 0 :=
        BookProof.DirectSumEdge.coe_eq_zero_of_notMem_supportFinset h0
      have hg0 : g 0 = 0 := by rw [hg]; simp [hzero, quadForm]
      rw [Finset.erase_eq_of_notMem h0, hg0, add_zero]
  rw [hsplit, hqf, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) (le_add_of_nonneg_right ?_)
  · have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi0
    have hle : m ≤ (i : ℝ) * m := by
      simpa using mul_le_mul_of_nonneg_right hi1 hm
    have hstep : m * w i ≤ (i : ℝ) * m * w i := by
      rw [hw]; simpa [pow_two] using mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    exact le_trans hstep (hsector i ⟨_, x.2.2 i⟩)
  · rw [hg]
    exact sector_nonneg M 0 ⟨_, x.2.2 0⟩

theorem outer_nonneg (x : hbosonicFockDom (L2dSpace d) polyGaussCore) :
    0 ≤ quadForm M.outerHam x :=
  QgOuterFock.dsOp_quadForm_nonneg _ (sector_nonneg M) x

theorem outer_positive_extension :
    ∃ (D : Submodule ℂ (hbosonicFock (L2dSpace d))) (A : D →ₗ[ℂ] hbosonicFock (L2dSpace d)),
      IsPositiveSelfAdjointExtension M.outerHam A :=
  friedrichs_extension_exists_of_complete_explicit
    ⟨_, M.outerHam, M.outer_symmetric, M.outer_nonneg⟩ (outerCore_dense d)

theorem outer_closure_nonneg (x : clDom M.outerHam) :
    0 ≤ quadForm (clExt M.outerHam (outerCore_dense d) M.outer_symmetric) x := by
  obtain ⟨D, A, hA⟩ := M.outer_positive_extension
  obtain ⟨hD, hval⟩ := positiveExtension_eq_closure_of_esa (outerCore_dense d) M.outer_symmetric
    M.outer_esa hA
  have hx : (x : hbosonicFock (L2dSpace d)) ∈ D := hD.symm ▸ x.property
  simpa only [quadForm, hval x hx x.property] using hA.2.2.1 ⟨x, hx⟩

/-- The closed nested Hamiltonian attains its lower bound zero in the unit outer vacuum. -/
theorem vacuum_ground :
    ∃ Ω : clDom M.outerHam, ‖(Ω : hbosonicFock (L2dSpace d))‖ = 1 ∧
      clExt M.outerHam (outerCore_dense d) M.outer_symmetric Ω = 0 ∧
      ∀ x, 0 ≤ quadForm (clExt M.outerHam (outerCore_dense d) M.outer_symmetric) x :=
  ⟨⟨vacuum d, coe_mem_clDom M.outerHam (vacuum d)⟩, vacuum_norm d,
    (clExt_extends M.outerHam (outerCore_dense d) M.outer_symmetric _).trans M.vacuum_energy_zero,
    M.outer_closure_nonneg⟩

end
end BookProof.Phi4.Model

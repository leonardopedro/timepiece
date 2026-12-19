import BookProof.Qym.ChapterYangMillsFriedrichsFlow
import BookProof.Qym.ChapterYangMillsGaussHamiltonianClosure
import BookProof.Phi4.ChapterScalarSectorOps
import BookProof.ChapterBrstYmCommute
import BookProof.Qym.ChapterYangMillsAbelianFockEsa
import BookProof.Qym.ChapterYangMillsSecondQuantizationSum
import BookProof.Toolbox.ChapterStoneUnitary

/-!
# Yang–Mills Fock-space algebra (`Y9`)

This module transfers the scalar `W4` Lie-homomorphism theorem
(`coreDer_comm` / `hbosonicFockOp_comm`) to the gauge-fixed `99`-coordinate
Yang–Mills one-particle space.  It proves:

* the shared core identity `dGamma_comm_eq_comm_dGamma`;
* linearity of the completed symmetric Fock derivation `hbosonicFockOp`;
* the lifted Gauss-constraint algebra on `hbosonicFock (L²(ℝ⁹⁹))`,
  `[dΓ(𝒢_c), dΓ(𝒢_e)] = Σ_h f_{ceh} dΓ(𝒢_h)`;
* the lifted Hamiltonian commutation `[dΓ(H), dΓ(𝒢_d)] = 0`.

The statements hold on the completed bosonic Fock domain
`hbosonicFockDom (L²(ℝ⁹⁹)) (polyGaussCore (d := 99))`, hence on every
`s`-particle sector.  No mass gap, continuum limit, or unbounded global-domain
commutation is claimed.
-/

namespace BookProof.YangMillsFockAlgebra

open scoped TensorProduct InnerProductSpace Complex
open BookProof.YangMillsHermite
open BookProof.HermiteProductCore
open BookProof.YangMillsNonAbelianEsa
open BookProof.FriedrichsExtension
open BookProof.SecondQuantizationFriedrichs
open BookProof.SecondQuantizationCore
open BookProof.FockStatistics
open BookProof.TensorCore
open BookProof.TensorPerm
open BookProof.ReducedEsa
open BookProof.Phi4.Model
open BookProof.BrstYmCommute
open BookProof.BookBrstYangMills
open BookProof.Qym.GaussCasimir
open BookProof.Qym.GaussSkew
open BookProof.Qym.GaussClosure
open BookProof.Qym.GaussHamiltonianClosure
open BookProof.YmAbelianFock
open BookProof.SecondQuantSum
open BookProof.ChapterStoneResolvent

noncomputable section

abbrev Hs99 : IPSpace := L2dSpace 99
abbrev D99 : Submodule ℂ (L2d 99) := polyGaussCore (d := 99)

/-- Shared scalar-core `W4` theorem, named in the Yang–Mills vocabulary:
`[dΓ(A), dΓ(B)] = dΓ([A, B])` on the `n`-th tensor-power core. -/
theorem dGamma_comm_eq_comm_dGamma {Hs : IPSpace} {D : Submodule ℂ Hs.carrier}
    (A B : D →ₗ[ℂ] D) (n : ℕ) :
    (coreDer Hs D A n).comp (coreDer Hs D B n) -
        (coreDer Hs D B n).comp (coreDer Hs D A n) =
      coreDer Hs D (A.comp B - B.comp A) n :=
  coreDer_comm (Hs := Hs) (D := D) A B n

/-! ## Linearity of the completed bosonic Fock derivation -/

section FockLinearity

variable {Hs : IPSpace} {D : Submodule ℂ Hs.carrier}

theorem cbosonicSectorOp_zero (n : ℕ)
    (x : redDom (cbosonicProj Hs n) (fockSectorDom Hs D n)) :
    cbosonicSectorOp Hs D 0 n x = 0 := by
  have h := congrArg (fun f :
      redDom (cbosonicProj Hs n) (fockSectorDom Hs D n) →ₗ[ℂ]
        sector (cbosonicProj Hs n) => f x)
    (cbosonicSectorOp_smul (Hs := Hs) (D := D)
      (A := (0 : D →ₗ[ℂ] Hs.carrier)) (0 : ℂ) n)
  simpa using h

theorem cbosonicSectorOp_add' (A B : D →ₗ[ℂ] Hs.carrier) (n : ℕ)
    (x : redDom (cbosonicProj Hs n) (fockSectorDom Hs D n)) :
    cbosonicSectorOp Hs D (A + B) n x =
      cbosonicSectorOp Hs D A n x + cbosonicSectorOp Hs D B n x := by
  have h := congrArg (fun f :
      redDom (cbosonicProj Hs n) (fockSectorDom Hs D n) →ₗ[ℂ]
        sector (cbosonicProj Hs n) => f x)
    (cbosonicSectorOp_add (Hs := Hs) (D := D) A B n)
  simpa only [LinearMap.add_apply] using h

theorem cbosonicSectorOp_smul' (A : D →ₗ[ℂ] Hs.carrier) (c : ℂ) (n : ℕ)
    (x : redDom (cbosonicProj Hs n) (fockSectorDom Hs D n)) :
    cbosonicSectorOp Hs D (c • A) n x =
      c • cbosonicSectorOp Hs D A n x := by
  have h := congrArg (fun f :
      redDom (cbosonicProj Hs n) (fockSectorDom Hs D n) →ₗ[ℂ]
        sector (cbosonicProj Hs n) => f x)
    (cbosonicSectorOp_smul (Hs := Hs) (D := D) A c n)
  simpa only [LinearMap.smul_apply] using h

theorem hbosonicFockOp_zero (Φ : hbosonicFockDom Hs D) :
    hbosonicFockOp Hs D 0 Φ = 0 := by
  apply lp.ext
  funext n
  simpa only [hbosonicFockOp_apply, lp.coeFn_zero, Pi.zero_apply] using
    cbosonicSectorOp_zero (Hs := Hs) (D := D) n
      ⟨((Φ : hbosonicFock Hs) : ∀ n, _) n, Φ.2.2 n⟩

theorem hbosonicFockOp_add (A B : D →ₗ[ℂ] Hs.carrier) (Φ : hbosonicFockDom Hs D) :
    hbosonicFockOp Hs D (A + B) Φ =
      hbosonicFockOp Hs D A Φ + hbosonicFockOp Hs D B Φ := by
  apply lp.ext
  funext n
  simpa only [hbosonicFockOp_apply, lp.coeFn_add, Pi.add_apply] using
    cbosonicSectorOp_add' (Hs := Hs) (D := D) A B n
      ⟨((Φ : hbosonicFock Hs) : ∀ n, _) n, Φ.2.2 n⟩

theorem hbosonicFockOp_smul (c : ℂ) (A : D →ₗ[ℂ] Hs.carrier)
    (Φ : hbosonicFockDom Hs D) :
    hbosonicFockOp Hs D (c • A) Φ = c • hbosonicFockOp Hs D A Φ := by
  apply lp.ext
  funext n
  simpa only [hbosonicFockOp_apply, lp.coeFn_smul, Pi.smul_apply] using
    cbosonicSectorOp_smul' (Hs := Hs) (D := D) A c n
      ⟨((Φ : hbosonicFock Hs) : ∀ n, _) n, Φ.2.2 n⟩

theorem hbosonicFockOp_sum {ι : Type*} (s : Finset ι)
    (A : ι → D →ₗ[ℂ] Hs.carrier) (Φ : hbosonicFockDom Hs D) :
    hbosonicFockOp Hs D (∑ i ∈ s, A i) Φ =
      ∑ i ∈ s, hbosonicFockOp Hs D (A i) Φ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using hbosonicFockOp_zero (Hs := Hs) (D := D) Φ
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, hbosonicFockOp_add, ih, Finset.sum_insert ha]

end FockLinearity


/-! ## Interaction-picture conjugation on finite tensor powers -/

section InteractionPicture

variable {Hs : IPSpace}

/-- Product map `Γ(U)⁽ⁿ⁾` on a pure product vector. -/
theorem gammaPowIsometry_purePow' (U : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖) :
    ∀ (n : ℕ) (f : Fin n → Hs.carrier),
      gammaPowIsometry Hs U hU n (purePow Hs n f) =
        purePow Hs n (fun i => U (f i))
  | 0, _ => rfl
  | n + 1, f => by
      rw [purePow_succ, gammaPowIsometry_tmul,
        gammaPowIsometry_purePow' U hU n (Fin.tail f), purePow_succ]
      rfl

/-- **Interaction-picture conjugation** for the algebraic sum-form second
quantization: for bounded one-particle maps `U`, `Uinv` with `U ∘ Uinv = id`
on the carrier and
`V`, `Γ(U) dΓ(V) Γ(Uinv) = dΓ(U V Uinv)` on every tensor power `H^{⊗n}`.
Applying `Γ(U)` is the `n`-particle ladder of the product flow; the identity
is the formal content of `e^{is dΓ(h₀)} dΓ(V) e^{-is dΓ(h₀)} =
dΓ(e^{is h₀} V e^{-is h₀})` for bounded `V`. -/
theorem gammaPow_dGammaSum_conj (U Uinv V : Hs.carrier →L[ℂ] Hs.carrier)
    (hU : ∀ x : Hs.carrier, ‖U x‖ = ‖x‖)
    (hUinv : ∀ x : Hs.carrier, ‖Uinv x‖ = ‖x‖)
    (hinv : ∀ x : Hs.carrier, U (Uinv x) = x) (n : ℕ)
    (x : (Hs.pow n).carrier) :
    gammaPowIsometry Hs U hU n
        (dGammaSum Hs (V : Hs.carrier →ₗ[ℂ] Hs.carrier) n
          (gammaPowIsometry Hs Uinv hUinv n x))
      = dGammaSum Hs
          (((U.comp V).comp Uinv : Hs.carrier →L[ℂ] Hs.carrier) :
            Hs.carrier →ₗ[ℂ] Hs.carrier) n x := by
  let lhs : (Hs.pow n).carrier →ₗ[ℂ] (Hs.pow n).carrier :=
    (gammaPowIsometry Hs U hU n).toLinearMap.comp
      ((dGammaSum Hs (V : Hs.carrier →ₗ[ℂ] Hs.carrier) n).comp
        (gammaPowIsometry Hs Uinv hUinv n).toLinearMap)
  have hlin : lhs = dGammaSum Hs
      (((U.comp V).comp Uinv : Hs.carrier →L[ℂ] Hs.carrier) :
        Hs.carrier →ₗ[ℂ] Hs.carrier) n := by
    refine linearMap_ext_purePow Hs fun f => ?_
    have hmap : (fun i : Fin n => U (Uinv (f i))) = f := funext fun i => hinv (f i)
    change gammaPowIsometry Hs U hU n
        (dGammaSum Hs (V : Hs.carrier →ₗ[ℂ] Hs.carrier) n
          (gammaPowIsometry Hs Uinv hUinv n (purePow Hs n f)))
      = dGammaSum Hs
          (((U.comp V).comp Uinv : Hs.carrier →L[ℂ] Hs.carrier) :
            Hs.carrier →ₗ[ℂ] Hs.carrier) n (purePow Hs n f)
    rw [gammaPowIsometry_purePow' Uinv hUinv n f, dGammaSum_purePow,
      dGammaSum_purePow, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [gammaPowIsometry_purePow' U hU n]
    congr 1
    funext i
    by_cases hij : i = j
    · subst hij
      simp [Function.update]
    · simp [Function.update, hij]
      exact hinv (f i)
  exact congrArg (fun T : (Hs.pow n).carrier →ₗ[ℂ] (Hs.pow n).carrier => T x) hlin


/-- The **`s`-dependent Stone-flow conjugation** on every finite tensor power:
for any self-adjoint one-particle generator `T` and bounded interaction `V`,
`Γ(e^{-isT}) dΓ(V) Γ(e^{isT}) = dΓ(e^{-isT} V e^{isT})`.
This is the finite-particle, algebraic form of
`e^{is dΓ(h₀)} dΓ(V) e^{-is dΓ(h₀)} = dΓ(e^{is h₀} V e^{-is h₀})`. -/
theorem gammaPow_dGammaSum_conj_stoneU [CompleteSpace Hs.carrier]
    (T : UnboundedSelfAdjoint Hs.carrier)
    (V : Hs.carrier →L[ℂ] Hs.carrier) (s : ℝ) (n : ℕ)
    (x : (Hs.pow n).carrier) :
    gammaPowIsometry Hs (T.stoneU s) (T.norm_stoneU_apply s) n
        (dGammaSum Hs (V : Hs.carrier →ₗ[ℂ] Hs.carrier) n
          (gammaPowIsometry Hs (T.stoneU (-s)) (T.norm_stoneU_apply (-s)) n x))
      = dGammaSum Hs
          ((((T.stoneU s).comp V).comp (T.stoneU (-s)) : Hs.carrier →L[ℂ] Hs.carrier) :
            Hs.carrier →ₗ[ℂ] Hs.carrier) n x := by
  refine gammaPow_dGammaSum_conj (T.stoneU s) (T.stoneU (-s)) V
    (T.norm_stoneU_apply s) (T.norm_stoneU_apply (-s)) (fun y => ?_) n x
  change (T.stoneU s * T.stoneU (-s)) y = y
  rw [← T.stoneU_add s (-s), add_neg_cancel, T.stoneU_zero]
  simp

end InteractionPicture

/-- The Gauss constraint `𝒢_a` as a core-preserving endomorphism of
`polyGaussCore (d := 99)`. -/
def ymGaussCore (G : GaugeAlgebra 8) (a : Fin 8) : D99 →ₗ[ℂ] D99 :=
  gaussEndo G a

/-- The polynomial Hamiltonian `H` as a core-preserving endomorphism of
`polyGaussCore (d := 99)`. -/
def ymHamCore (G : GaugeAlgebra 8) : D99 →ₗ[ℂ] D99 :=
  hamEndo G

private theorem coreRep_op_sub {d : ℕ} {D : Submodule ℂ (L2d d)}
    (Φ : CoreRep d D) (S T : Module.End ℂ (MvPolynomial (Fin d) ℂ)) :
    Φ.op (S - T) = Φ.op S - Φ.op T := by
  refine LinearMap.ext fun x => ?_
  simp [CoreRep.op_apply]

set_option maxHeartbeats 2000000 in
-- core transport through `CoreRep.op` needs extra elaboration beats
theorem ymGaussCore_bracket (G : GaugeAlgebra 8) (c e : Fin 8) :
    (ymGaussCore G c).comp (ymGaussCore G e) -
        (ymGaussCore G e).comp (ymGaussCore G c) =
      ∑ h : Fin 8, ((G.f c e h : ℝ) : ℂ) • ymGaussCore G h := by
  unfold ymGaussCore gaussEndo
  rw [← coreRep_op_comp, ← coreRep_op_comp, ← coreRep_op_sub]
  have h : (coreRepPoly 99).op (ymGaussPoly G c * ymGaussPoly G e -
      ymGaussPoly G e * ymGaussPoly G c) =
      (coreRepPoly 99).op (∑ h : Fin 8,
        ((G.f c e h : ℝ) : ℂ) • ymGaussPoly G h) := by
    rw [ymGaussPoly_bracket]
  rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
  rw [h]
  rw [BookProof.Qym.GaussSkew.coreRep_op_sum]
  exact Finset.sum_congr rfl fun h _ => BookProof.Qym.GaussSkew.coreRep_op_smul _ _ _

set_option maxHeartbeats 2000000 in
-- core transport through `CoreRep.op` needs extra elaboration beats
theorem ymHamCore_comm_gaussCore (G : GaugeAlgebra 8) (d : Fin 8) :
    (ymHamCore G).comp (ymGaussCore G d) =
      (ymGaussCore G d).comp (ymHamCore G) := by
  unfold ymHamCore ymGaussCore hamEndo gaussEndo
  rw [← coreRep_op_comp, ← coreRep_op_comp]
  congr 1
  have h := ymHamPoly_comm G d
  simpa only [ymGaussPoly, Module.End.mul_eq_comp] using h

-- `ymHamCore_comm_gaussCore` states `[H, 𝒢_d] = 0` on the one-particle polynomial core.

/-! ## Fock lifts -/

/-- The second-quantized Gauss constraint `dΓ(𝒢_a)` on the completed bosonic
Fock domain. -/
def ymFockGauss (G : GaugeAlgebra 8) (a : Fin 8) :
    hbosonicFockDom Hs99 D99 →ₗ[ℂ] hbosonicFock Hs99 :=
  hbosonicFockOp Hs99 D99 (D99.subtype.comp (ymGaussCore G a))

/-- The second-quantized Hamiltonian `dΓ(H)` on the completed bosonic Fock
domain. -/
def ymFockHam (G : GaugeAlgebra 8) :
    hbosonicFockDom Hs99 D99 →ₗ[ℂ] hbosonicFock Hs99 :=
  hbosonicFockOp Hs99 D99 (D99.subtype.comp (ymHamCore G))

set_option maxHeartbeats 1000000 in
-- unfolding the `D99` abbreviation in the domain type needs extra beats
theorem ymFockGauss_mem_dom (G : GaugeAlgebra 8) (a : Fin 8)
    (Φ : hbosonicFockDom Hs99 D99) :
    ymFockGauss G a Φ ∈ hbosonicFockDom Hs99 D99 :=
  hbosonicFockOp_mem_dom (Hs := L2dSpace 99) (D := polyGaussCore (d := 99))
    (ymGaussCore G a) Φ

set_option maxHeartbeats 1000000 in
-- unfolding the `D99` abbreviation in the domain type needs extra beats
theorem ymFockHam_mem_dom (G : GaugeAlgebra 8) (Φ : hbosonicFockDom Hs99 D99) :
    ymFockHam G Φ ∈ hbosonicFockDom Hs99 D99 :=
  hbosonicFockOp_mem_dom (Hs := L2dSpace 99) (D := polyGaussCore (d := 99))
    (ymHamCore G) Φ

/-- **Lifted Gauss-constraint algebra** on the completed bosonic Fock space:
`[dΓ(𝒢_c), dΓ(𝒢_e)] = Σ_h f_{ceh} dΓ(𝒢_h)`. -/
theorem ymFockGauss_bracket (G : GaugeAlgebra 8) (c e : Fin 8)
    (Φ : hbosonicFockDom Hs99 D99) :
    ymFockGauss G c ⟨ymFockGauss G e Φ, ymFockGauss_mem_dom G e Φ⟩ -
        ymFockGauss G e ⟨ymFockGauss G c Φ, ymFockGauss_mem_dom G c Φ⟩ =
      ∑ h : Fin 8, ((G.f c e h : ℝ) : ℂ) • ymFockGauss G h Φ := by
  have hcomm := hbosonicFockOp_comm (ymGaussCore G c) (ymGaussCore G e) Φ
  have hcore : D99.subtype.comp
      ((ymGaussCore G c).comp (ymGaussCore G e) -
        (ymGaussCore G e).comp (ymGaussCore G c)) =
      ∑ h : Fin 8, ((G.f c e h : ℝ) : ℂ) •
        (D99.subtype.comp (ymGaussCore G h)) := by
    ext x
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sub_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, ymGaussCore_bracket G c e]
    rfl
  rw [hcore] at hcomm
  have hsum := hbosonicFockOp_sum (Finset.univ : Finset (Fin 8))
    (fun h => ((G.f c e h : ℝ) : ℂ) • (D99.subtype.comp (ymGaussCore G h))) Φ
  rw [hsum] at hcomm
  have hsmul : ∀ h : Fin 8,
      hbosonicFockOp Hs99 D99 (((G.f c e h : ℝ) : ℂ) •
          (D99.subtype.comp (ymGaussCore G h))) Φ =
        ((G.f c e h : ℝ) : ℂ) •
          hbosonicFockOp Hs99 D99 (D99.subtype.comp (ymGaussCore G h)) Φ :=
    fun h => hbosonicFockOp_smul _ _ Φ
  simpa only [ymFockGauss, hsmul] using hcomm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
-- unfolding the Fock-lift definitions in the final commutator needs extra elaboration budget
/-- **Lifted Hamiltonian commutation**: `[dΓ(H), dΓ(𝒢_d)] = 0` on the
completed bosonic Fock domain. -/
theorem ymFockHam_comm_gauss (G : GaugeAlgebra 8) (d : Fin 8)
    (Φ : hbosonicFockDom Hs99 D99) :
    ymFockHam G ⟨ymFockGauss G d Φ, ymFockGauss_mem_dom G d Φ⟩ -
        ymFockGauss G d ⟨ymFockHam G Φ, ymFockHam_mem_dom G Φ⟩ = 0 := by
  have hcomm := hbosonicFockOp_comm (ymHamCore G) (ymGaussCore G d) Φ
  have hzero : D99.subtype.comp
      ((ymHamCore G).comp (ymGaussCore G d) -
        (ymGaussCore G d).comp (ymHamCore G)) = 0 := by
    rw [ymHamCore_comm_gaussCore G d, sub_self]
    simp
  have hz : hbosonicFockOp Hs99 D99 0 Φ = 0 := hbosonicFockOp_zero Φ
  have hcomm0 : hbosonicFockOp Hs99 D99
      (D99.subtype.comp
        ((ymHamCore G).comp (ymGaussCore G d) -
          (ymGaussCore G d).comp (ymHamCore G))) Φ = 0 := by
    rw [hzero]
    exact hz
  simpa only [ymFockHam, ymFockGauss] using hcomm.trans hcomm0

end

end BookProof.YangMillsFockAlgebra

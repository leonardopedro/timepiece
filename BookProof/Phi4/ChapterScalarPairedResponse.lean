import BookProof.Phi4.ChapterScalarLiveMatrixPrelude

/-!
# Matrix-layer paired-response cells (`X3c`)

The Rust exporter `export_paired_response_cells` in
`../unfer/fock_sirk/tests/phi4_momentum_sirk.rs` writes the `C = 12, m = 6`
paired-response cell data to `../unfer/target/phi4_paired_response_cells.json`:
the `5 × 5` generator `G` and seed coefficients `c` for the three cells
`base` (`λ = 1, width_k = 1`), `coupled` (`λ = 1.1, width_k = 1`), and
`spread` (`λ = 1, width_k = 1.5`), together with the exported dyadic amplitude
and return-probability interval.

The matrices below transcribe `G` and `c` exactly.  The finite-window amplitude
`c^* exp(t G) c` is approximated in exact rational arithmetic by the scaled
Taylor matrix `(∑_{k≤8} (t G / 8)^k / k!)^8` at `t = 1/20`.  The kernel checks
that this rational approximation matches the exported dyadic amplitude to
`10⁻⁶`, lies inside the exported return-probability interval, and separates
the coupling and momentum-spread responses.  The degree-20 scaled Taylor
bridge (`paired_*_exp_amp_close`) also compares the exact finite-matrix
exponential `matrixExpAmp` to the degree-8 rational amplitude within
`1 / 40000`.  The zero-hypothesis response wrapper
(`paired_*_exact_response_interval`, `paired_exact_response_separated`)
places the exact matrix-exponential return probabilities inside the exported
intervals and proves their separation.  The continuous-space embedding is
separate.
-/

namespace BookProof.Phi4.PairedResponse

open BookProof.Phi4.LiveMatrix
open scoped Matrix.Norms.Operator

def pairedScaledExpAmp {m : ℕ} (G : Mat m m) (c : Fin m → QI) (s d : ℕ) : QI :=
  let step : Mat m m := (q ((1 / 20 : ℚ) / (2 : ℚ) ^ s)) • G
  qdot c (Matrix.mulVec ((taylorPoly step 1 d) ^ (2 ^ s)) c)

/-- Exported `base` generator matrix `G` (`C = 12, m = 6`, `t = 1/20`). -/
def pairedBaseG : Mat 5 5 :=
  !![     qi (qq (-8423) 43) (qq (-4753684364845673) 51),
    qi (qq (-4574302103453001) 50) (qq (1587476184059623) 58),
    qi (qq (1560056891516419) 53) (qq (-5509977001481915) 57),
    qi (qq (-7669264170078857) 58) (qq (4783991634821821) 60),
    qi (qq (3235461899481551) 60) (qq (-8954822262804095) 63);
         qi (qq (2287151143955525) 49) (qq (6349904070263207) 60),
    qi (qq (-61687001) 43) (qq (-550164453728211) 44),
    qi (qq (-3712276156116123) 47) (qq (1435481765619053) 50),
    qi (qq (8492250832445179) 52) (qq (-1215132636000047) 51),
    qi (qq (-4470420150820995) 54) (qq (1367984416071803) 54);
         qi (qq (-6240350123662205) 55) (qq (-2754989196456835) 56),
    qi (qq (7424634282364001) 48) (qq (2870967705214269) 51),
    qi (qq (-13296745647) 42) (qq (-6016875785638211) 46),
    qi (qq (-7957271724591357) 47) (qq (4632392501518777) 49),
    qi (qq (5360561922446035) 50) (qq (-7979917665601109) 52);
         qi (qq (3840602953146545) 57) (qq (1195874815734517) 58),
    qi (qq (-8508225545638865) 52) (qq (-4860313892857713) 53),
    qi (qq (3983818087176169) 46) (qq (4631847475297963) 49),
    qi (qq (-7890832570339) 44) (qq (-2544574723155777) 44),
    qi (qq (-5151513230129623) 46) (qq (5864893447917867) 48);
         qi (qq (-7559791598124519) 61) (qq (-1124864812862763) 60),
    qi (qq (5198668083640771) 54) (qq (344481655550463) 52),
    qi (qq (-394104101964383) 46) (qq (-8007458292065737) 52),
    qi (qq (2935429153727627) 45) (qq (1480924141687485) 46),
    qi (qq (-1025092269400437) 44) (qq (-7388521809058067) 45) ]

/-- Exported `base` seed coefficients `c`. -/
def pairedBasec : Fin 5 → QI :=
  ![ qi (qq (4502555494251879) 52) (qq (-2533274790395901) 111),
     qi (qq (-6199816957407033) 58) (qq (-1026887205384925) 100),
     qi (qq (4506700687579109) 62) (qq (-5660052016969985) 97),
     qi (qq (-3429916425591797) 66) (qq (-3949059068020475) 93),
     qi (qq (3623227693040131) 71) (qq (5021388833122631) 89) ]

def pairedBaseAmpRe : ℚ := qq (8812885419697621) 53

def pairedBaseAmpIm : ℚ := qq (-6981440757530961) 56

def pairedBaseProbLo : ℚ := qq (8704900330548657) 53

def pairedBaseProbHi : ℚ := qq (2177432433877139) 51

def pairedBaseApproxAmp : QI := pairedScaledExpAmp pairedBaseG pairedBasec 3 8

def pairedBaseApproxProb : ℚ := normSqQI pairedBaseApproxAmp

/-- Exported `coupled` generator matrix `G` (`C = 12, m = 6`, `t = 1/20`). -/
def pairedCoupledG : Mat 5 5 :=
  !![     qi (qq (-24335) 44) (qq (-37986697105325) 44),
    qi (qq (-2364708935061237) 49) (qq (6515281441539113) 60),
    qi (qq (6795188635496205) 55) (qq (-3143059017890469) 56),
    qi (qq (-8731936102846561) 58) (qq (5746843671897967) 60),
    qi (qq (7500568255240983) 61) (qq (-5082462183062393) 62);
         qi (qq (4729418128268725) 50) (qq (3257640256908845) 59),
    qi (qq (-83492333) 43) (qq (-1155667210491373) 45),
    qi (qq (-7802432361018347) 48) (qq (6364458214985295) 52),
    qi (qq (4683991667605721) 51) (qq (-5624395633506455) 53),
    qi (qq (-5007853197449575) 54) (qq (2984487059779399) 55);
         qi (qq (-106177371748105) 49) (qq (-3143059952330707) 56),
    qi (qq (243829309307059) 43) (qq (6364468977578927) 52),
    qi (qq (-16285050957) 42) (qq (-6304927525976339) 46),
    qi (qq (-8334780353993715) 47) (qq (5116801125068603) 49),
    qi (qq (5715249704777269) 50) (qq (-8348576458783191) 52);
         qi (qq (8747125640671625) 58) (qq (2873109073079727) 59),
    qi (qq (-4693817392731927) 51) (qq (-5624128952319293) 53),
    qi (qq (2086727185557143) 45) (qq (5116162719690919) 49),
    qi (qq (-8822527955711) 44) (qq (-5352413333928569) 45),
    qi (qq (-2622590832416981) 45) (qq (5852885495822971) 48);
         qi (qq (-8851134598357931) 61) (qq (-5113218974041677) 62),
    qi (qq (2940716623928901) 53) (qq (376314595245867) 52),
    qi (qq (-849213043705163) 47) (qq (-2096334631886969) 50),
    qi (qq (6029451055962729) 46) (qq (5920919885443869) 48),
    qi (qq (-272467192919721) 42) (qq (-7055936473302613) 45) ]

/-- Exported `coupled` seed coefficients `c`. -/
def pairedCoupledc : Fin 5 → QI :=
  ![ qi (qq (9004964158446843) 53) (qq (2814749767106565) 111),
     qi (qq (-3206671902791125) 57) (qq (-1167244854096411) 103),
     qi (qq (1225868710023339) 60) (qq (-5814308119883231) 97),
     qi (qq (-3904355720095363) 66) (qq (-1745899328670871) 91),
     qi (qq (4200435105358665) 71) (qq (355792291995733) 87) ]

def pairedCoupledAmpRe : ℚ := qq (4401836023357757) 52

def pairedCoupledAmpIm : ℚ := qq (-7098625326078357) 56

def pairedCoupledProbLo : ℚ := qq (4344267789331019) 52

def pairedCoupledProbHi : ℚ := qq (8695779781619185) 53

def pairedCoupledApproxAmp : QI := pairedScaledExpAmp pairedCoupledG pairedCoupledc 3 8

def pairedCoupledApproxProb : ℚ := normSqQI pairedCoupledApproxAmp

/-- Exported `spread` generator matrix `G` (`C = 12, m = 6`, `t = 1/20`). -/
def pairedSpreadG : Mat 5 5 :=
  !![     qi (qq (-234721) 44) (qq (-4422990258377637) 50),
    qi (qq (-8317032048849933) 50) (qq (4863638444634773) 57),
    qi (qq (2074936149988233) 52) (qq (-2502048954698537) 54),
    qi (qq (-6569583452790891) 56) (qq (5865620495647843) 58),
    qi (qq (6952113258702793) 59) (qq (-4010089365897597) 60);
         qi (qq (8317033461831329) 50) (qq (303977367299767) 53),
    qi (qq (-519172763) 44) (qq (-6643446256177975) 47),
    qi (qq (-2663395095735473) 46) (qq (772279032722895) 48),
    qi (qq (4055389835584693) 50) (qq (-6297284615107761) 52),
    qi (qq (-163820129296661) 48) (qq (5152225509273623) 55);
         qi (qq (-8300071375281139) 54) (qq (-5004099698639083) 55),
    qi (qq (332931891025955) 43) (qq (6178243554815013) 51),
    qi (qq (-6779158401) 40) (qq (-8116478871426565) 46),
    qi (qq (-5211924813566571) 46) (qq (8755483236179595) 49),
    qi (qq (2203813023690753) 48) (qq (-2759433143727471) 50);
         qi (qq (6581811564747525) 56) (qq (5865176646995117) 58),
    qi (qq (-8128751928310697) 51) (qq (-6297071325467925) 52),
    qi (qq (5220042300074783) 46) (qq (4377358072357125) 48),
    qi (qq (-593347748755) 40) (qq (-7038655942349365) 45),
    qi (qq (-6405210633726049) 46) (qq (3115268960604819) 47);
         qi (qq (-7841901463703781) 59) (qq (-4039520391857989) 60),
    qi (qq (184252308390279) 48) (qq (5203700756218999) 55),
    qi (qq (-4998344043490901) 49) (qq (-2775734881843121) 50),
    qi (qq (3547925162858147) 45) (qq (1575329472651017) 46),
    qi (qq (-785604294455029) 44) (qq (-5192647959410147) 45) ]

/-- Exported `spread` seed coefficients `c`. -/
def pairedSpreadc : Fin 5 → QI :=
  ![ qi (qq (2250051359168025) 51) (qq (-1125899906842623) 109),
     qi (qq (-5665894976094325) 57) (qq (-4874091509361009) 102),
     qi (qq (5941168462950277) 61) (qq (-8360036447426837) 99),
     qi (qq (-732297718010141) 62) (qq (4421517287219881) 94),
     qi (qq (7262900688044195) 70) (qq (5647743536169551) 91) ]

def pairedSpreadAmpRe : ℚ := qq (8460903660461771) 53

def pairedSpreadAmpIm : ℚ := qq (-5797020466949765) 55

def pairedSpreadProbLo : ℚ := qq (8124856107556109) 53

def pairedSpreadProbHi : ℚ := qq (2059297206462639) 51

def pairedSpreadApproxAmp : QI := pairedScaledExpAmp pairedSpreadG pairedSpreadc 3 8

def pairedSpreadApproxProb : ℚ := normSqQI pairedSpreadApproxAmp

theorem paired_base_matrix_bound :
    |pairedBaseAmpRe - (pairedBaseApproxAmp).re| ≤ (1 / 10 ^ 6 : ℚ) ∧
    |pairedBaseAmpIm - (pairedBaseApproxAmp).im| ≤ (1 / 10 ^ 6 : ℚ) ∧
    pairedBaseProbLo ≤ pairedBaseApproxProb ∧ pairedBaseApproxProb ≤ pairedBaseProbHi := by
  decide +kernel

theorem paired_coupled_matrix_bound :
    |pairedCoupledAmpRe - (pairedCoupledApproxAmp).re| ≤ (1 / 10 ^ 6 : ℚ) ∧
    |pairedCoupledAmpIm - (pairedCoupledApproxAmp).im| ≤ (1 / 10 ^ 6 : ℚ) ∧
    pairedCoupledProbLo ≤ pairedCoupledApproxProb ∧
      pairedCoupledApproxProb ≤ pairedCoupledProbHi := by
  decide +kernel

theorem paired_spread_matrix_bound :
    |pairedSpreadAmpRe - (pairedSpreadApproxAmp).re| ≤ (1 / 10 ^ 6 : ℚ) ∧
    |pairedSpreadAmpIm - (pairedSpreadApproxAmp).im| ≤ (1 / 10 ^ 6 : ℚ) ∧
    pairedSpreadProbLo ≤ pairedSpreadApproxProb ∧
      pairedSpreadApproxProb ≤ pairedSpreadProbHi := by
  decide +kernel

theorem paired_response_interval_separation :
    pairedCoupledProbHi + (1 / 1000 : ℚ) < pairedBaseProbLo ∧
    pairedSpreadProbHi + (1 / 20 : ℚ) < pairedBaseProbLo ∧
    pairedBaseProbLo - pairedSpreadProbHi >
      10 * (pairedBaseProbLo - pairedCoupledProbHi) := by
  decide +kernel

theorem paired_lambda_matrix_separated :
    pairedCoupledApproxProb + (1 / 1000 : ℚ) < pairedBaseApproxProb := by
  have hb := paired_base_matrix_bound
  have hc := paired_coupled_matrix_bound
  have hs := paired_response_interval_separation
  rcases hb with ⟨_, _, hbLo, _⟩
  rcases hc with ⟨_, _, _, hcHi⟩
  rcases hs with ⟨hsep, _, _⟩
  linarith

theorem paired_spread_matrix_separated :
    pairedSpreadApproxProb + (1 / 20 : ℚ) < pairedBaseApproxProb := by
  have hb := paired_base_matrix_bound
  have hs := paired_spread_matrix_bound
  have hi := paired_response_interval_separation
  rcases hb with ⟨_, _, hbLo, _⟩
  rcases hs with ⟨_, _, _, hsHi⟩
  rcases hi with ⟨_, hsep, _⟩
  linarith

/-! ## Matrix-exponential bridge for the degree-20 scaled Taylor approximation -/

noncomputable local instance pairedRatNormedAlgebra5 :
    NormedAlgebra ℚ ((Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)) :=
  NormedAlgebra.restrictScalars ℚ ℂ ((Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ))

lemma paired_toCLin_qsmul {m : ℕ} (G : Mat m m) (r : ℚ) :
    toCLin (q r • G) = (r : ℂ) • toCLin G := by
  apply ContinuousLinearMap.ext
  intro v
  rw [toCLin_apply, ContinuousLinearMap.smul_apply, toCLin_apply,
    toCMat_smul, toComplex_q]
  exact Matrix.smul_mulVec (r : ℂ) (toCMat G) v

lemma paired_toCLin_taylorPoly_apply {m : ℕ} (G : Mat m m) (d : ℕ)
    (v : Fin m → ℂ) :
    toCLin (taylorPoly G 1 d) v =
      ∑ k ∈ Finset.range (d + 1),
        (((1 : ℂ) ^ k / (k.factorial : ℂ)) • (toCLin G ^ k)) v := by
  rw [toCLin_apply, toCMat_taylorPoly, Matrix.sum_mulVec]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.smul_mulVec, ContinuousLinearMap.smul_apply,
    toCLin_pow_apply, toCMat_pow]
  simp

lemma paired_norm_expPow_sub_pow_le {m : ℕ}
    (E Q : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ))
    {M η : ℝ} (hM0 : 0 ≤ M) (hη0 : 0 ≤ η)
    (hE : ‖E‖ ≤ M) (hQ : ‖Q‖ ≤ M) (hD : ‖E - Q‖ ≤ η)
    (k : ℕ) (v : Fin m → ℂ) :
    ‖(E ^ k) v - (Q ^ k) v‖ ≤ (k : ℝ) * M ^ (k - 1) * η * ‖v‖ := by
  have hmain : ∀ k : ℕ, ∀ w : Fin m → ℂ,
      ‖(E ^ k) w - (Q ^ k) w‖ ≤ (k : ℝ) * M ^ (k - 1) * η * ‖w‖ := by
    intro k
    induction k with
    | zero => intro w; simp
    | succ k ihk =>
        intro w
        have hQpow : ∀ j : ℕ, ∀ u : Fin m → ℂ,
            ‖(Q ^ j) u‖ ≤ M ^ j * ‖u‖ := by
          intro j
          induction j with
          | zero => intro u; simp
          | succ j ihj =>
              intro u
              rw [pow_succ', ContinuousLinearMap.mul_apply]
              calc ‖Q ((Q ^ j) u)‖ ≤ ‖Q‖ * ‖(Q ^ j) u‖ :=
                    ContinuousLinearMap.le_opNorm _ _
                _ ≤ M * (M ^ j * ‖u‖) :=
                    mul_le_mul hQ (ihj u) (norm_nonneg _) hM0
                _ = M ^ (j + 1) * ‖u‖ := by
                    rw [pow_succ']; ring
        have hdecomp : (E ^ (k + 1)) w - (Q ^ (k + 1)) w =
            E ((E ^ k) w - (Q ^ k) w) + (E - Q) ((Q ^ k) w) := by
          rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply,
            ContinuousLinearMap.mul_apply]
          rw [map_sub, ContinuousLinearMap.sub_apply]
          abel
        rw [hdecomp]
        have h1 : ‖E ((E ^ k) w - (Q ^ k) w)‖ ≤
            M * ((k : ℝ) * M ^ (k - 1) * η * ‖w‖) := by
          calc ‖E ((E ^ k) w - (Q ^ k) w)‖
              ≤ ‖E‖ * ‖(E ^ k) w - (Q ^ k) w‖ :=
                  ContinuousLinearMap.le_opNorm _ _
            _ ≤ M * ((k : ℝ) * M ^ (k - 1) * η * ‖w‖) :=
                mul_le_mul hE (ihk w) (norm_nonneg _) hM0
        have h2 : ‖(E - Q) ((Q ^ k) w)‖ ≤ η * (M ^ k * ‖w‖) := by
          calc ‖(E - Q) ((Q ^ k) w)‖
              ≤ ‖E - Q‖ * ‖(Q ^ k) w‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ η * (M ^ k * ‖w‖) :=
                mul_le_mul hD (hQpow k w) (norm_nonneg _) hη0
        have hsum : ‖E ((E ^ k) w - (Q ^ k) w) + (E - Q) ((Q ^ k) w)‖ ≤
            M * ((k : ℝ) * M ^ (k - 1) * η * ‖w‖) + η * (M ^ k * ‖w‖) :=
          (norm_add_le _ _).trans (add_le_add h1 h2)
        have halg : M * ((k : ℝ) * M ^ (k - 1) * η * ‖w‖) + η * (M ^ k * ‖w‖) =
            ((k + 1 : ℕ) : ℝ) * M ^ ((k + 1) - 1) * η * ‖w‖ := by
          cases k with
          | zero => simp
          | succ j =>
              have hpow : M ^ (j + 1) = M * M ^ j := by rw [pow_succ']
              rw [Nat.add_sub_cancel]
              calc M * (((j + 1 : ℕ) : ℝ) * M ^ (j + 1 - 1) * η * ‖w‖) +
                    η * (M ^ (j + 1) * ‖w‖)
                  = M * (((j + 1 : ℕ) : ℝ) * M ^ j * η * ‖w‖) +
                    η * ((M * M ^ j) * ‖w‖) := by rw [Nat.add_sub_cancel, hpow]
                _ = ((j + 1 : ℕ) : ℝ) * M ^ (j + 1) * η * ‖w‖ +
                    M ^ (j + 1) * η * ‖w‖ := by
                    rw [hpow]; ring
                _ = (((j + 1 : ℕ) : ℝ) + 1) * M ^ (j + 1) * η * ‖w‖ := by ring
                _ = ((j + 1 + 1 : ℕ) : ℝ) * M ^ (j + 1 + 1 - 1) * η * ‖w‖ := by
                    norm_num
        exact hsum.trans (le_of_eq halg)
  exact hmain k v

lemma paired_exp_amp_close_D20
    (G : Mat 5 5) (c : Fin 5 → QI)
    (hStep : ‖toCLin (q ((1 / 20 : ℚ) / (2 : ℚ) ^ 3) • G)‖ ≤ 21 / 8)
    (hc : frobSqVec c ≤ 3 / 2)
    (hQbound :
      ‖toCLin (taylorPoly (q ((1 / 20 : ℚ) / (2 : ℚ) ^ 3) • G) 1 20)‖ ≤ 9 / 4) :
    ‖matrixExpAmp G c (1 / 20 : ℝ) -
      BookProof.Phi4.MomRankTwo.toComplex
        (pairedScaledExpAmp G c 3 20)‖ ≤ 1 / 50000 := by
  let step : Mat 5 5 := q ((1 / 20 : ℚ) / (2 : ℚ) ^ 3) • G
  let Qmat : Mat 5 5 := taylorPoly step 1 20
  let A : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) := toCLin step
  let E : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) := NormedSpace.exp A
  let Q : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) := toCLin Qmat
  have hAeq : A = (1 / 160 : ℂ) • toCLin G := by
    dsimp [A, step]
    rw [paired_toCLin_qsmul]
    norm_num
  have hη0 : 0 ≤ (21 / 8 : ℝ) ^ 21 / ((20 + 1).factorial : ℝ) * 55 := by
    positivity
  have hη_le : (21 / 8 : ℝ) ^ 21 / ((20 + 1).factorial : ℝ) * 55 ≤
      1 / 1000 := by
    norm_num
  have hexp_bound : Real.exp (21 / 8 : ℝ) ≤ 55 := by
    have hle : (21 / 8 : ℝ) ≤ 4 := by norm_num
    have h := Real.exp_le_exp.mpr hle
    have h4 : Real.exp 4 ≤ 55 := by
      have he : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num,
          Real.exp_add, Real.exp_add, Real.exp_add]
        ring
      rw [he]
      have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have h2 : (Real.exp 1) ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt h1) 4
      have h3 : (2.7182818286 : ℝ) ^ 4 < 55 := by norm_num
      linarith
    exact h.trans h4
  have hD : ‖E - Q‖ ≤ (21 / 8 : ℝ) ^ 21 / ((20 + 1).factorial : ℝ) * 55 := by
    apply ContinuousLinearMap.opNorm_le_bound _ hη0
    intro v
    have h := BookProof.Phi4.norm_apply_exp_sub_taylor_le A (1 : ℝ) 20 v
    have hsum : (∑ k ∈ Finset.range (20 + 1),
        (((((1 : ℝ) : ℂ) ^ k) / (k.factorial : ℂ)) • (A ^ k)) v) = Q v := by
      dsimp [Q, Qmat, A]
      rw [paired_toCLin_taylorPoly_apply step 20 v]
      apply Finset.sum_congr rfl
      intro k _
      simp
    have h' := h
    rw [hsum] at h'
    have hraw : ‖E v - Q v‖ ≤
        (‖A‖ * |(1 : ℝ)|) ^ 21 / ((20 + 1).factorial : ℝ) *
          Real.exp (‖A‖ * |(1 : ℝ)|) * ‖v‖ := by
      simpa [E] using h'
    have hR : ‖A‖ * |(1 : ℝ)| ≤ 21 / 8 := by
      simpa [A, step] using hStep
    have hpow : (‖A‖ * |(1 : ℝ)|) ^ 21 ≤ (21 / 8 : ℝ) ^ 21 :=
      pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (abs_nonneg _)) hR 21
    have hexp : Real.exp (‖A‖ * |(1 : ℝ)|) ≤ 55 :=
      (Real.exp_le_exp.mpr hR).trans hexp_bound
    have h1 : (‖A‖ * |(1 : ℝ)|) ^ 21 / ((20 + 1).factorial : ℝ) ≤
        (21 / 8 : ℝ) ^ 21 / ((20 + 1).factorial : ℝ) :=
      div_le_div_of_nonneg_right hpow (by positivity)
    have h2 : (‖A‖ * |(1 : ℝ)|) ^ 21 / ((20 + 1).factorial : ℝ) *
        Real.exp (‖A‖ * |(1 : ℝ)|) ≤
        (21 / 8 : ℝ) ^ 21 / ((20 + 1).factorial : ℝ) * 55 :=
      mul_le_mul h1 hexp (Real.exp_nonneg _) (by positivity)
    exact hraw.trans (by
      have h2' := mul_le_mul_of_nonneg_right h2 (norm_nonneg v)
      convert h2' using 1)
  have hQ : ‖Q‖ ≤ 9 / 4 := by
    dsimp [Q, Qmat, step]
    exact hQbound
  have hM0 : (0 : ℝ) ≤ 2251 / 1000 := by norm_num
  have hE : ‖E‖ ≤ 2251 / 1000 := by
    have htri : ‖E‖ ≤ ‖E - Q‖ + ‖Q‖ := by
      have h := norm_add_le (E - Q) Q
      simpa [sub_add_cancel] using h
    have hDle : ‖E - Q‖ ≤ 1 / 1000 := hD.trans hη_le
    calc ‖E‖ ≤ ‖E - Q‖ + ‖Q‖ := htri
      _ ≤ 1 / 1000 + 9 / 4 := add_le_add hDle hQ
      _ = 2251 / 1000 := by norm_num
  have hQle : ‖Q‖ ≤ 2251 / 1000 := by
    calc ‖Q‖ ≤ 9 / 4 := hQ
      _ ≤ 2251 / 1000 := by norm_num
  let η : ℝ := (21 / 8 : ℝ) ^ 21 / ((20 + 1).factorial : ℝ) * 55
  have hA8 : (8 : ℕ) • A = (1 / 20 : ℂ) • toCLin G := by
    rw [hAeq]
    have hsmul : (8 : ℕ) • ((1 / 160 : ℂ) • toCLin G) =
        (1 / 20 : ℂ) • toCLin G := by
      rw [← Nat.cast_smul_eq_nsmul ℂ]
      rw [smul_smul]
      norm_num
    exact hsmul
  have h8eq : matrixExpVec G c (1 / 20 : ℝ) = (E ^ 8) (toCVec c) := by
    calc matrixExpVec G c (1 / 20 : ℝ)
        = NormedSpace.exp (((1 / 20 : ℝ) : ℂ) • toCLin G) (toCVec c) := rfl
      _ = NormedSpace.exp ((8 : ℕ) • A) (toCVec c) := by
          have hsc : (((1 / 20 : ℝ) : ℂ)) = (1 / 20 : ℂ) := by norm_num
          rw [hsc, ← hA8]
      _ = (E ^ 8) (toCVec c) := by
          rw [NormedSpace.exp_nsmul]
  have hQapply : (Q ^ 8) (toCVec c) =
      toCVec (Matrix.mulVec (Qmat ^ 8) c) := by
    dsimp [Q, Qmat]
    have h1 := toCLin_pow_apply (taylorPoly step 1 20) 8 (toCVec c)
    rw [h1, ← toCMat_pow, toCMat_mulVec_toCVec]
  have hpoly : BookProof.Phi4.MomRankTwo.toComplex
      (pairedScaledExpAmp G c 3 20) =
      star (toCVec c) ⬝ᵥ (Q ^ 8) (toCVec c) := by
    rw [hQapply]
    unfold pairedScaledExpAmp
    dsimp [step, Qmat]
    rw [toComplex_qdot]
  have hsplit : matrixExpAmp G c (1 / 20 : ℝ) -
      BookProof.Phi4.MomRankTwo.toComplex (pairedScaledExpAmp G c 3 20) =
      star (toCVec c) ⬝ᵥ
        (matrixExpVec G c (1 / 20 : ℝ) - (Q ^ 8) (toCVec c)) := by
    rw [hpoly, matrixExpAmp, h8eq]
    exact (dotProduct_sub_right (toCVec c) _ _).symm
  have hη_nonneg : (0 : ℝ) ≤ η := by positivity
  have hDη : ‖E - Q‖ ≤ η := by simpa [η] using hD
  have hvec := paired_norm_expPow_sub_pow_le E Q hM0 hη_nonneg hE hQle hDη 8 (toCVec c)
  have hvec' : ‖(E ^ 8) (toCVec c) - (Q ^ 8) (toCVec c)‖ ≤
      (8 : ℝ) * (2251 / 1000 : ℝ) ^ (8 - 1) * η * ‖toCVec c‖ := by
    simpa [η] using hvec
  have hcR : ((frobSqVec c : ℚ) : ℝ) ≤ (3 / 2 : ℝ) := by
    have hfq : (frobSqVec c : ℚ) ≤ (3 / 2 : ℚ) := hc
    have hf : ((frobSqVec c : ℚ) : ℝ) ≤ ((3 / 2 : ℚ) : ℝ) :=
      by exact_mod_cast hfq
    norm_num at hf
    exact hf
  have hnormc : ‖toCVec c‖ ≤ 5 / 4 := by
    have h := norm_toCVec_le c
    have hsqrt : Real.sqrt ((frobSqVec c : ℝ)) ≤ Real.sqrt (3 / 2 : ℝ) :=
      Real.sqrt_le_sqrt hcR
    refine h.trans (hsqrt.trans ?_)
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  have hnorm_diff : ‖matrixExpVec G c (1 / 20 : ℝ) - (Q ^ 8) (toCVec c)‖ ≤
      (8 : ℝ) * (2251 / 1000 : ℝ) ^ (8 - 1) * η * (5 / 4) := by
    rw [h8eq]
    calc ‖(E ^ 8) (toCVec c) - (Q ^ 8) (toCVec c)‖
        ≤ (8 : ℝ) * (2251 / 1000 : ℝ) ^ (8 - 1) * η * ‖toCVec c‖ := hvec'
      _ ≤ (8 : ℝ) * (2251 / 1000 : ℝ) ^ (8 - 1) * η * (5 / 4) := by
          gcongr
  have hfactor : Real.sqrt ((5 : ℝ) * (frobSqVec c : ℝ)) ≤ 3 := by
    have hprod : (5 : ℝ) * (frobSqVec c : ℝ) ≤ 15 / 2 := by linarith
    calc Real.sqrt ((5 : ℝ) * (frobSqVec c : ℝ)) ≤ Real.sqrt (15 / 2 : ℝ) :=
          Real.sqrt_le_sqrt hprod
      _ ≤ 3 := by
          rw [Real.sqrt_le_iff]
          constructor <;> norm_num
  rw [hsplit]
  calc ‖star (toCVec c) ⬝ᵥ
          (matrixExpVec G c (1 / 20 : ℝ) - (Q ^ 8) (toCVec c))‖
      ≤ Real.sqrt ((5 : ℝ) * (frobSqVec c : ℝ)) *
          ‖matrixExpVec G c (1 / 20 : ℝ) - (Q ^ 8) (toCVec c)‖ :=
        norm_dot_toCVec_le c _
    _ ≤ 3 * ((8 : ℝ) * (2251 / 1000 : ℝ) ^ (8 - 1) * η * (5 / 4)) :=
        mul_le_mul hfactor hnorm_diff (norm_nonneg _) (by positivity)
    _ ≤ 1 / 50000 := by
        dsimp [η]
        norm_num

/-- Row `l^1` sum of the real and imaginary parts of a rational matrix row. -/
def pairedReImAbsRow {m n : ℕ} (A : Mat m n) (i : Fin m) : ℚ :=
  ∑ j : Fin n, (|(A i j).re| + |(A i j).im|)

lemma paired_linfty_norm_toCMat_le_of_reImRow {m n : ℕ}
    (A : Mat m n) {R : ℚ} (hR0 : 0 ≤ R)
    (hR : ∀ i, pairedReImAbsRow A i ≤ R) :
    ‖toCMat A‖ ≤ (R : ℝ) := by
  rw [Matrix.linfty_opNorm_def]
  let B : NNReal := ⟨(R : ℝ), by exact_mod_cast hR0⟩
  change (((Finset.univ.sup fun i =>
      ∑ j, ‖toCMat A i j‖₊) : NNReal) : ℝ) ≤ (B : ℝ)
  rw [NNReal.coe_le_coe]
  apply Finset.sup_le
  intro i _
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_sum, coe_nnnorm, B, NNReal.coe_mk]
  have hrow : ∑ j : Fin n, ‖toCMat A i j‖ ≤ (R : ℝ) := by
    calc ∑ j : Fin n, ‖toCMat A i j‖
        ≤ ∑ j : Fin n, (|(A i j).re| + |(A i j).im| : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          simp only [toCMat, BookProof.Phi4.MomRankTwo.toCMat, Matrix.map_apply]
          have h := Complex.norm_le_abs_re_add_abs_im
            (BookProof.Phi4.MomRankTwo.toComplex (A i j))
          simpa [BookProof.Phi4.MomRankTwo.toComplex] using h
      _ = ((pairedReImAbsRow A i : ℚ) : ℝ) := by
          simp [pairedReImAbsRow]
      _ ≤ (R : ℝ) := by exact_mod_cast hR i
  exact hrow

def pairedBaseApproxAmp20 : QI := pairedScaledExpAmp pairedBaseG pairedBasec 3 20
def pairedCoupledApproxAmp20 : QI :=
  pairedScaledExpAmp pairedCoupledG pairedCoupledc 3 20
def pairedSpreadApproxAmp20 : QI :=
  pairedScaledExpAmp pairedSpreadG pairedSpreadc 3 20

theorem pairedBaseG_reImRow_le :
    ∀ i : Fin 5, pairedReImAbsRow pairedBaseG i ≤ 420 := by
  decide +kernel

theorem pairedCoupledG_reImRow_le :
    ∀ i : Fin 5, pairedReImAbsRow pairedCoupledG i ≤ 420 := by
  decide +kernel

theorem pairedSpreadG_reImRow_le :
    ∀ i : Fin 5, pairedReImAbsRow pairedSpreadG i ≤ 420 := by
  decide +kernel

theorem pairedBaseQ_reImRow_le :
    ∀ i : Fin 5,
      pairedReImAbsRow
        (taylorPoly (q ((1 / 20 : ℚ) / (2 : ℚ) ^ 3) • pairedBaseG) 1 20) i ≤
        9 / 4 := by
  decide +kernel

theorem pairedCoupledQ_reImRow_le :
    ∀ i : Fin 5,
      pairedReImAbsRow
        (taylorPoly (q ((1 / 20 : ℚ) / (2 : ℚ) ^ 3) • pairedCoupledG) 1 20) i ≤
        9 / 4 := by
  decide +kernel

theorem pairedSpreadQ_reImRow_le :
    ∀ i : Fin 5,
      pairedReImAbsRow
        (taylorPoly (q ((1 / 20 : ℚ) / (2 : ℚ) ^ 3) • pairedSpreadG) 1 20) i ≤
        9 / 4 := by
  decide +kernel

lemma pairedBaseQ_linfty_le :
    ‖toCLin (taylorPoly (q ((1 / 20 : ℚ) / (2 : ℚ) ^ 3) • pairedBaseG) 1 20)‖ ≤
      9 / 4 := by
  rw [toCLin_norm_eq]
  simpa using paired_linfty_norm_toCMat_le_of_reImRow
    (taylorPoly (q ((1 / 20 : ℚ) / (2 : ℚ) ^ 3) • pairedBaseG) 1 20)
    (by norm_num : (0 : ℚ) ≤ 9 / 4) pairedBaseQ_reImRow_le

lemma pairedCoupledQ_linfty_le :
    ‖toCLin (taylorPoly (q ((1 / 20 : ℚ) / (2 : ℚ) ^ 3) • pairedCoupledG) 1 20)‖ ≤
      9 / 4 := by
  rw [toCLin_norm_eq]
  simpa using paired_linfty_norm_toCMat_le_of_reImRow
    (taylorPoly (q ((1 / 20 : ℚ) / (2 : ℚ) ^ 3) • pairedCoupledG) 1 20)
    (by norm_num : (0 : ℚ) ≤ 9 / 4) pairedCoupledQ_reImRow_le

lemma pairedSpreadQ_linfty_le :
    ‖toCLin (taylorPoly (q ((1 / 20 : ℚ) / (2 : ℚ) ^ 3) • pairedSpreadG) 1 20)‖ ≤
      9 / 4 := by
  rw [toCLin_norm_eq]
  simpa using paired_linfty_norm_toCMat_le_of_reImRow
    (taylorPoly (q ((1 / 20 : ℚ) / (2 : ℚ) ^ 3) • pairedSpreadG) 1 20)
    (by norm_num : (0 : ℚ) ≤ 9 / 4) pairedSpreadQ_reImRow_le

theorem pairedBasec_frobSq_le : frobSqVec pairedBasec ≤ 3 / 2 := by
  decide +kernel

theorem pairedCoupledc_frobSq_le : frobSqVec pairedCoupledc ≤ 3 / 2 := by
  decide +kernel

theorem pairedSpreadc_frobSq_le : frobSqVec pairedSpreadc ≤ 3 / 2 := by
  decide +kernel

theorem paired_base_scaled_8_20_close :
    |(pairedBaseApproxAmp20 - pairedBaseApproxAmp).re| ≤ (1 / 10 ^ 7 : ℚ) ∧
    |(pairedBaseApproxAmp20 - pairedBaseApproxAmp).im| ≤ (1 / 10 ^ 7 : ℚ) := by
  decide +kernel

theorem paired_coupled_scaled_8_20_close :
    |(pairedCoupledApproxAmp20 - pairedCoupledApproxAmp).re| ≤ (1 / 10 ^ 7 : ℚ) ∧
    |(pairedCoupledApproxAmp20 - pairedCoupledApproxAmp).im| ≤ (1 / 10 ^ 7 : ℚ) := by
  decide +kernel

theorem paired_spread_scaled_8_20_close :
    |(pairedSpreadApproxAmp20 - pairedSpreadApproxAmp).re| ≤ (1 / 10 ^ 7 : ℚ) ∧
    |(pairedSpreadApproxAmp20 - pairedSpreadApproxAmp).im| ≤ (1 / 10 ^ 7 : ℚ) := by
  decide +kernel

lemma paired_step_linfty_le_of_G {m : ℕ} (G : Mat m m)
    (hG : ‖toCLin G‖ ≤ 420) :
    ‖toCLin (q ((1 / 20 : ℚ) / (2 : ℚ) ^ 3) • G)‖ ≤ 21 / 8 := by
  rw [paired_toCLin_qsmul]
  have hscalar : ‖(((1 / 20 : ℚ) / (2 : ℚ) ^ 3 : ℚ) : ℂ)‖ ≤ 1 / 160 := by
    have h : (((1 / 20 : ℚ) / (2 : ℚ) ^ 3 : ℚ) : ℂ) = (1 / 160 : ℂ) := by
      norm_num
    rw [h]
    norm_num
  calc ‖(((1 / 20 : ℚ) / (2 : ℚ) ^ 3 : ℚ) : ℂ) • toCLin G‖
      = ‖(((1 / 20 : ℚ) / (2 : ℚ) ^ 3 : ℚ) : ℂ)‖ * ‖toCLin G‖ := norm_smul _ _
    _ ≤ (1 / 160) * 420 := mul_le_mul hscalar hG (norm_nonneg _) (by norm_num)
    _ = 21 / 8 := by norm_num

lemma pairedBaseG_step_linfty_le :
    ‖toCLin (q ((1 / 20 : ℚ) / (2 : ℚ) ^ 3) • pairedBaseG)‖ ≤ 21 / 8 :=
  paired_step_linfty_le_of_G pairedBaseG (by
    rw [toCLin_norm_eq]
    exact paired_linfty_norm_toCMat_le_of_reImRow pairedBaseG
      (by norm_num) pairedBaseG_reImRow_le)

lemma pairedCoupledG_step_linfty_le :
    ‖toCLin (q ((1 / 20 : ℚ) / (2 : ℚ) ^ 3) • pairedCoupledG)‖ ≤ 21 / 8 :=
  paired_step_linfty_le_of_G pairedCoupledG (by
    rw [toCLin_norm_eq]
    exact paired_linfty_norm_toCMat_le_of_reImRow pairedCoupledG
      (by norm_num) pairedCoupledG_reImRow_le)

lemma pairedSpreadG_step_linfty_le :
    ‖toCLin (q ((1 / 20 : ℚ) / (2 : ℚ) ^ 3) • pairedSpreadG)‖ ≤ 21 / 8 :=
  paired_step_linfty_le_of_G pairedSpreadG (by
    rw [toCLin_norm_eq]
    exact paired_linfty_norm_toCMat_le_of_reImRow pairedSpreadG
      (by norm_num) pairedSpreadG_reImRow_le)

lemma paired_norm_toComplex_sub_le_of_re_im (z w : QI) {ε : ℚ}
    (hre : |z.re - w.re| ≤ ε) (him : |z.im - w.im| ≤ ε) :
    ‖BookProof.Phi4.MomRankTwo.toComplex z -
      BookProof.Phi4.MomRankTwo.toComplex w‖ ≤ 2 * (ε : ℝ) := by
  have hw : BookProof.Phi4.MomRankTwo.toComplex w =
      exportAmpC w.re w.im := by
    simp [exportAmpC, BookProof.Phi4.MomRankTwo.toComplex]
  rw [hw]
  exact norm_toComplex_sub_exportAmpC_le z hre him

lemma paired_exp_amp_close_of_D20 (G : Mat 5 5) (c : Fin 5 → QI)
    (a8 a20 : QI)
    (h20 : a20 = pairedScaledExpAmp G c 3 20)
    (hStep : ‖toCLin (q ((1 / 20 : ℚ) / (2 : ℚ) ^ 3) • G)‖ ≤ 21 / 8)
    (hc : frobSqVec c ≤ 3 / 2)
    (hQ : ‖toCLin (taylorPoly (q ((1 / 20 : ℚ) / (2 : ℚ) ^ 3) • G) 1 20)‖ ≤
      9 / 4)
    (hclose : |(a20 - a8).re| ≤ (1 / 10 ^ 7 : ℚ) ∧
      |(a20 - a8).im| ≤ (1 / 10 ^ 7 : ℚ)) :
    ‖matrixExpAmp G c (1 / 20 : ℝ) -
      BookProof.Phi4.MomRankTwo.toComplex a8‖ ≤ 1 / 40000 := by
  have h20exp := paired_exp_amp_close_D20 G c hStep hc hQ
  rw [← h20] at h20exp
  have hwalk : ‖BookProof.Phi4.MomRankTwo.toComplex a20 -
      BookProof.Phi4.MomRankTwo.toComplex a8‖ ≤ 2 * ((1 / 10 ^ 7 : ℚ) : ℝ) := by
    have h := paired_norm_toComplex_sub_le_of_re_im a20 a8 hclose.1 hclose.2
    norm_num at h ⊢
    exact h
  have hsplit : matrixExpAmp G c (1 / 20 : ℝ) -
      BookProof.Phi4.MomRankTwo.toComplex a8 =
      (matrixExpAmp G c (1 / 20 : ℝ) -
        BookProof.Phi4.MomRankTwo.toComplex a20) +
      (BookProof.Phi4.MomRankTwo.toComplex a20 -
        BookProof.Phi4.MomRankTwo.toComplex a8) := by
    ring
  rw [hsplit]
  calc ‖(matrixExpAmp G c (1 / 20 : ℝ) -
          BookProof.Phi4.MomRankTwo.toComplex a20) +
        (BookProof.Phi4.MomRankTwo.toComplex a20 -
          BookProof.Phi4.MomRankTwo.toComplex a8)‖
      ≤ ‖matrixExpAmp G c (1 / 20 : ℝ) -
          BookProof.Phi4.MomRankTwo.toComplex a20‖ +
        ‖BookProof.Phi4.MomRankTwo.toComplex a20 -
          BookProof.Phi4.MomRankTwo.toComplex a8‖ := norm_add_le _ _
    _ ≤ 1 / 50000 + 2 * ((1 / 10 ^ 7 : ℚ) : ℝ) := add_le_add h20exp hwalk
    _ ≤ 1 / 40000 := by norm_num

theorem paired_base_exp_amp_close :
    ‖matrixExpAmp pairedBaseG pairedBasec (1 / 20 : ℝ) -
      BookProof.Phi4.MomRankTwo.toComplex pairedBaseApproxAmp‖ ≤ 1 / 40000 :=
  paired_exp_amp_close_of_D20 pairedBaseG pairedBasec
    pairedBaseApproxAmp pairedBaseApproxAmp20 rfl
    pairedBaseG_step_linfty_le pairedBasec_frobSq_le pairedBaseQ_linfty_le
    paired_base_scaled_8_20_close

theorem paired_coupled_exp_amp_close :
    ‖matrixExpAmp pairedCoupledG pairedCoupledc (1 / 20 : ℝ) -
      BookProof.Phi4.MomRankTwo.toComplex pairedCoupledApproxAmp‖ ≤ 1 / 40000 :=
  paired_exp_amp_close_of_D20 pairedCoupledG pairedCoupledc
    pairedCoupledApproxAmp pairedCoupledApproxAmp20 rfl
    pairedCoupledG_step_linfty_le pairedCoupledc_frobSq_le pairedCoupledQ_linfty_le
    paired_coupled_scaled_8_20_close

theorem paired_spread_exp_amp_close :
    ‖matrixExpAmp pairedSpreadG pairedSpreadc (1 / 20 : ℝ) -
      BookProof.Phi4.MomRankTwo.toComplex pairedSpreadApproxAmp‖ ≤ 1 / 40000 :=
  paired_exp_amp_close_of_D20 pairedSpreadG pairedSpreadc
    pairedSpreadApproxAmp pairedSpreadApproxAmp20 rfl
    pairedSpreadG_step_linfty_le pairedSpreadc_frobSq_le pairedSpreadQ_linfty_le
    paired_spread_scaled_8_20_close

lemma paired_norm_sq_bounds_of_amp_close {z w : ℂ} {ε : ℝ}
    (hε : 0 ≤ ε) (hclose : ‖z - w‖ ≤ ε) (hw : ‖w‖ ≤ 1) :
    ‖w‖ ^ 2 - ε * (2 + ε) ≤ ‖z‖ ^ 2 ∧
      ‖z‖ ^ 2 ≤ ‖w‖ ^ 2 + ε * (2 + ε) := by
  have hdiff : |‖z‖ - ‖w‖| ≤ ε := (abs_norm_sub_norm_le z w).trans hclose
  have hz_le : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by
    have h := norm_add_le (z - w) w
    simpa [sub_add_cancel] using h
  have hsum : ‖z‖ + ‖w‖ ≤ 2 + ε := by linarith
  have hsum_nonneg : 0 ≤ ‖z‖ + ‖w‖ := by positivity
  have hcalc : |‖z‖ ^ 2 - ‖w‖ ^ 2| =
      |‖z‖ - ‖w‖| * (‖z‖ + ‖w‖) := by
    have hring : ‖z‖ ^ 2 - ‖w‖ ^ 2 =
        (‖z‖ - ‖w‖) * (‖z‖ + ‖w‖) := by ring
    rw [hring, abs_mul, abs_of_nonneg hsum_nonneg]
  have hbound : |‖z‖ ^ 2 - ‖w‖ ^ 2| ≤ ε * (2 + ε) := by
    rw [hcalc]
    exact mul_le_mul hdiff hsum hsum_nonneg hε
  have h := abs_le.mp hbound
  constructor <;> linarith

theorem paired_base_prob_margin :
    pairedBaseProbLo + (1 / 10 ^ 4 : ℚ) ≤ pairedBaseApproxProb ∧
      pairedBaseApproxProb + (1 / 10 ^ 4 : ℚ) ≤ pairedBaseProbHi := by
  decide +kernel

theorem paired_coupled_prob_margin :
    pairedCoupledProbLo + (1 / 10 ^ 4 : ℚ) ≤ pairedCoupledApproxProb ∧
      pairedCoupledApproxProb + (1 / 10 ^ 4 : ℚ) ≤ pairedCoupledProbHi := by
  decide +kernel

theorem paired_spread_prob_margin :
    pairedSpreadProbLo + (1 / 10 ^ 4 : ℚ) ≤ pairedSpreadApproxProb ∧
      pairedSpreadApproxProb + (1 / 10 ^ 4 : ℚ) ≤ pairedSpreadProbHi := by
  decide +kernel

theorem paired_base_exact_response_interval :
    (pairedBaseProbLo : ℝ) ≤
        ‖matrixExpAmp pairedBaseG pairedBasec (1 / 20 : ℝ)‖ ^ 2 ∧
      ‖matrixExpAmp pairedBaseG pairedBasec (1 / 20 : ℝ)‖ ^ 2 ≤
        (pairedBaseProbHi : ℝ) := by
  have hclose := paired_base_exp_amp_close
  have hmargin := paired_base_prob_margin
  have hw_sq_eq : ‖BookProof.Phi4.MomRankTwo.toComplex pairedBaseApproxAmp‖ ^ 2 =
      (pairedBaseApproxProb : ℝ) := by
    simpa [pairedBaseApproxProb] using
      norm_toCMat_entry_sq pairedBaseApproxAmp
  have hw_hi : pairedBaseApproxProb ≤ (1 : ℚ) := by
    have hhi : pairedBaseProbHi < (1 : ℚ) := by
      norm_num [pairedBaseProbHi, qq]
    linarith [hmargin.2, hhi]
  have hw_sq_le : ‖BookProof.Phi4.MomRankTwo.toComplex pairedBaseApproxAmp‖ ^ 2 ≤
      1 := by
    rw [hw_sq_eq]
    exact_mod_cast hw_hi
  have hw_le : ‖BookProof.Phi4.MomRankTwo.toComplex pairedBaseApproxAmp‖ ≤ 1 := by
    nlinarith [norm_nonneg (BookProof.Phi4.MomRankTwo.toComplex pairedBaseApproxAmp)]
  have hbounds := paired_norm_sq_bounds_of_amp_close
    (z := matrixExpAmp pairedBaseG pairedBasec (1 / 20 : ℝ))
    (w := BookProof.Phi4.MomRankTwo.toComplex pairedBaseApproxAmp)
    (ε := (1 / 40000 : ℝ)) (by norm_num) hclose hw_le
  have hidx := hbounds
  rw [hw_sq_eq] at hidx
  have hdelta : (1 / 40000 : ℝ) * (2 + 1 / 40000) ≤ 1 / 10 ^ 4 := by
    norm_num
  have hlo : (pairedBaseProbLo : ℝ) ≤
      (pairedBaseApproxProb : ℝ) -
        (1 / 40000 : ℝ) * (2 + 1 / 40000) := by
    have hm : (pairedBaseProbLo : ℝ) + ((1 / 10 ^ 4 : ℚ) : ℝ) ≤
        (pairedBaseApproxProb : ℝ) := by exact_mod_cast hmargin.1
    norm_num at hm ⊢
    linarith
  have hhi : (pairedBaseApproxProb : ℝ) +
      (1 / 40000 : ℝ) * (2 + 1 / 40000) ≤ (pairedBaseProbHi : ℝ) := by
    have hm : (pairedBaseApproxProb : ℝ) + ((1 / 10 ^ 4 : ℚ) : ℝ) ≤
        (pairedBaseProbHi : ℝ) := by exact_mod_cast hmargin.2
    norm_num at hm ⊢
    linarith
  constructor
  · exact hlo.trans hidx.1
  · exact hidx.2.trans hhi

theorem paired_coupled_exact_response_interval :
    (pairedCoupledProbLo : ℝ) ≤
        ‖matrixExpAmp pairedCoupledG pairedCoupledc (1 / 20 : ℝ)‖ ^ 2 ∧
      ‖matrixExpAmp pairedCoupledG pairedCoupledc (1 / 20 : ℝ)‖ ^ 2 ≤
        (pairedCoupledProbHi : ℝ) := by
  have hclose := paired_coupled_exp_amp_close
  have hmargin := paired_coupled_prob_margin
  have hw_sq_eq : ‖BookProof.Phi4.MomRankTwo.toComplex pairedCoupledApproxAmp‖ ^ 2 =
      (pairedCoupledApproxProb : ℝ) := by
    simpa [pairedCoupledApproxProb] using
      norm_toCMat_entry_sq pairedCoupledApproxAmp
  have hw_hi : pairedCoupledApproxProb ≤ (1 : ℚ) := by
    have hhi : pairedCoupledProbHi < (1 : ℚ) := by
      norm_num [pairedCoupledProbHi, qq]
    linarith [hmargin.2, hhi]
  have hw_sq_le : ‖BookProof.Phi4.MomRankTwo.toComplex pairedCoupledApproxAmp‖ ^ 2 ≤
      1 := by
    rw [hw_sq_eq]
    exact_mod_cast hw_hi
  have hw_le : ‖BookProof.Phi4.MomRankTwo.toComplex pairedCoupledApproxAmp‖ ≤ 1 := by
    nlinarith [norm_nonneg (BookProof.Phi4.MomRankTwo.toComplex pairedCoupledApproxAmp)]
  have hbounds := paired_norm_sq_bounds_of_amp_close
    (z := matrixExpAmp pairedCoupledG pairedCoupledc (1 / 20 : ℝ))
    (w := BookProof.Phi4.MomRankTwo.toComplex pairedCoupledApproxAmp)
    (ε := (1 / 40000 : ℝ)) (by norm_num) hclose hw_le
  have hidx := hbounds
  rw [hw_sq_eq] at hidx
  have hlo : (pairedCoupledProbLo : ℝ) ≤
      (pairedCoupledApproxProb : ℝ) -
        (1 / 40000 : ℝ) * (2 + 1 / 40000) := by
    have hm : (pairedCoupledProbLo : ℝ) + ((1 / 10 ^ 4 : ℚ) : ℝ) ≤
        (pairedCoupledApproxProb : ℝ) := by exact_mod_cast hmargin.1
    norm_num at hm ⊢
    linarith
  have hhi : (pairedCoupledApproxProb : ℝ) +
      (1 / 40000 : ℝ) * (2 + 1 / 40000) ≤ (pairedCoupledProbHi : ℝ) := by
    have hm : (pairedCoupledApproxProb : ℝ) + ((1 / 10 ^ 4 : ℚ) : ℝ) ≤
        (pairedCoupledProbHi : ℝ) := by exact_mod_cast hmargin.2
    norm_num at hm ⊢
    linarith
  constructor
  · exact hlo.trans hidx.1
  · exact hidx.2.trans hhi

theorem paired_spread_exact_response_interval :
    (pairedSpreadProbLo : ℝ) ≤
        ‖matrixExpAmp pairedSpreadG pairedSpreadc (1 / 20 : ℝ)‖ ^ 2 ∧
      ‖matrixExpAmp pairedSpreadG pairedSpreadc (1 / 20 : ℝ)‖ ^ 2 ≤
        (pairedSpreadProbHi : ℝ) := by
  have hclose := paired_spread_exp_amp_close
  have hmargin := paired_spread_prob_margin
  have hw_sq_eq : ‖BookProof.Phi4.MomRankTwo.toComplex pairedSpreadApproxAmp‖ ^ 2 =
      (pairedSpreadApproxProb : ℝ) := by
    simpa [pairedSpreadApproxProb] using
      norm_toCMat_entry_sq pairedSpreadApproxAmp
  have hw_hi : pairedSpreadApproxProb ≤ (1 : ℚ) := by
    have hhi : pairedSpreadProbHi < (1 : ℚ) := by
      norm_num [pairedSpreadProbHi, qq]
    linarith [hmargin.2, hhi]
  have hw_sq_le : ‖BookProof.Phi4.MomRankTwo.toComplex pairedSpreadApproxAmp‖ ^ 2 ≤
      1 := by
    rw [hw_sq_eq]
    exact_mod_cast hw_hi
  have hw_le : ‖BookProof.Phi4.MomRankTwo.toComplex pairedSpreadApproxAmp‖ ≤ 1 := by
    nlinarith [norm_nonneg (BookProof.Phi4.MomRankTwo.toComplex pairedSpreadApproxAmp)]
  have hbounds := paired_norm_sq_bounds_of_amp_close
    (z := matrixExpAmp pairedSpreadG pairedSpreadc (1 / 20 : ℝ))
    (w := BookProof.Phi4.MomRankTwo.toComplex pairedSpreadApproxAmp)
    (ε := (1 / 40000 : ℝ)) (by norm_num) hclose hw_le
  have hidx := hbounds
  rw [hw_sq_eq] at hidx
  have hlo : (pairedSpreadProbLo : ℝ) ≤
      (pairedSpreadApproxProb : ℝ) -
        (1 / 40000 : ℝ) * (2 + 1 / 40000) := by
    have hm : (pairedSpreadProbLo : ℝ) + ((1 / 10 ^ 4 : ℚ) : ℝ) ≤
        (pairedSpreadApproxProb : ℝ) := by exact_mod_cast hmargin.1
    norm_num at hm ⊢
    linarith
  have hhi : (pairedSpreadApproxProb : ℝ) +
      (1 / 40000 : ℝ) * (2 + 1 / 40000) ≤ (pairedSpreadProbHi : ℝ) := by
    have hm : (pairedSpreadApproxProb : ℝ) + ((1 / 10 ^ 4 : ℚ) : ℝ) ≤
        (pairedSpreadProbHi : ℝ) := by exact_mod_cast hmargin.2
    norm_num at hm ⊢
    linarith
  constructor
  · exact hlo.trans hidx.1
  · exact hidx.2.trans hhi

theorem paired_exact_response_separated :
    ‖matrixExpAmp pairedCoupledG pairedCoupledc (1 / 20 : ℝ)‖ ^ 2 +
        (1 / 1000 : ℝ) <
      ‖matrixExpAmp pairedBaseG pairedBasec (1 / 20 : ℝ)‖ ^ 2 ∧
    ‖matrixExpAmp pairedSpreadG pairedSpreadc (1 / 20 : ℝ)‖ ^ 2 +
        (1 / 20 : ℝ) <
      ‖matrixExpAmp pairedBaseG pairedBasec (1 / 20 : ℝ)‖ ^ 2 := by
  have hb := paired_base_exact_response_interval
  have hc := paired_coupled_exact_response_interval
  have hs := paired_spread_exact_response_interval
  have hsep := paired_response_interval_separation
  have h1 : (pairedCoupledProbHi : ℝ) + (1 / 1000 : ℝ) <
      (pairedBaseProbLo : ℝ) := by
    have h := hsep.1
    have hcast : ((pairedCoupledProbHi : ℚ) : ℝ) + ((1 / 1000 : ℚ) : ℝ) <
        (pairedBaseProbLo : ℝ) := by exact_mod_cast h
    norm_num at hcast
    exact hcast
  have h2 : (pairedSpreadProbHi : ℝ) + (1 / 20 : ℝ) <
      (pairedBaseProbLo : ℝ) := by
    have h := hsep.2.1
    have hcast : ((pairedSpreadProbHi : ℚ) : ℝ) + ((1 / 20 : ℚ) : ℝ) <
        (pairedBaseProbLo : ℝ) := by exact_mod_cast h
    norm_num at hcast
    exact hcast
  constructor <;> linarith

end BookProof.Phi4.PairedResponse

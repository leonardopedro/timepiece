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
the coupling and momentum-spread responses.  This is the finite-matrix layer;
the continuous-space embedding and exact-flow wrapper are separate.
-/

namespace BookProof.Phi4.PairedResponse

open BookProof.Phi4.LiveMatrix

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

end BookProof.Phi4.PairedResponse

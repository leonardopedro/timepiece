import BookProof.Phi4.ChapterScalarInInFrgLiveCert

/-!
# Finite-window matrix data for the live in-in expectation shift (`X3b`)

The Rust exporter in `fock_sirk/tests/phi4_inin_frg.rs`
(`live_inin_expectation_shift_is_deterministic_and_transcribable`) writes
`../target/phi4_inin_frg_live_matrix.json`.  For each regulator `κ = 1` and
`κ = 0` it records the degree-4 Hermite-window Shift-Invert SIRK Krylov data in
exact dyadic form: the `5 × 5` function generator `G`, the seed coefficients
`c` of the displaced initial state, and the projected field matrix
`F[i][j] = ⟨b_i, φ b_j⟩` in the orthonormal Krylov basis.  The finite-window
expectation is `(exp(t G) c)^* F (exp(t G) c)` at `t = 0.05`.

The matrices below are transcribed verbatim from the JSON.  The degree-15
Taylor approximations of both finite-window expectations are kernel-checked
(`decide +kernel`) against the dyadic expectation constants of
`ChapterScalarInInFrgLiveCert.lean` to `10⁻⁸`, and their difference is
kernel-checked against the transcribed regulator shift `Δφ_c(0.05)`.  This is
the matrix-to-charge layer for the `κ = 1` vs `κ = 0` form-domain shift theorem
`momContRegCS_field_shift_formDomain_zero_error_le`.

Everything is `sorry`-free and `axiom`-free.
-/

namespace BookProof.Phi4.InInLiveMatrix

open Matrix
open BookProof.Phi4

abbrev QI := QuadraticAlgebra ℚ (-1) 0
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) QI

/-- A dyadic rational `m / 2 ^ p`, kept in this form for compact transcription. -/
def qq (m : ℤ) (p : ℕ) : ℚ := (m : ℚ) / (2 : ℚ) ^ p

/-- A real rational in `ℚ[i]`. -/
def q (x : ℚ) : QI := ⟨x, 0⟩

/-- A complex rational in `ℚ[i]`. -/
def qi (re im : ℚ) : QI := ⟨re, im⟩

/-- Hermitian pairing `u^* v` in `ℚ[i]`. -/
def qdot {m : ℕ} (u v : Fin m → QI) : QI := ∑ i, star (u i) * v i

/-- Degree-`d` Taylor polynomial of `exp(t G)` in `ℚ[i]`. -/
def ininTaylorPoly {m : ℕ} (G : Mat m m) (t : ℚ) (d : ℕ) : Mat m m :=
  ∑ k ∈ Finset.range (d + 1),
    q (t ^ k / ((k.factorial : ℕ) : ℚ)) • G ^ k

/-- Degree-`d` Taylor vector `(∑_{k≤d} (t^k / k!) G^k) c`. -/
def ininTaylorVec {m : ℕ} (G : Mat m m) (c : Fin m → QI) (t : ℚ) (d : ℕ) :
    Fin m → QI :=
  Matrix.mulVec (ininTaylorPoly G t d) c

/-- Finite-window expectation `v^* F v` in `ℚ[i]`. -/
def ininExpVal {m : ℕ} (F : Mat m m) (v : Fin m → QI) : QI :=
  qdot v (Matrix.mulVec F v)

/-! ## Exported Krylov data -/

def ininKappa1G : Mat 5 5 := !![
    qi (qq (-108147) 47) (qq (-7033868114385379) 51),
    qi (qq (-5636894328963955) 50) (qq (3289362710630713) 55),
    qi (qq (6505264095406173) 53) (qq (-6571197031894677) 55),
    qi (qq (-4077297261763319) 55) (qq (1672827776120429) 57),
    qi (qq (6196016611092121) 60) (qq (-5767615103787043) 63);
    qi (qq (2818447177054167) 49) (qq (1644681352497395) 54),
    qi (qq (-11418127) 46) (qq (-8159455154791403) 48),
    qi (qq (-8703104507174989) 49) (qq (5023250002265829) 52),
    qi (qq (6483473569481971) 52) (qq (-6033979458705809) 54),
    qi (qq (-5811053566579815) 56) (qq (6908294835675819) 60);
    qi (qq (-6505265749597267) 53) (qq (-6571197031260201) 55),
    qi (qq (8703106009447361) 49) (qq (5023250085292073) 52),
    qi (qq (-1544234705) 47) (qq (-8014075290148939) 48),
    qi (qq (-590079537750149) 45) (qq (5874873978005879) 51),
    qi (qq (2657481795491537) 52) (qq (-1216398527540723) 54);
    qi (qq (2038680758199499) 54) (qq (3345660523645861) 58),
    qi (qq (-1620897567163999) 50) (qq (-6033987243190359) 54),
    qi (qq (4720696285459029) 48) (qq (2937439332501503) 50),
    qi (qq (-36409266525) 45) (qq (-5312469199524025) 47),
    qi (qq (-8927623760328679) 50) (qq (2511336147532635) 51);
    qi (qq (-3130178091311603) 59) (qq (-5745606415224207) 63),
    qi (qq (5869501726769593) 56) (qq (3437434539185041) 59),
    qi (qq (-5375026741083233) 53) (qq (-2422547122553083) 55),
    qi (qq (9000501169876087) 50) (qq (5007382047162373) 52),
    qi (qq (-8928119822577) 43) (qq (-5688229233563311) 49)
]

def ininKappa1c : Fin 5 → QI := ![
  qi (qq (8949008405226369) 53) (qq (-7) 59),
  qi (qq (-8095876924163069) 56) (qq (-13) 56),
  qi (qq (1148902279699621) 56) (qq (-355) 57),
  qi (qq (-12222458984255) 53) (qq (-671) 57),
  qi (qq (617124875979) 54) (qq (-205413) 59)
]

def ininKappa1F : Mat 5 5 := !![
    qi (qq (2980701967150247) 52) (qq (-1113) 67),
    qi (qq (-3035359262566817) 62) (qq (-4744594428750087) 53),
    qi (qq (1405902875301109) 52) (qq (2457472815817491) 54),
    qi (qq (-2868534375152285) 57) (qq (2745833238409993) 53),
    qi (qq (-624399741079231) 51) (qq (-3085850619992035) 56);
    qi (qq (-1517679631283387) 61) (qq (4744594428750087) 53),
    qi (qq (8235098269829657) 52) (qq (-77) 59),
    qi (qq (-978791874652883) 50) (qq (-2823219242722943) 52),
    qi (qq (-1685083902419617) 52) (qq (2786533030790059) 52),
    qi (qq (-741555386170667) 54) (qq (-6547335129489815) 58);
    qi (qq (5623611501204437) 54) (qq (-2457472815817489) 54),
    qi (qq (-7830334997223063) 53) (qq (2823219242722943) 52),
    qi (qq (4657093911943805) 53) (qq (-25) 62),
    qi (qq (-4887405248940531) 52) (qq (277001723781817) 49),
    qi (qq (6301857233550807) 57) (qq (3799410407529617) 55);
    qi (qq (-1434267187576145) 56) (qq (-5491666476819985) 54),
    qi (qq (-1685083902419617) 52) (qq (-5573066061580119) 53),
    qi (qq (-4887405248940533) 52) (qq (-8864055161018145) 54),
    qi (qq (-7673416361618573) 52) (qq (-43) 59),
    qi (qq (-2183032525419055) 53) (qq (7213529250450255) 53);
    qi (qq (-624399741079231) 51) (qq (6171701239984069) 57),
    qi (qq (-5932443089365331) 57) (qq (3273667564744917) 57),
    qi (qq (3150928616775393) 56) (qq (-7598820815059231) 56),
    qi (qq (-8732130101676215) 55) (qq (-450845578153141) 49),
    qi (qq (-4780240235954583) 52) (qq (-7) 58)
]

def ininKappa0G : Mat 5 5 := !![
    qi (qq (-38641) 47) (qq (-1449445414952645) 49),
    qi (qq (-5051810109879873) 50) (qq (8389035527344009) 57),
    qi (qq (5211419145623861) 53) (qq (-625918517283115) 52),
    qi (qq (-6385194398041381) 56) (qq (8450767087887809) 60),
    qi (qq (3843069380588869) 60) (qq (-1609675233257745) 62);
    qi (qq (631476264985665) 47) (qq (8389035519264799) 57),
    qi (qq (-10121743) 47) (qq (-3886978336584901) 47),
    qi (qq (-7812687885581737) 49) (qq (2005867606217859) 51),
    qi (qq (5610245597584009) 52) (qq (-4572546325354405) 54),
    qi (qq (-4033177302087801) 56) (qq (2152990325324699) 59);
    qi (qq (-5211419877971631) 53) (qq (-5007348135231825) 55),
    qi (qq (1953172156604333) 47) (qq (1002933810921531) 50),
    qi (qq (-6619277) 40) (qq (-7340285270903815) 48),
    qi (qq (-4579638004542725) 48) (qq (2574673516680005) 50),
    qi (qq (2046733573379379) 52) (qq (-3176184932940303) 56);
    qi (qq (3192626327681873) 55) (qq (264086761013175) 55),
    qi (qq (-2805152263014043) 51) (qq (-4572550155288119) 54),
    qi (qq (4579671703662779) 48) (qq (321834374505857) 47),
    qi (qq (-83781811131) 47) (qq (-8893761820026047) 48),
    qi (qq (-442000457027311) 46) (qq (7316670854962011) 53);
    qi (qq (-3880136663102517) 60) (qq (-3207657190872735) 63),
    qi (qq (8141366520797327) 57) (qq (8572216682772123) 61),
    qi (qq (-8272705535611583) 54) (qq (-6326023807366333) 57),
    qi (qq (7125288548803055) 50) (qq (7295617780912289) 53),
    qi (qq (-132687444739147) 47) (qq (-623077869924743) 46)
]

def ininKappa0c : Fin 5 → QI := ![
  qi (qq (280026783330717) 48) (qq (1) 57),
  qi (qq (-452558196041229) 52) (qq (-1) 51),
  qi (qq (462201106827163) 55) (qq (-533) 58),
  qi (qq (-38253846925283) 55) (qq (-9421) 57),
  qi (qq (24175344891) 50) (qq (-1494141) 60)
]

def ininKappa0F : Mat 5 5 := !![
    qi (qq (6005442017174547) 53) (qq (187) 66),
    qi (qq (-1495837506527333) 60) (qq (-4511513896526151) 53),
    qi (qq (2812369731330307) 53) (qq (2467603288749673) 54),
    qi (qq (-6478520506708741) 58) (qq (5671636627192909) 54),
    qi (qq (-8020837740136017) 55) (qq (-1227316453630785) 55);
    qi (qq (-1495837506527335) 60) (qq (4511513896526153) 53),
    qi (qq (4300754624040985) 51) (qq (21) 59),
    qi (qq (-7667527499795175) 53) (qq (-5192170614050785) 53),
    qi (qq (-6191813861960455) 54) (qq (5167467873041971) 53),
    qi (qq (-6334624061100375) 57) (qq (3055567497005367) 57);
    qi (qq (703092432832577) 51) (qq (-4935206577499343) 55),
    qi (qq (-3833763749897587) 52) (qq (162255331689087) 48),
    qi (qq (3342297437403209) 53) (qq (-9) 59),
    qi (qq (-538725049475899) 49) (qq (2818184113417235) 52),
    qi (qq (632186957475309) 52) (qq (4939498326944411) 55);
    qi (qq (-6478520506708735) 58) (qq (-5671636627192909) 54),
    qi (qq (-773976732745057) 51) (qq (-2583733936520987) 52),
    qi (qq (-8619600791614383) 53) (qq (-5636368226834469) 53),
    qi (qq (-7688702832393351) 52) (qq (-19) 58),
    qi (qq (-2259858454232911) 53) (qq (3709821889857609) 52);
    qi (qq (-501302358758501) 51) (qq (4909265814523143) 57),
    qi (qq (-1583656015275097) 55) (qq (-6111134994010765) 58),
    qi (qq (2528747829901239) 54) (qq (-4939498326944415) 55),
    qi (qq (-2259858454232909) 53) (qq (-3709821889857609) 52),
    qi (qq (-527388643872329) 49) (qq (-1) 57)
]

/-! ## Kernel-checked matrix-to-charge transcriptions -/

/-- Degree-15 finite-matrix Taylor expectation for `κ = 1` agrees with the
transcribed dyadic expectation to `10⁻⁸`. -/
theorem phi4InInMatrixKappa1_taylor_bound :
    |(ininExpVal ininKappa1F
          (ininTaylorVec ininKappa1G ininKappa1c (1 / 20) 15)).re -
        phi4InInKappa1Re| ≤ 1 / 100000000 ∧
      |(ininExpVal ininKappa1F
          (ininTaylorVec ininKappa1G ininKappa1c (1 / 20) 15)).im -
        phi4InInKappa1Im| ≤ 1 / 100000000 := by
  decide +kernel

/-- Degree-15 finite-matrix Taylor expectation for `κ = 0` agrees with the
transcribed dyadic expectation to `10⁻⁸`. -/
theorem phi4InInMatrixKappa0_taylor_bound :
    |(ininExpVal ininKappa0F
          (ininTaylorVec ininKappa0G ininKappa0c (1 / 20) 15)).re -
        phi4InInKappa0Re| ≤ 1 / 100000000 ∧
      |(ininExpVal ininKappa0F
          (ininTaylorVec ininKappa0G ininKappa0c (1 / 20) 15)).im -
        phi4InInKappa0Im| ≤ 1 / 100000000 := by
  decide +kernel

/-- The difference of the two finite-matrix Taylor expectations agrees with the
transcribed regulator shift `Δφ_c(0.05)` to `2 · 10⁻⁸`. -/
theorem phi4InInMatrix_shift_taylor22_bound :
    |((ininExpVal ininKappa1F
          (ininTaylorVec ininKappa1G ininKappa1c (1 / 20) 22)).re -
        (ininExpVal ininKappa0F
          (ininTaylorVec ininKappa0G ininKappa0c (1 / 20) 22)).re) -
        phi4InInShiftRe| ≤ 1 / 50000000 ∧
      |((ininExpVal ininKappa1F
          (ininTaylorVec ininKappa1G ininKappa1c (1 / 20) 22)).im -
        (ininExpVal ininKappa0F
          (ininTaylorVec ininKappa0G ininKappa0c (1 / 20) 22)).im) -
        phi4InInShiftIm| ≤ 1 / 50000000 := by
  decide +kernel

theorem phi4InInMatrix_shift_taylor_bound :
    |((ininExpVal ininKappa1F
          (ininTaylorVec ininKappa1G ininKappa1c (1 / 20) 15)).re -
        (ininExpVal ininKappa0F
          (ininTaylorVec ininKappa0G ininKappa0c (1 / 20) 15)).re) -
        phi4InInShiftRe| ≤ 1 / 50000000 ∧
      |((ininExpVal ininKappa1F
          (ininTaylorVec ininKappa1G ininKappa1c (1 / 20) 15)).im -
        (ininExpVal ininKappa0F
          (ininTaylorVec ininKappa0G ininKappa0c (1 / 20) 15)).im) -
        phi4InInShiftIm| ≤ 1 / 50000000 := by
  have h1 := phi4InInMatrixKappa1_taylor_bound
  have h0 := phi4InInMatrixKappa0_taylor_bound
  have hdec := phi4InInShift_decomposition
  constructor
  · have hsplit :
        (ininExpVal ininKappa1F
            (ininTaylorVec ininKappa1G ininKappa1c (1 / 20) 15)).re -
          (ininExpVal ininKappa0F
            (ininTaylorVec ininKappa0G ininKappa0c (1 / 20) 15)).re -
          phi4InInShiftRe =
        ((ininExpVal ininKappa1F
            (ininTaylorVec ininKappa1G ininKappa1c (1 / 20) 15)).re -
          phi4InInKappa1Re) -
        ((ininExpVal ininKappa0F
            (ininTaylorVec ininKappa0G ininKappa0c (1 / 20) 15)).re -
          phi4InInKappa0Re) := by
      rw [show phi4InInShiftRe = phi4InInKappa1Re - phi4InInKappa0Re from hdec.1]
      ring
    rw [hsplit]
    calc |((ininExpVal ininKappa1F
            (ininTaylorVec ininKappa1G ininKappa1c (1 / 20) 15)).re -
          phi4InInKappa1Re) -
        ((ininExpVal ininKappa0F
            (ininTaylorVec ininKappa0G ininKappa0c (1 / 20) 15)).re -
          phi4InInKappa0Re)|
        ≤ |(ininExpVal ininKappa1F
              (ininTaylorVec ininKappa1G ininKappa1c (1 / 20) 15)).re -
            phi4InInKappa1Re| +
          |(ininExpVal ininKappa0F
              (ininTaylorVec ininKappa0G ininKappa0c (1 / 20) 15)).re -
            phi4InInKappa0Re| := abs_sub _ _
      _ ≤ 1 / 100000000 + 1 / 100000000 := add_le_add h1.1 h0.1
      _ = 1 / 50000000 := by norm_num
  · have hsplit :
        (ininExpVal ininKappa1F
            (ininTaylorVec ininKappa1G ininKappa1c (1 / 20) 15)).im -
          (ininExpVal ininKappa0F
            (ininTaylorVec ininKappa0G ininKappa0c (1 / 20) 15)).im -
          phi4InInShiftIm =
        ((ininExpVal ininKappa1F
            (ininTaylorVec ininKappa1G ininKappa1c (1 / 20) 15)).im -
          phi4InInKappa1Im) -
        ((ininExpVal ininKappa0F
            (ininTaylorVec ininKappa0G ininKappa0c (1 / 20) 15)).im -
          phi4InInKappa0Im) := by
      rw [show phi4InInShiftIm = phi4InInKappa1Im - phi4InInKappa0Im from hdec.2]
      ring
    rw [hsplit]
    calc |((ininExpVal ininKappa1F
            (ininTaylorVec ininKappa1G ininKappa1c (1 / 20) 15)).im -
          phi4InInKappa1Im) -
        ((ininExpVal ininKappa0F
            (ininTaylorVec ininKappa0G ininKappa0c (1 / 20) 15)).im -
          phi4InInKappa0Im)|
        ≤ |(ininExpVal ininKappa1F
              (ininTaylorVec ininKappa1G ininKappa1c (1 / 20) 15)).im -
            phi4InInKappa1Im| +
          |(ininExpVal ininKappa0F
              (ininTaylorVec ininKappa0G ininKappa0c (1 / 20) 15)).im -
            phi4InInKappa0Im| := abs_sub _ _
      _ ≤ 1 / 100000000 + 1 / 100000000 := add_le_add h1.2 h0.2
      _ = 1 / 50000000 := by norm_num

end BookProof.Phi4.InInLiveMatrix

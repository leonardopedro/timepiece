import BookProof.Qym.ChapterYangMillsGaussHamiltonianClosure

/-!
# The closed Hamiltonian, the charge, and the domains

`BookProof/Qym/ChapterYangMillsGaussHamiltonianClosure.lean` proves that the closed
Hamiltonian `H̄ = hamClosure G` and the closed charge `Ā = (gaussPMap G d Φ).closure`
commute **on the Gauss core**: `Ā (H̄ x) = H̄ (Ā x)` for `x` in `polyGaussCore 99`,
where both closures act as their defining operators.  That is a statement on a set of
vectors lying in both domains.

This module carries it to the domains:

* **`bounded_preserves_closure_domain`** — the unconditional half.  A *bounded* operator
  `S` that maps the core into itself and commutes with `A` there preserves the domain of
  the closure of `A` and commutes with it there.  The proof is the graph argument: core
  points converging to `y` in the graph norm are mapped to core points converging to `S y`
  in the graph norm (continuity of `S`), and the graph of the closure is closed.  This is
  the abstract content of the `DomPreserve` / `StrongCommute` pair of
  `ChapterBrstReducedTransferUnbounded`.
* **`gaussClosure_bounded_preserves`** — its Gauss instance: any bounded operator
  commuting with `𝒢_d` on the core preserves `dom (closure 𝒢_d)` and commutes with the
  closure.  (Parity is one such operator; the earlier parity chapter proves the same
  statement by the same argument, specialised.)
* **`hamClosure_comm_gaussClosure_of_core_seq`** — the unbounded half, carried as far as the
  mathematics goes.  `H̄` is not bounded, so `S xₙ → S y` is *not* available from
  continuity; what replaces it is a core sequence whose **Hamiltonian** graph-norm limits are
  known: `H̄ xₙ → H̄ y` and `H̄ (Ā xₙ) → H̄ (Ā y)` (the second is the graph-norm statement at
  `Ā y`, expressed with the core's own `gaussEndo`).  Under that input the same graph
  argument gives `H̄ y ∈ dom Ā` and `Ā (H̄ y) = H̄ (Ā y)`.

## What is *not* proved, and why

The joint-core hypothesis of the last theorem is a genuine regularity input, not a
restatement: it says the Gauss–polynomial core is dense in `dom Ā` with respect to the
graph norm of `H̄` (twice: for `y` and for `Ā y`).  This is exactly the elliptic-regularity
/ graph-norm domination statement the corpus has recorded as missing since the Friedrichs
chapters, and it is *not* derivable from symmetry and commutation alone: a closed
symmetric operator commuting with a self-adjoint operator on a dense core can fail to have
its domain preserved by the self-adjoint one.  So the module proves the graph argument in
full and names the remaining density statement precisely; it does not pretend that
`dom Ā ⊆ dom H̄` follows from what precedes it in the corpus.

## The literal inclusion is false, and what replaces it

`dom Ā ⊆ dom H̄` is not merely unproved here — it is false for an elliptic `H̄`.  The charge
`𝒢_d = firstOrder (ymGaussVec G d)` is first order along the *linear* field `ymGaussVec`, so a
rough radial function `f = ψ(|x|²)` with `ψ ∈ H¹ \\ H²` is annihilated by `𝒢_d` on smooth
approximants and is therefore in `dom Ā`, while `f ∉ dom H̄` because `dom H̄` is the
(`H²`-type) graph closure of the second-order `ymHamiltonian`.  So no proof of the inclusion
exists, and none should be attempted.

The statement the commutation argument actually consumes is the *graph-norm* one: every
`y ∈ dom Ā` is the limit of Gauss core vectors `xₙ` with `H̄ xₙ` convergent.  That is
exactly the joint-core hypothesis of `hamClosure_comm_gaussClosure_of_core_seq`, and the
lemma `clDom_hamClosure_of_charge_graph_dense` records that this density input *implies* the
inclusion, through `mem_hamClosure_domain_of_core_seq` (the closedness of the Hamiltonian's
graph).  The analytic obligation is therefore neither the inclusion nor its negation, but the
common-core density statement — an elliptic-regularity estimate for `H̄` on the charge's
domain, which remains open.
-/

namespace BookProof.Qym.GaussHamiltonianDomain

open BookProof.Qym.GaussCasimir BookProof.BrstYmCommute BookProof.BookBrstYangMills
open BookProof.YangMillsHermite BookProof.HermiteProductCore BookProof.Qym.GaussSkew
open BookProof.Qym.GaussClosure BookProof.Qym.GaussHamiltonianClosure BookProof.EsaClosure
open BookProof.FarisLavine MvPolynomial
open Filter Topology

noncomputable section

/-! ## The bounded case: no hypothesis beyond commutation on the core -/

set_option maxHeartbeats 800000 in
-- the graph/pair coercions need more than the default budget
/-- **A bounded operator preserving the core and commuting there acts on the closure's
domain.**  If `S` is bounded, maps the domain of `A` into itself, and satisfies
`A (S x) = S (A x)` there, then `S` maps `dom Ā` into `dom Ā` and commutes with `Ā`. -/
theorem bounded_preserves_closure_domain {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (A : E →ₗ.[ℂ] E) (hcl : A.IsClosable) (S : E →L[ℂ] E)
    (hSmap : ∀ x : A.domain, (S (x : E) : E) ∈ A.domain)
    (hScomm : ∀ x : A.domain, A ⟨S (x : E), hSmap x⟩ = S (A x))
    (y : A.closure.domain) :
    ∃ h : (S (y : E) : E) ∈ A.closure.domain,
      A.closure ⟨S (y : E), h⟩ = S (A.closure y) := by
  have hAcl : A.closure.IsClosed := hcl.closure_isClosed
  -- a core sequence converging to `y` in the graph norm
  have hmem : ((y : E), A.closure y) ∈ A.graph.topologicalClosure := by
    rw [hcl.graph_closure_eq_closure_graph]
    exact LinearPMap.mem_graph _ y
  obtain ⟨z, hz, hztend⟩ := mem_closure_iff_seq_limit.1 hmem
  choose x hx1 hx2 using fun n => (LinearPMap.mem_graph_iff _).1 (hz n)
  have hzt : ∀ n, z n = ((x n : E), A (x n)) := fun n => Prod.ext (hx1 n).symm (hx2 n).symm
  have hseq : Tendsto (fun n => ((x n : E), A (x n))) atTop
      (𝓝 ((y : E), A.closure y)) :=
    hztend.congr' (Filter.Eventually.of_forall fun n => hzt n)
  have hxT : Tendsto (fun n => (x n : E)) atTop (𝓝 (y : E)) :=
    (continuous_fst.tendsto ((y : E), A.closure y)).comp hseq
  have hAxT : Tendsto (fun n => A (x n)) atTop (𝓝 (A.closure y)) :=
    (continuous_snd.tendsto ((y : E), A.closure y)).comp hseq
  -- the images are core points, and the graph is closed
  have hST : Tendsto (fun n => (S (x n : E) : E)) atTop (𝓝 (S (y : E))) :=
    S.continuous.continuousAt.tendsto.comp hxT
  have hSAT : Tendsto (fun n => S (A (x n))) atTop (𝓝 (S (A.closure y))) :=
    S.continuous.continuousAt.tendsto.comp hAxT
  have hpair : Tendsto (fun n => ((S (x n : E) : E), S (A (x n)))) atTop
      (𝓝 ((S (y : E)), S (A.closure y))) := by
    have := hST.prodMk hSAT
    rwa [← nhds_prod_eq] at this
  have hmemg : ∀ n, ((S (x n : E) : E), S (A (x n))) ∈ A.closure.graph := by
    intro n
    have hbase := LinearPMap.mem_graph A.closure
      (Submodule.inclusion (LinearPMap.le_closure A).1
        ⟨(S (x n : E) : E), hSmap (x n)⟩)
    have hval : A.closure (Submodule.inclusion (LinearPMap.le_closure A).1
        ⟨(S (x n : E) : E), hSmap (x n)⟩)
        = A ⟨(S (x n : E) : E), hSmap (x n)⟩ :=
      (LinearPMap.apply_comp_inclusion (LinearPMap.le_closure A) _).symm
    rw [hval, hScomm (x n)] at hbase
    exact hbase
  have hlim := hAcl.isSeqClosed hmemg hpair
  obtain ⟨w, hw1, hw2⟩ := (LinearPMap.mem_graph_iff _).1 hlim
  have hy : (S (y : E) : E) ∈ A.closure.domain := by simpa [hw1] using w.2
  refine ⟨hy, ?_⟩
  have hweq : (⟨S (y : E), hy⟩ : A.closure.domain) = w := Subtype.ext hw1.symm
  rw [hweq]
  exact hw2

/-! ## The Gauss instance of the bounded case -/

variable {D : Submodule ℂ (L2d 99)}

/-- **Any bounded operator commuting with `𝒢_d` on the core preserves the charge's
domain and commutes with its closure.**  This is `DomPreserve` / `StrongCommute` for the
closed charge and a bounded symmetry, with no further hypothesis. -/
theorem gaussClosure_bounded_preserves (G : GaugeAlgebra 8) (d : Fin 8)
    (S : L2d 99 →L[ℂ] L2d 99)
    (hSmap : ∀ x : (gaussPMap G d (coreRepPoly 99)).domain,
      (S (x : L2d 99) : L2d 99) ∈ (gaussPMap G d (coreRepPoly 99)).domain)
    (hScomm : ∀ x : (gaussPMap G d (coreRepPoly 99)).domain,
      (gaussPMap G d (coreRepPoly 99)) ⟨S (x : L2d 99), hSmap x⟩
        = S ((gaussPMap G d (coreRepPoly 99)) x))
    (y : (gaussPMap G d (coreRepPoly 99)).closure.domain) :
    ∃ h : (S (y : L2d 99) : L2d 99) ∈ (gaussPMap G d (coreRepPoly 99)).closure.domain,
      (gaussPMap G d (coreRepPoly 99)).closure ⟨S (y : L2d 99), h⟩
        = S ((gaussPMap G d (coreRepPoly 99)).closure y) :=
  bounded_preserves_closure_domain (gaussPMap G d (coreRepPoly 99))
    (gaussPMap_polyGaussCore_isClosable G d) S hSmap hScomm y

/-! ## The reduction: a common core is exactly what the inclusion needs

The literal inclusion `dom Ā ⊆ dom H̄` is not the statement the corpus can prove, and it is
not even true for an elliptic Hamiltonian: the charge `𝒢_d` is a first-order operator along
the linear field `ymGaussVec`, so a rough function constant along that flow lies in `dom Ā`
with `Ā = 0` while failing to lie in the (`H²`-type) domain of `H̄`.  What the commutation
argument actually needs is the *graph-norm* statement: every `y ∈ dom Ā` is the limit of Gauss
core vectors `xₙ` whose Hamiltonian images converge.  The lemma below is the half of that
reduction which is pure closedness: once such a core sequence exists, `y ∈ dom H̄` and the
Hamiltonian value is the limit. -/

set_option maxHeartbeats 800000 in
-- the `clGraph`/`clDom` projections need more than the default budget
/-- **A Gauss core sequence converging in the Hamiltonian's graph norm lands in `dom H̄`.**
If `xₙ → y` and `H̄ xₙ → z`, then `y` is in the domain of the closed Hamiltonian and
`H̄ y = z`.  This is the graph closure of `T = ymHamiltonian` being closed; it converts the
graph-norm density input into the domain inclusion, leaving the density itself as the only
analytic obligation. -/
theorem mem_hamClosure_domain_of_core_seq (G : GaugeAlgebra 8) {x : ℕ → PolyCore}
    {y z : L2d 99}
    (hx : Tendsto (fun n => ((x n : PolyCore) : L2d 99)) atTop (𝓝 y))
    (hz : Tendsto (fun n => hamClosure G ⟨((x n : PolyCore) : L2d 99),
      coe_mem_clDom _ (x n)⟩) atTop (𝓝 z)) :
    ∃ hyH : y ∈ clDom (ymHamiltonian (coreRepPoly 99) G.f),
      hamClosure G ⟨y, hyH⟩ = z := by
  have hmem : ∀ n, (((x n : PolyCore) : L2d 99),
      hamClosure G ⟨((x n : PolyCore) : L2d 99), coe_mem_clDom _ (x n)⟩)
      ∈ clGraph (ymHamiltonian (coreRepPoly 99) G.f) := by
    intro n
    simpa only [hamClosure_apply_core G (x n)] using
      (mem_clGraph_of_mem_opGraph
        (mem_opGraph (ymHamiltonian (coreRepPoly 99) G.f) (x n)))
  have hpair : Tendsto (fun n => (((x n : PolyCore) : L2d 99),
      hamClosure G ⟨((x n : PolyCore) : L2d 99), coe_mem_clDom _ (x n)⟩)) atTop
      (𝓝 (y, z)) := by
    have := hx.prodMk hz
    rwa [← nhds_prod_eq] at this
  have hcl := (clGraph_isClosed (ymHamiltonian (coreRepPoly 99) G.f)).isSeqClosed hmem hpair
  refine ⟨mem_clDom_iff.2 ⟨z, hcl⟩, ?_⟩
  exact clFun_unique (polyGaussCore_dense (d := 99)) (ymHamiltonian_symmetricOn _ _) hcl

set_option maxHeartbeats 800000 in
-- unfolding the density input through the two closures needs a larger budget
/-- **The graph-norm density input gives `dom Ā ⊆ dom H̄`.**  If every charge-domain vector
is approximated by a Gauss core sequence whose Hamiltonian images are Cauchy, then the
charge's domain is contained in the Hamiltonian's.  This is the sharp logical form of the
missing elliptic-regularity estimate: no further information about `𝒢_d` is used. -/
theorem clDom_hamClosure_of_charge_graph_dense (G : GaugeAlgebra 8) (d : Fin 8)
    (hdense : ∀ y ∈ (gaussPMap G d (coreRepPoly 99)).closure.domain,
      ∃ x : ℕ → PolyCore,
        Tendsto (fun n => ((x n : PolyCore) : L2d 99)) atTop (𝓝 y) ∧
        CauchySeq (fun n => hamClosure G ⟨((x n : PolyCore) : L2d 99),
          coe_mem_clDom _ (x n)⟩)) :
    (gaussPMap G d (coreRepPoly 99)).closure.domain
      ≤ clDom (ymHamiltonian (coreRepPoly 99) G.f) := by
  intro y hy
  obtain ⟨x, hx, hc⟩ := hdense y hy
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  exact (mem_hamClosure_domain_of_core_seq G hx hz).1

/-! ## The graph-norm estimate on the core

`clDom_hamClosure_of_charge_graph_dense` leaves a statement quantified over all of `dom Ā`.
On the polynomial Gauss core both operators are explicit endomorphisms — `hamEndo` for the
Hamiltonian and `gaussEndo` for the charge — so the estimate can be stated, and in principle
checked, on the core alone: `‖H x‖ ≤ C (‖x‖ + ‖𝒢_d x‖)` for core vectors `x`.  The section
proves that this *core* inequality is enough.  Along any sequence of core vectors converging
in the charge's graph norm the Hamiltonian images are then Cauchy, because the inequality
controls their differences by the differences of the two convergent sequences.  Feeding that
into `clDom_hamClosure_of_charge_graph_dense` gives the domain inclusion.

So the analytic obligation is a two-term norm inequality between two operators whose action
on the core is a finite polynomial computation — not a statement about the domains. -/

/-- **The graph-norm estimate on the Gauss core**, with constant `C > 0`:
`‖H x‖ ≤ C (‖x‖ + ‖𝒢_d x‖)` for every core vector, where the charge acts through its core
endomorphism.  This is the elliptic-regularity input the common-core argument consumes,
stated only on the core. -/
def CoreChargeControlsHam (G : GaugeAlgebra 8) (d : Fin 8) (C : ℝ) : Prop :=
  0 < C ∧ ∀ x : PolyCore,
    ‖ymHamiltonian (coreRepPoly 99) G.f x‖
      ≤ C * (‖((x : PolyCore) : L2d 99)‖
        + ‖((gaussEndo G d x : PolyCore) : L2d 99)‖)

/-- The charge value of a core vector, read through the core endomorphism. -/
theorem gaussPMap_core_apply (G : GaugeAlgebra 8) (d : Fin 8) (x : PolyCore) :
    (gaussPMap G d (coreRepPoly 99)) ⟨((x : PolyCore) : L2d 99), x.2⟩
      = ((gaussEndo G d x : PolyCore) : L2d 99) := rfl

set_option maxHeartbeats 800000 in
-- the `clGraph`/`clDom` coercions need more than the default budget
/-- **A charge graph-norm sequence has Cauchy Hamiltonian images.**  If core vectors `xₙ`
converge, together with their charge values, then `H xₙ` is Cauchy: the core estimate bounds
`‖H xₘ − H xₙ‖` by `C (‖xₘ − xₙ‖ + ‖𝒢_d xₘ − 𝒢_d xₙ‖)` (both operators are linear on the core). -/
theorem cauchySeq_ham_of_core_sequences (G : GaugeAlgebra 8) (d : Fin 8) {C : ℝ}
    (hC : CoreChargeControlsHam G d C) {x : ℕ → PolyCore} {y z : L2d 99}
    (hx : Tendsto (fun n => ((x n : PolyCore) : L2d 99)) atTop (𝓝 y))
    (hA : Tendsto (fun n => ((gaussEndo G d (x n) : PolyCore) : L2d 99)) atTop (𝓝 z)) :
    CauchySeq (fun n => ymHamiltonian (coreRepPoly 99) G.f (x n)) := by
  obtain ⟨hCpos, hbound⟩ := hC
  refine Metric.cauchySeq_iff.2 fun ε hε => ?_
  have hδ : 0 < ε / (8 * C) := by positivity
  obtain ⟨Nx, hNx⟩ := Metric.cauchySeq_iff.1 hx.cauchySeq (ε / (8 * C)) hδ
  obtain ⟨NA, hNA⟩ := Metric.cauchySeq_iff.1 hA.cauchySeq (ε / (8 * C)) hδ
  refine ⟨max Nx NA, fun m hm n hn => ?_⟩
  have hmx := hNx m (le_of_max_le_left hm) n (le_of_max_le_left hn)
  have hmA := hNA m (le_of_max_le_right hm) n (le_of_max_le_right hn)
  have hsub : ((x m - x n : PolyCore) : L2d 99)
      = ((x m : PolyCore) : L2d 99) - ((x n : PolyCore) : L2d 99) := Submodule.coe_sub ..
  have hAsub : ((gaussEndo G d (x m - x n) : PolyCore) : L2d 99)
      = ((gaussEndo G d (x m) : PolyCore) : L2d 99)
        - ((gaussEndo G d (x n) : PolyCore) : L2d 99) := by
    rw [map_sub, Submodule.coe_sub]
  have hlin : ymHamiltonian (coreRepPoly 99) G.f (x m)
      - ymHamiltonian (coreRepPoly 99) G.f (x n)
      = ymHamiltonian (coreRepPoly 99) G.f (x m - x n) := (map_sub _ _ _).symm
  have hbound' := hbound (x m - x n)
  rw [hsub, hAsub] at hbound'
  rw [dist_eq_norm, hlin]
  simp only [dist_eq_norm] at hmx hmA
  have hval : C * (2 * (ε / (8 * C)) + 2 * (ε / (8 * C))) = ε / 2 := by
    field_simp
    norm_num
  nlinarith [hbound', hmx, hmA, hCpos, hval, hε]

set_option maxHeartbeats 800000 in
-- the `clGraph`/`clDom` coercions need more than the default budget
/-- **Every charge-domain vector has a core sequence whose charge values converge.**  This is
`polyGaussCore_dense` unpacked through the closedness of the charge's graph: the graph of the
closure is the closure of the core's graph. -/
theorem exists_core_seq_of_mem_charge_closure (G : GaugeAlgebra 8) (d : Fin 8)
    (y : (gaussPMap G d (coreRepPoly 99)).closure.domain) :
    ∃ x : ℕ → PolyCore,
      Tendsto (fun n => ((x n : PolyCore) : L2d 99)) atTop (𝓝 (y : L2d 99)) ∧
      Tendsto (fun n => ((gaussEndo G d (x n) : PolyCore) : L2d 99)) atTop
        (𝓝 ((gaussPMap G d (coreRepPoly 99)).closure y)) := by
  have hmem : ((y : L2d 99), (gaussPMap G d (coreRepPoly 99)).closure y)
      ∈ (gaussPMap G d (coreRepPoly 99)).graph.topologicalClosure := by
    rw [(gaussPMap_polyGaussCore_isClosable G d).graph_closure_eq_closure_graph]
    exact LinearPMap.mem_graph _ y
  obtain ⟨z, hz, hztend⟩ := mem_closure_iff_seq_limit.1 hmem
  choose x hx1 hx2 using fun n => (LinearPMap.mem_graph_iff _).1 (hz n)
  have hzt : ∀ n, z n = (((x n : PolyCore) : L2d 99),
      (gaussPMap G d (coreRepPoly 99)) ⟨((x n : PolyCore) : L2d 99), (x n).2⟩) :=
    fun n => Prod.ext (hx1 n).symm (hx2 n).symm
  have hseq : Tendsto (fun n => (((x n : PolyCore) : L2d 99),
      (gaussPMap G d (coreRepPoly 99)) ⟨((x n : PolyCore) : L2d 99), (x n).2⟩)) atTop
      (𝓝 ((y : L2d 99), (gaussPMap G d (coreRepPoly 99)).closure y)) :=
    hztend.congr' (Filter.Eventually.of_forall fun n => hzt n)
  refine ⟨x, (continuous_fst.tendsto _).comp hseq, ?_⟩
  have hsecond : Tendsto (fun n => (gaussPMap G d (coreRepPoly 99))
      ⟨((x n : PolyCore) : L2d 99), (x n).2⟩) atTop
      (𝓝 ((gaussPMap G d (coreRepPoly 99)).closure y)) :=
    (continuous_snd.tendsto _).comp hseq
  exact hsecond.congr' (Filter.Eventually.of_forall fun n => gaussPMap_core_apply G d (x n))

/-- **The core estimate gives the common-core density input.**  Every charge-domain vector is
approximated by core vectors in the charge graph norm, and the core estimate makes their
Hamiltonian images Cauchy. -/
theorem hdense_of_core_estimate (G : GaugeAlgebra 8) (d : Fin 8) {C : ℝ}
    (hC : CoreChargeControlsHam G d C) :
    ∀ y ∈ (gaussPMap G d (coreRepPoly 99)).closure.domain,
      ∃ x : ℕ → PolyCore,
        Tendsto (fun n => ((x n : PolyCore) : L2d 99)) atTop (𝓝 y) ∧
        CauchySeq (fun n => hamClosure G ⟨((x n : PolyCore) : L2d 99),
          coe_mem_clDom _ (x n)⟩) := by
  intro y hy
  obtain ⟨x, hx, hA⟩ := exists_core_seq_of_mem_charge_closure G d ⟨y, hy⟩
  refine ⟨x, hx, ?_⟩
  simpa only [hamClosure_apply_core] using cauchySeq_ham_of_core_sequences G d hC hx hA

/-- **The graph-norm estimate on the core puts the charge's domain inside the Hamiltonian's.**
This is the estimate the request asks for, in the form the commutation argument consumes: the
core inequality alone yields `dom Ā ⊆ dom H̄`, with no further domain-theoretic input. -/
theorem clDom_hamClosure_of_core_estimate (G : GaugeAlgebra 8) (d : Fin 8) {C : ℝ}
    (hC : CoreChargeControlsHam G d C) :
    (gaussPMap G d (coreRepPoly 99)).closure.domain
      ≤ clDom (ymHamiltonian (coreRepPoly 99) G.f) :=
  clDom_hamClosure_of_charge_graph_dense G d (hdense_of_core_estimate G d hC)

/-! ## The other direction: the charge is dominated by the Hamiltonian

`CoreChargeControlsHam` cannot hold for the Yang–Mills core.  `ymHamPoly` is
`½ Σ_m π_m² + ½ Σ_m B_m²` — second order in the momenta, with a quartic magnetic potential —
while `𝒢_d` is the first-order derivation along the linear field `ymGaussVec`.  On polynomial
Gauss core vectors of degree `N` the Hamiltonian action grows like `N²` and the charge action
like `N`, so no constant `C` bounds `‖H x‖` by `‖x‖ + ‖𝒢_d x‖`; the earlier estimate fails along
high-degree core vectors.  This is the operator-order form of the fact, recorded in
§2026-11-27c, that the literal inclusion `dom Ā ⊆ dom H̄` is false.

What elliptic regularity was expected to supply is the *reverse* domination: the first-order
charge controlled by the second-order Hamiltonian, `‖𝒢_d x‖ ≤ C (‖H x‖ + ‖x‖)`.  That named
lower bound is `HamControlsChargeOnCore` below, and it would yield the reverse inclusion
`dom H̄ ⊆ dom Ā`.  **It is in fact false on this `99`-coordinate jet core:**
`not_hamControlsChargeOnCore` in `ChapterYangMillsGaussDominationBoundary` refutes it with
the `idxD 0 0 1` power family for non-abelian `f 0 1 2 = 1` (the same family as
`not_monomialDomination`).  The Stone-flow route therefore has to run through the
invariance of the core under both endomorphisms (they are `Module.End ℂ PolyCore`, so
invariance is by construction), not through a domain inclusion. -/

/-- **The elliptic domination of the charge by the Hamiltonian, on the core**:
`‖𝒢_d x‖ ≤ C (‖H x‖ + ‖x‖)`.  First order against second order, which is the direction the
Yang–Mills operator satisfies; this is the named lower bound the domain argument reduces to. -/
def HamControlsChargeOnCore (G : GaugeAlgebra 8) (d : Fin 8) (C : ℝ) : Prop :=
  0 < C ∧ ∀ x : PolyCore,
    ‖((gaussEndo G d x : PolyCore) : L2d 99)‖
      ≤ C * (‖ymHamiltonian (coreRepPoly 99) G.f x‖ + ‖((x : PolyCore) : L2d 99)‖)

set_option maxHeartbeats 800000 in
-- the `clGraph`/`clDom` coercions need more than the default budget
/-- **A Hamiltonian graph-norm sequence has Cauchy charge images.**  Under the elliptic
domination, `‖𝒢_d xₘ − 𝒢_d xₙ‖ ≤ C (‖H xₘ − H xₙ‖ + ‖xₘ − xₙ‖)`, and both terms are small
along a Hamiltonian graph-norm convergent sequence. -/
theorem cauchySeq_charge_of_ham_sequences (G : GaugeAlgebra 8) (d : Fin 8) {C : ℝ}
    (hC : HamControlsChargeOnCore G d C) {x : ℕ → PolyCore} {y z : L2d 99}
    (hx : Tendsto (fun n => ((x n : PolyCore) : L2d 99)) atTop (𝓝 y))
    (hH : Tendsto (fun n => ymHamiltonian (coreRepPoly 99) G.f (x n)) atTop (𝓝 z)) :
    CauchySeq (fun n => ((gaussEndo G d (x n) : PolyCore) : L2d 99)) := by
  obtain ⟨hCpos, hbound⟩ := hC
  refine Metric.cauchySeq_iff.2 fun ε hε => ?_
  have hδ : 0 < ε / (8 * C) := by positivity
  obtain ⟨Nx, hNx⟩ := Metric.cauchySeq_iff.1 hx.cauchySeq (ε / (8 * C)) hδ
  obtain ⟨NH, hNH⟩ := Metric.cauchySeq_iff.1 hH.cauchySeq (ε / (8 * C)) hδ
  refine ⟨max Nx NH, fun m hm n hn => ?_⟩
  have hmx := hNx m (le_of_max_le_left hm) n (le_of_max_le_left hn)
  have hmH := hNH m (le_of_max_le_right hm) n (le_of_max_le_right hn)
  have hAsub : ((gaussEndo G d (x m - x n) : PolyCore) : L2d 99)
      = ((gaussEndo G d (x m) : PolyCore) : L2d 99)
        - ((gaussEndo G d (x n) : PolyCore) : L2d 99) := by
    rw [map_sub, Submodule.coe_sub]
  have hHsub : ymHamiltonian (coreRepPoly 99) G.f (x m - x n)
      = ymHamiltonian (coreRepPoly 99) G.f (x m)
        - ymHamiltonian (coreRepPoly 99) G.f (x n) := map_sub _ _ _
  have hbound' := hbound (x m - x n)
  rw [hAsub, hHsub, Submodule.coe_sub] at hbound'
  rw [dist_eq_norm]
  simp only [dist_eq_norm] at hmx hmH
  have hmxC : C * ‖((x m : PolyCore) : L2d 99) - ((x n : PolyCore) : L2d 99)‖ < ε / 8 := by
    have h := mul_lt_mul_of_pos_left hmx hCpos
    calc C * ‖((x m : PolyCore) : L2d 99) - ((x n : PolyCore) : L2d 99)‖
        < C * (ε / (8 * C)) := h
      _ = ε / 8 := by field_simp
  have hHC : C * ‖ymHamiltonian (coreRepPoly 99) G.f (x m)
      - ymHamiltonian (coreRepPoly 99) G.f (x n)‖ < ε / 8 := by
    have h := mul_lt_mul_of_pos_left hmH hCpos
    calc C * ‖ymHamiltonian (coreRepPoly 99) G.f (x m)
          - ymHamiltonian (coreRepPoly 99) G.f (x n)‖ < C * (ε / (8 * C)) := h
      _ = ε / 8 := by field_simp
  nlinarith [hbound', hmxC, hHC, hε]

set_option maxHeartbeats 800000 in
-- the `clGraph`/`opGraph` coercions need more than the default budget
/-- **Every Hamiltonian-domain vector has a core sequence converging in the Hamiltonian's graph
norm.**  This is `polyGaussCore_dense` unpacked through the closed graph of `H`: the closure's
graph is the closure of the core's graph, so its points are limits of core graph points. -/
theorem exists_core_seq_of_mem_ham_closure (G : GaugeAlgebra 8)
    (y : clDom (ymHamiltonian (coreRepPoly 99) G.f)) :
    ∃ x : ℕ → PolyCore,
      Tendsto (fun n => ((x n : PolyCore) : L2d 99)) atTop (𝓝 (y : L2d 99)) ∧
      Tendsto (fun n => ymHamiltonian (coreRepPoly 99) G.f (x n)) atTop (𝓝 (hamClosure G y)) := by
  have hmem : ((y : L2d 99), hamClosure G y) ∈
      (opGraph (ymHamiltonian (coreRepPoly 99) G.f)).topologicalClosure := by
    have h := clFun_spec (ymHamiltonian (coreRepPoly 99) G.f) y
    simpa only [clGraph, hamClosure, clExt_apply] using h
  obtain ⟨z, hz, hztend⟩ := mem_closure_iff_seq_limit.1 hmem
  have hz' : ∀ n, ∃ v : PolyCore, (((v : PolyCore) : L2d 99),
      ymHamiltonian (coreRepPoly 99) G.f v) = z n := by
    intro n
    simpa only [opGraph, LinearMap.mem_range] using hz n
  choose x hx using hz'
  have hseq : Tendsto (fun n => ((((x n : PolyCore) : L2d 99),
      ymHamiltonian (coreRepPoly 99) G.f (x n)))) atTop
      (𝓝 ((y : L2d 99), hamClosure G y)) :=
    hztend.congr' (Filter.Eventually.of_forall fun n => (hx n).symm)
  exact ⟨x, (continuous_fst.tendsto _).comp hseq, (continuous_snd.tendsto _).comp hseq⟩

set_option maxHeartbeats 800000 in
-- the `clGraph`/`clDom` coercions need more than the default budget
/-- **The elliptic domination gives the reverse inclusion `dom H̄ ⊆ dom Ā`.**  A vector in the
Hamiltonian's domain is approximated by core vectors in the Hamiltonian graph norm; the
domination makes their charge images Cauchy, and the charge's closed graph places the limit in
the charge's domain.  This is the inclusion the estimate actually implies — the reverse of the
one recorded as false. -/
theorem clDom_charge_of_ham_estimate (G : GaugeAlgebra 8) (d : Fin 8) {C : ℝ}
    (hC : HamControlsChargeOnCore G d C) :
    clDom (ymHamiltonian (coreRepPoly 99) G.f)
      ≤ (gaussPMap G d (coreRepPoly 99)).closure.domain := by
  intro y hy
  obtain ⟨x, hx, hH⟩ := exists_core_seq_of_mem_ham_closure G ⟨y, hy⟩
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_charge_of_ham_sequences G d hC hx hH)
  have hAcl : (gaussPMap G d (coreRepPoly 99)).closure.IsClosed :=
    gaussPMap_closure_isClosed G d (coreRepPoly 99) polyGaussCore_dense
  have hmemg : ∀ n, (((x n : PolyCore) : L2d 99),
      (gaussPMap G d (coreRepPoly 99)) ⟨((x n : PolyCore) : L2d 99), (x n).2⟩)
      ∈ (gaussPMap G d (coreRepPoly 99)).closure.graph := by
    intro n
    have hbase := LinearPMap.mem_graph (gaussPMap G d (coreRepPoly 99)).closure
      (Submodule.inclusion (LinearPMap.le_closure (gaussPMap G d (coreRepPoly 99))).1
        ⟨((x n : PolyCore) : L2d 99), (x n).2⟩)
    rwa [gaussPMap_closure_apply_core G d (coreRepPoly 99) (x n)] at hbase
  have hpair : Tendsto (fun n => (((x n : PolyCore) : L2d 99),
      (gaussPMap G d (coreRepPoly 99)) ⟨((x n : PolyCore) : L2d 99), (x n).2⟩)) atTop
      (𝓝 ((y : L2d 99), w)) := by
    have hsecond : Tendsto (fun n => (gaussPMap G d (coreRepPoly 99))
        ⟨((x n : PolyCore) : L2d 99), (x n).2⟩) atTop (𝓝 w) :=
      hw.congr' (Filter.Eventually.of_forall fun n => gaussPMap_core_apply G d (x n))
    have := hx.prodMk hsecond
    rwa [← nhds_prod_eq] at this
  obtain ⟨x', hx', -⟩ := (LinearPMap.mem_graph_iff _).1 (hAcl.isSeqClosed hmemg hpair)
  simpa [hx'] using x'.2

/-! ## Reducing the elliptic domination to monomial blocks

`HamControlsChargeOnCore` is the domination of a first-order operator by a second-order one.
The estimate splits into two parts, and the split is made here.

* **The momentum half is proved.**  `ymHamiltonian_quadForm` writes the Hamiltonian's form as
  `½ Σ_m ‖π_m x‖² + ½ Σ_m ‖B_m x‖²`, so each of the `24` momentum operators satisfies
  `‖π_m x‖² ≤ 2 ⟪x, H x⟫` (`momentum_normSq_le_ham_quadForm`), and with
  `⟪x, H x⟫ ≤ ‖x‖ ‖H x‖` (`ham_quadForm_le`) the square-root-free AM–GM bound
  `‖π_m x‖ ≤ ‖H x‖ + ‖x‖` follows (`momentum_norm_le_ham_add`).  Constant `1` per component.
* **The monomial half is named.**  `ymGaussDer_apply` writes the charge as `Σ_i v_i ∂_i` with
  `v_i = ymGaussVec G d i`, a *linear* polynomial.  `gaussEndo_eq_sum_monomial` transports that
  sum to the core as the sum of the `99` mixed monomials `v_i ∂_i`, so the estimate follows
  from one bound per coordinate direction, `MonomialDomination` — this is the per-monomial form
  of the open input (`hamControlsChargeOnCore_of_monomial_domination`).

**What the reduction does and does not settle.**  Two gaps remain between the momentum half and
the monomial blocks, and neither is closed here.

* Only `24` of the `99` directions carry a momentum in `H`: `piOps` is indexed by `Fin 24`, the
electric-field directions `idxA j b`, while the charge differentiates in all `99` coordinates.
  The `75` remaining directions (the `idxD` block) have no kinetic term at all.  What controls
them is the magnetic term: `magPoly` is linear in `X (idxD …)`, so `‖B_m x‖² ≤ 2 ⟪x, H x⟫`
  bounds a *combination* of those coordinates, not a single coordinate.
* Even in an `idxA` direction the momentum `π_m = −i (∂_m − ½ X_m)` is not the derivation
  `∂_m` that the charge uses: they differ by the linear multiplication `½ X_m`, so
  `momentum_norm_le_ham_add` does not bound `∂_m` by itself; it bounds `∂_m − ½ X_m`.

So `MonomialDomination` is not a consequence of the momentum bound alone; it is a genuinely
separate interpolation inequality, one per coordinate direction.
-/

/-- **Each momentum component is dominated by the Hamiltonian's quadratic form**:
`‖π_m x‖² ≤ 2 ⟪x, H x⟫`.  Both halves of `H` are sums of squares, so any single one of them is
bounded by the total. -/
theorem momentum_normSq_le_ham_quadForm (G : GaugeAlgebra 8) (m : Fin 24) (x : PolyCore) :
    ‖((piOps (coreRepPoly 99) m x : PolyCore) : L2d 99)‖ ^ 2
      ≤ 2 * quadForm (ymHamiltonian (coreRepPoly 99) G.f) x := by
  have hq := ymHamiltonian_quadForm (coreRepPoly 99) G.f x
  have hsingle : ‖((piOps (coreRepPoly 99) m x : PolyCore) : L2d 99)‖ ^ 2
      ≤ ∑ i : Fin 24, ‖((piOps (coreRepPoly 99) i x : PolyCore) : L2d 99)‖ ^ 2 :=
    Finset.single_le_sum
      (f := fun i => ‖((piOps (coreRepPoly 99) i x : PolyCore) : L2d 99)‖ ^ 2)
      (fun i _ => by positivity) (Finset.mem_univ m)
  have hB : (0 : ℝ) ≤ ∑ a : Fin 24,
      ‖((magOps (coreRepPoly 99) G.f a x : PolyCore) : L2d 99)‖ ^ 2 :=
    Finset.sum_nonneg fun a _ => by positivity
  rw [hq]
  linarith

/-- **The Hamiltonian's quadratic form is bounded by `‖x‖ ‖H x‖`.**  The form is real (the
operator is symmetric) and nonnegative (`ymHamiltonian_quadForm_nonneg`), so it equals the
absolute value of the inner product `⟪x, H x⟫`, which Cauchy–Schwarz bounds. -/
theorem ham_quadForm_le (G : GaugeAlgebra 8) (x : PolyCore) :
    quadForm (ymHamiltonian (coreRepPoly 99) G.f) x
      ≤ ‖((x : PolyCore) : L2d 99)‖ * ‖ymHamiltonian (coreRepPoly 99) G.f x‖ := by
  have hsym := ymHamiltonian_symmetricOn (coreRepPoly 99) G.f
  have hnonneg := ymHamiltonian_quadForm_nonneg (coreRepPoly 99) G.f x
  set z : ℂ := inner ℂ ((x : PolyCore) : L2d 99) (ymHamiltonian (coreRepPoly 99) G.f x)
    with hz
  have him : z.im = 0 := by
    have hconj : (starRingEnd ℂ) z = z := by
      rw [hz, inner_conj_symm]
      exact hsym x x
    exact (Complex.conj_eq_iff_im).1 hconj
  have hre : quadForm (ymHamiltonian (coreRepPoly 99) G.f) x = z.re := rfl
  have hnorm : ‖z‖ = z.re := by
    have hzeq : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [him])
    have hpos : 0 ≤ z.re := by rw [← hre]; exact hnonneg
    rw [hzeq]
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
  rw [hre, ← hnorm]
  exact norm_inner_le_norm _ _

/-- **The Hamiltonian dominates each momentum component with constant `1`**:
`‖π_m x‖ ≤ ‖H x‖ + ‖x‖` on the core.  From `‖π_m x‖² ≤ 2 ⟪x, H x⟫ ≤ 2 ‖H x‖ ‖x‖`, take
square roots and use `2 a b ≤ (a + b)²`. -/
theorem momentum_norm_le_ham_add (G : GaugeAlgebra 8) (m : Fin 24) (x : PolyCore) :
    ‖((piOps (coreRepPoly 99) m x : PolyCore) : L2d 99)‖
      ≤ ‖ymHamiltonian (coreRepPoly 99) G.f x‖ + ‖((x : PolyCore) : L2d 99)‖ := by
  have hsq := momentum_normSq_le_ham_quadForm G m x
  have hq := ham_quadForm_le G x
  have hprod : ‖((piOps (coreRepPoly 99) m x : PolyCore) : L2d 99)‖ ^ 2
      ≤ 2 * (‖ymHamiltonian (coreRepPoly 99) G.f x‖ * ‖((x : PolyCore) : L2d 99)‖) := by
    nlinarith
  have hsqrt : ‖((piOps (coreRepPoly 99) m x : PolyCore) : L2d 99)‖
      ≤ Real.sqrt (2 * (‖ymHamiltonian (coreRepPoly 99) G.f x‖
        * ‖((x : PolyCore) : L2d 99)‖)) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hprod
  refine hsqrt.trans ?_
  have hgm : 2 * (‖ymHamiltonian (coreRepPoly 99) G.f x‖ * ‖((x : PolyCore) : L2d 99)‖)
      ≤ (‖ymHamiltonian (coreRepPoly 99) G.f x‖ + ‖((x : PolyCore) : L2d 99)‖) ^ 2 := by
    nlinarith [sq_nonneg (‖ymHamiltonian (coreRepPoly 99) G.f x‖
      - ‖((x : PolyCore) : L2d 99)‖)]
  have hmono := Real.sqrt_le_sqrt hgm
  rwa [Real.sqrt_sq (by positivity)] at hmono

/-- The **mixed monomial block** `v_i ∂_i` on the core: multiplication by the Gauss coefficient
`ymGaussVec G d i`, followed by the derivative in the same coordinate direction.  The charge is
the sum of these `99` operators (`gaussEndo_eq_sum_monomial`). -/
def monomialBlock (G : GaugeAlgebra 8) (d : Fin 8) (i : Fin 99) :
    PolyCore →ₗ[ℂ] PolyCore :=
  ((coreRepPoly 99).op (mulOp (ymGaussVec G d i))).comp
    ((coreRepPoly 99).op ((pderiv i).toLinearMap))

/-- **The per-monomial domination the elliptic estimate reduces to.**  For every one of the
`99` coordinate directions the mixed monomial block `v_i ∂_i` is dominated by the Hamiltonian on
the core.  `gaussEndo_eq_sum_monomial` writes the charge as the sum of these `99` operators, so
this predicate is exactly what remains to be proved. -/
def MonomialDomination (G : GaugeAlgebra 8) (d : Fin 8) (C : ℝ) : Prop :=
  0 < C ∧ ∀ (i : Fin 99) (x : PolyCore),
    ‖((monomialBlock G d i x : PolyCore) : L2d 99)‖
      ≤ C * (‖ymHamiltonian (coreRepPoly 99) G.f x‖ + ‖((x : PolyCore) : L2d 99)‖)

set_option maxHeartbeats 800000 in
-- the `CoreRep` transport and the `Fin 99` sum need more than the default budget
/-- **The charge's core action is the sum of the `99` mixed monomials `v_i ∂_i`.**  This is
`ymGaussDer_apply` transported along the core representation: the derivation is
`Σ_i ymGaussVec G d i · ∂_i` on polynomials, and `CoreRep.coe_op` reads the transported
equation in `L²`. -/
theorem gaussEndo_eq_sum_monomial (G : GaugeAlgebra 8) (d : Fin 8) (x : PolyCore) :
    ((gaussEndo G d x : PolyCore) : L2d 99)
      = ∑ i : Fin 99, ((monomialBlock G d i x : PolyCore) : L2d 99) := by
  set Φ := coreRepPoly (d := 99) with hΦ
  set p := Φ.equiv.symm x with hp
  have hterm : ∀ i : Fin 99,
      ((monomialBlock G d i x : PolyCore) : L2d 99)
        = pgLp (ymGaussVec G d i * pderiv i p) := by
    intro i
    have hopi : Φ.equiv (pderiv i p) = Φ.op ((pderiv i).toLinearMap) x := by
      rw [CoreRep.op_apply, hp]
      rfl
    have hinv : Φ.equiv.symm (Φ.op ((pderiv i).toLinearMap) x) = pderiv i p := by
      rw [← hopi, LinearEquiv.symm_apply_apply]
    rw [monomialBlock, LinearMap.comp_apply, CoreRep.coe_op, hinv, mulOp_apply]
  calc ((gaussEndo G d x : PolyCore) : L2d 99)
      = pgLp (ymGaussPoly G d p) := CoreRep.coe_op Φ (ymGaussPoly G d) x
    _ = pgLp (∑ i : Fin 99, ymGaussVec G d i * pderiv i p) := by
      rw [ymGaussPoly]
      exact congrArg pgLp (ymGaussDer_apply G d p)
    _ = ∑ i : Fin 99, pgLp (ymGaussVec G d i * pderiv i p) := by
      rw [← pgMap_apply]
      exact map_sum (pgMap (d := 99)).toAddMonoidHom
        (fun i : Fin 99 => ymGaussVec G d i * pderiv i p) Finset.univ
    _ = ∑ i : Fin 99, ((monomialBlock G d i x : PolyCore) : L2d 99) :=
      Finset.sum_congr rfl fun i _ => (hterm i).symm

set_option maxHeartbeats 800000 in
-- the `Fin 99` sum and the `L²` coercions need more than the default budget
/-- **The per-monomial domination implies the elliptic domination.**  The charge is the sum of
the `99` monomial blocks, so the triangle inequality and the per-block bound give
`‖𝒢_d x‖ ≤ 99 · C (‖H x‖ + ‖x‖)`.  This is the reduction: `MonomialDomination` is the
remaining analytic input, and it is one inequality per coordinate direction rather than a
statement about domains. -/
theorem hamControlsChargeOnCore_of_monomial_domination (G : GaugeAlgebra 8) (d : Fin 8) {C : ℝ}
    (hC : MonomialDomination G d C) : HamControlsChargeOnCore G d ((99 : ℝ) * C) := by
  obtain ⟨hCpos, hbound⟩ := hC
  refine ⟨by positivity, fun x => ?_⟩
  rw [gaussEndo_eq_sum_monomial]
  calc ‖∑ i : Fin 99, ((monomialBlock G d i x : PolyCore) : L2d 99)‖
      ≤ ∑ i : Fin 99, ‖((monomialBlock G d i x : PolyCore) : L2d 99)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 99, C * (‖ymHamiltonian (coreRepPoly 99) G.f x‖
          + ‖((x : PolyCore) : L2d 99)‖) := Finset.sum_le_sum fun i _ => hbound i x
    _ = (99 : ℝ) * C * (‖ymHamiltonian (coreRepPoly 99) G.f x‖
          + ‖((x : PolyCore) : L2d 99)‖) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-! ## The unbounded case: the graph argument at the Hamiltonian's closure -/

set_option maxHeartbeats 800000 in
-- the `clDom`/`graph` coercions need more than the default budget
/-- **The closed Hamiltonian acts on the charge's closure.**  A core sequence whose
Hamiltonian images converge to `H̄ y`, and whose charge images have Hamiltonian images
converging to `H̄ (Ā y)`, gives `H̄ y ∈ dom Ā` together with `Ā (H̄ y) = H̄ (Ā y)`.

Those two limit hypotheses are the graph-norm regularity the unbounded case needs (the
bounded case above gets them from continuity); everything else in the proof is the
closedness of `Ā` and the core commutation. -/
theorem hamClosure_comm_gaussClosure_of_core_seq (G : GaugeAlgebra 8) (d : Fin 8)
    (y : (gaussPMap G d (coreRepPoly 99)).closure.domain)
    (hyH : (y : L2d 99) ∈ clDom (ymHamiltonian (coreRepPoly 99) G.f))
    (hAyH : ((gaussPMap G d (coreRepPoly 99)).closure y : L2d 99)
      ∈ clDom (ymHamiltonian (coreRepPoly 99) G.f))
    (x : ℕ → polyGaussCore (d := 99))
    (hHx : Tendsto (fun n => ymHamiltonian (coreRepPoly 99) G.f (x n)) atTop
      (𝓝 (hamClosure G ⟨(y : L2d 99), hyH⟩)))
    (hHAx : Tendsto (fun n => ymHamiltonian (coreRepPoly 99) G.f (gaussEndo G d (x n))) atTop
      (𝓝 (hamClosure G ⟨((gaussPMap G d (coreRepPoly 99)).closure y : L2d 99), hAyH⟩))) :
    ∃ h : (hamClosure G ⟨(y : L2d 99), hyH⟩) ∈
        (gaussPMap G d (coreRepPoly 99)).closure.domain,
      (gaussPMap G d (coreRepPoly 99)).closure
          ⟨hamClosure G ⟨(y : L2d 99), hyH⟩, h⟩
        = hamClosure G ⟨((gaussPMap G d (coreRepPoly 99)).closure y : L2d 99), hAyH⟩ := by
  have hAcl : (gaussPMap G d (coreRepPoly 99)).closure.IsClosed :=
    gaussPMap_closure_isClosed G d (coreRepPoly 99) polyGaussCore_dense
  -- the core points `H xₙ` and their charge values
  have hAcomm : ∀ n, (gaussPMap G d (coreRepPoly 99)) ⟨(hamEndo G (x n) : L2d 99),
      (hamEndo G (x n)).2⟩
      = ymHamiltonian (coreRepPoly 99) G.f (gaussEndo G d (x n)) :=
    fun n => (ymHamiltonian_comm_gauss_core G d (x n)).symm
  have hpair : Tendsto (fun n => (((hamEndo G (x n) : polyGaussCore (d := 99)) : L2d 99),
      (gaussPMap G d (coreRepPoly 99)) ⟨(hamEndo G (x n) : L2d 99), (hamEndo G (x n)).2⟩))
      atTop (𝓝 ((hamClosure G ⟨(y : L2d 99), hyH⟩),
        hamClosure G ⟨((gaussPMap G d (coreRepPoly 99)).closure y : L2d 99), hAyH⟩)) := by
    have hfirst : Tendsto (fun n => ((hamEndo G (x n) : polyGaussCore (d := 99)) : L2d 99))
        atTop (𝓝 (hamClosure G ⟨(y : L2d 99), hyH⟩)) := by
      refine hHx.congr' (Filter.Eventually.of_forall fun n => ?_)
      exact coreOp_ymHamPoly_eq_ymHamiltonian G (x n)
    have hsecond : Tendsto (fun n => (gaussPMap G d (coreRepPoly 99))
        ⟨(hamEndo G (x n) : L2d 99), (hamEndo G (x n)).2⟩)
        atTop (𝓝 (hamClosure G ⟨((gaussPMap G d (coreRepPoly 99)).closure y : L2d 99), hAyH⟩)) :=
      hHAx.congr' (Filter.Eventually.of_forall fun n => (hAcomm n).symm)
    have := hfirst.prodMk hsecond
    rwa [← nhds_prod_eq] at this
  have hmemg : ∀ n, (((hamEndo G (x n) : polyGaussCore (d := 99)) : L2d 99),
      (gaussPMap G d (coreRepPoly 99)) ⟨(hamEndo G (x n) : L2d 99), (hamEndo G (x n)).2⟩)
      ∈ (gaussPMap G d (coreRepPoly 99)).closure.graph := by
    intro n
    have hbase := LinearPMap.mem_graph (gaussPMap G d (coreRepPoly 99)).closure
      (Submodule.inclusion (LinearPMap.le_closure (gaussPMap G d (coreRepPoly 99))).1
        ⟨(hamEndo G (x n) : L2d 99), (hamEndo G (x n)).2⟩)
    have hval : (gaussPMap G d (coreRepPoly 99)).closure
        (Submodule.inclusion (LinearPMap.le_closure (gaussPMap G d (coreRepPoly 99))).1
          ⟨(hamEndo G (x n) : L2d 99), (hamEndo G (x n)).2⟩)
        = (gaussPMap G d (coreRepPoly 99)) ⟨(hamEndo G (x n) : L2d 99), (hamEndo G (x n)).2⟩ :=
      gaussPMap_closure_apply_core G d (coreRepPoly 99) (hamEndo G (x n))
    rw [hval] at hbase
    exact hbase
  have hlim := hAcl.isSeqClosed hmemg hpair
  obtain ⟨w, hw1, hw2⟩ := (LinearPMap.mem_graph_iff _).1 hlim
  have hy : (hamClosure G ⟨(y : L2d 99), hyH⟩) ∈
      (gaussPMap G d (coreRepPoly 99)).closure.domain := by simpa [hw1] using w.2
  refine ⟨hy, ?_⟩
  have hweq : (⟨(hamClosure G ⟨(y : L2d 99), hyH⟩),
      hy⟩ : (gaussPMap G d (coreRepPoly 99)).closure.domain) = w := Subtype.ext hw1.symm
  rw [hweq]
  exact hw2

end

end BookProof.Qym.GaussHamiltonianDomain

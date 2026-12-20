# Real-Time In-In Functional Renormalization Group & Wetterich Equation for $\lambda\varphi^4$ (Center-of-Mass Nested-Fock / Mehler / SIRK Formalism)

> **2026-12-20 FRAMEWORK ENFORCEMENT:** Any agent implementing Lean 4 (`IF1`–`IF5`), Cadabra2/SymPy (`IA1`–`IA5`), or Rust (`IN1`–`IN5`) work under this plan MUST read **§1–§2** before touching any file. All derivations operate strictly in the **real-time referential of the center of mass of the full quantum system** ($\vec{P}_{\mathrm{tot}} = \vec{0}$, little group $SO(3)$ + real time $t$, [`book.tex`](book.tex) lines 4315–4406, 6556–6650, 6691–6735, 7491–7520) inside [`book.tex`](book.tex)'s **continuous nested-Fock / Mehler / Shift-Invert SIRK formalism** — **never** 4D Euclidean spacetime $\tau = i t$, **never** spatial-lattice/momentum-box discretizations, and **never** outer quartic couplings.

Companion cross-repo plans:
[`book.tex`](book.tex) ·
[`PHI4_IMPROVEMENT_PLAN.md`](PHI4_IMPROVEMENT_PLAN.md) ·
[`PHI4_FORMALIZATION_PLAN.md`](PHI4_FORMALIZATION_PLAN.md) ·
[`PHI4_ANALYTIC_PLAN.md`](../unfer/docs/PHI4_ANALYTIC_PLAN.md) ·
[`PHI4_NUMERICAL_PLAN.md`](../unfer/docs/PHI4_NUMERICAL_PLAN.md) ·
[`cftproof.md`](cftproof.md)

---

## 1. Hard Framework Contract & Anti-Mixing Guardrails

| Topic | **DO (Exact `book.tex` Center-of-Mass In-In / Nested-Fock Formalism)** | **DO NOT (Forbidden Euclidean / Discretized Mixing)** |
|---|---|---|
| **Center-of-mass referential vs Euclidean spacetime** | Work strictly in the inertia referential of the center of mass of the complete system ($\vec{P}_{\mathrm{tot}} = \vec{0}$, little group $SO(3)$ of spatial rotations separated from real time $t$, unitary time evolution $U_\kappa(t) = e^{-i t H_\kappa}$; [`book.tex`](book.tex) lines 4315–4406 & 6556–6650). By [`ChapterScalarMomentumConstraint.lean`](BookProof/Phi4/ChapterScalarMomentumConstraint.lean), `no_translation_invariant_nonzero_vector`, `pure_projector_not_translation_invariant`, and `const_k_not_square_integrable` rule out nonzero pure $L^2$ $\vec{P}_{\mathrm{tot}} = \vec{0}$ states, so translation invariance is realized by finite-weight ensembles `DensityMix` (`translationMix`, `outerTranslationMix`, `translationMix_exp_eq_of_comm`), whereas a literal continuous-$L^2$ position-diagonal integral $\int \lvert x\rangle\langle x\rvert p(x)\,dx$ is non-trace-class; fixed non-translation-invariant cyclic pure states $\Psi_{\mathrm{in}}$ remain valid single-trajectory inputs. | **NEVER** Wick-rotate $t \to -i\tau$ to 4D Euclidean spacetime, **NEVER** use $SO(4)$-symmetric regulators $R_\kappa(p_E^2)$ or 4D integrals $\int d^4p_E / (2\pi)^4$, **NEVER** claim a nonzero pure $L^2$ eigenvector for $\vec{P}_{\mathrm{tot}} = \vec{0}$, **NEVER** treat continuous $\int \lvert x\rangle\langle x\rvert p(x)\,dx$ as trace-class, and **NEVER** replace real-time Schwinger–Keldysh $U_{\kappa, J_-}^\dagger U_{\kappa, J_+}$ by Euclidean $e^{-\tau H}$. |
| **Continuous decoupled inner arena & Quadratic Ordering** | Keep $(\vec{k}, \varphi) \in \mathbb{R}^3_k \times \mathbb{R}_\varphi$ continuous on $L^2(\mathbb{R}^3_k \times \mathbb{R}_\varphi)$ ([`ChapterScalarMomentum.lean`](BookProof/Phi4/ChapterScalarMomentum.lean) `momContModel`, [`phi4_momentum.rs`](../unfer/nested_fock_algebra/src/phi4_momentum.rs) `ScalarMomCont`), with $h_{\mathrm{cont}}(\vec{k},\varphi) = \frac{1}{2}p_\varphi^2 + \frac{1}{2}|\vec{k}|^2\varphi^2 + \frac{\lambda}{4}(\varphi^2 - v^2)^2$ and single outer lift $H_\kappa = d\Gamma(h_\kappa)$ ([`ChapterSecondQuantizationFriedrichs.lean`](BookProof/ChapterSecondQuantizationFriedrichs.lean): $\Gamma(e^{-it h_{\kappa,F}}) = e^{-it (d\Gamma(h_\kappa))_F}$). **ONLY the SIRK Krylov rank $m$ and Hermite cutoff $C \to \infty$ are discrete.** | **NEVER** discretize coordinate space onto a lattice (`siteModel`, `twoSite`), **NEVER** replace continuous $\mathbb{R}^3_k$ by a finite momentum grid, **NEVER** introduce a quartic derivative convolution, and **NEVER** place quartic interactions outside $h_\kappa$. |
| **Role of RG in `book.tex` (lines 2042–2079, 7491–7520)** | Continuous $\lambda\varphi^4$ is already proved essentially self-adjoint and uniquely realized without UV regularization (`PHI4_IMPROVEMENT_PLAN.md` §A). The **in-in FRG / Wetterich flow** here is an exact **scale-resolution / effective-description flow** in center-of-mass 3-momentum $|\vec{k}|$, whose truncated approximations (LPA, LPA', 2-point self-energy) are directly **benchmarked and certified against non-perturbative Shift-Invert SIRK**! | **NEVER** claim that $\lambda\varphi^4$ existence in `book.tex`'s formalism awaits perturbative UV renormalization or lattice continuum limits. |
| **Exact real-time Keldysh causality & initial state** | Enforce $Z_\kappa[J, J] \equiv 1$, $W_\kappa[J_c, 0] \equiv 0$, $\Gamma_\kappa[\varphi_c, 0] \equiv 0$, $G_\kappa^{qq} \equiv 0$, $G_\kappa^A(t, t') = (G_\kappa^R(t', t))^*$, and explicit initial-state dependence through the Keldysh propagator $G_\kappa^K(t, t') = -i\langle \{\Phi(t), \Phi(t')\} \rangle_{\kappa, c}$. | **NEVER** drop the factor $i$ in $\frac{i}{2}\operatorname{Tr}(\partial_\kappa \mathcal{R}_\kappa G_\kappa)$, **NEVER** use a Euclidean $\frac{1}{2}$ prefactor, and **NEVER** use a vacuum-only static propagator blind to $\Psi_{\mathrm{in}}$. |

---

## 2. Exact Center-of-Mass In-In Wetterich Formulation

### 2.1 Unitary Center-of-Mass IR Regulators on Continuous $L^2(\mathbb{R}^3_k \times \mathbb{R}_\varphi)$

Regulate the inner one-particle Hamiltonian directly by adding an $SO(3)$-invariant, real-time-local, nonnegative momentum-mass term inside $h$:
$$h_\kappa(\vec{k}, \varphi) = h_{\mathrm{cont}}(\vec{k}, \varphi) + \Delta h_\kappa(\vec{k}, \varphi), \qquad \Delta h_\kappa(\vec{k}, \varphi) = \frac{1}{2} R_\kappa(|\vec{k}|)\,\varphi^2 \ge 0, \qquad \kappa \ge 0.$$
Because $\Delta h_\kappa \ge 0$ is Hermitian inside $h_\kappa$, $u_\kappa(t) = e^{-it h_\kappa}$ is strictly unitary and [`ChapterSecondQuantizationFriedrichs.lean`](BookProof/ChapterSecondQuantizationFriedrichs.lean) yields $\Gamma(e^{-it h_{\kappa,F}}) = e^{-it(d\Gamma(h_\kappa))_F}$ unconditionally at every scale $\kappa \ge 0$. Use three cleanly ordered regulators:

1. **Polynomial Callan–Symanzik regulator:** $R_\kappa^{\mathrm{CS}}(|\vec{k}|) = \kappa^2$. Exact polynomial in `momContModel` / `ScalarMomCont` (only $+2$ degree in $\varphi$, zero extra momentum degree).
2. **Smooth $SO(3)$-invariant Gaussian 3-momentum regulator (closed-form Mehler matrix elements!):**
   $$R_\kappa^{\mathrm{G}}(|\vec{k}|) = \kappa^2 \exp\!\left(-\frac{|\vec{k}|^2}{\kappa^2}\right) = \kappa^2 \prod_{r=1}^3 e^{-\alpha Q_r^2}, \qquad \alpha := \frac{w_k^2}{\kappa^2} > 0, \qquad \rho := \frac{1}{1 + 2\alpha},$$
   where $k_r = w_k Q_r$ with unit-width Mehler ladder $Q_r = b_r^\dagger + b_r$. On the 1D Hermite basis $|m\rangle, |n\rangle$ ($\text{He}_n$ with unit Gaussian measure), the exact closed-form generating function and SymPy-verified low-degree matrix elements require **zero momentum grid and zero quadrature**:
   $$\sum_{m,n \ge 0} \frac{s^m t^n}{\sqrt{m!\,n!}}\langle m | e^{-\alpha Q^2} | n \rangle = \sqrt{\rho}\,\exp\!\Big(-\alpha\rho\,(s^2 + t^2) + \rho\, s t\Big),$$
   so odd $m+n$ vanish identically and the nonzero even entries up to $m, n \le 2$ are:
   $$\langle 0 | e^{-\alpha Q^2} | 0 \rangle = \frac{1}{\sqrt{2\alpha + 1}}, \quad \langle 1 | e^{-\alpha Q^2} | 1 \rangle = (2\alpha + 1)^{-3/2}, \quad \langle 0 | e^{-\alpha Q^2} | 2 \rangle = \langle 2 | e^{-\alpha Q^2} | 0 \rangle = -\frac{\sqrt{2}\,\alpha}{(2\alpha + 1)^{3/2}}, \quad \langle 2 | e^{-\alpha Q^2} | 2 \rangle = \frac{2\alpha^2 + 1}{(2\alpha + 1)^{5/2}}.$$
   In 3D, $\langle 0 | \Delta h_\kappa^{\mathrm{G}} | 0 \rangle = \frac{1}{2}\kappa^2 (1 + 2 w_k^2/\kappa^2)^{-3/2}$.
3. **3D Litim spatial-momentum comparison regulator:** $R_\kappa^{\mathrm{Litim}}(|\vec{k}|) = (\kappa^2 - |\vec{k}|^2)\,\theta(\kappa^2 - |\vec{k}|^2)$ (strictly 3-momentum $|\vec{k}|$ in the center-of-mass frame — NEVER 4D $p_E^2$ — for closed-form LPA beta-function comparisons).

### 2.2 Real-Time In-In Generating Functional & Exact Nested-Fock Factorization

On the closed time contour $\mathcal{C} = [0, T]_+ \cup [T, 0]_-$ with sources $J_\pm(t)$ coupled to a local Hermitian inner observable $\mathcal{O}_{\mathrm{in}}$ (typically $\mathcal{O}_{\mathrm{in}} = \varphi$, lifted as $\Phi(t) = d\Gamma(\varphi)(t)$) and Keldysh rotation $J_c = \frac{1}{2}(J_+ + J_-)$, $J_q = J_+ - J_-$, $\Phi_c = \frac{1}{2}(\Phi_+ + \Phi_-)$, $\Phi_q = \Phi_+ - \Phi_-$:
$$Z_\kappa[J_+, J_-] = \big\langle \Psi_{\mathrm{in}} \big| U_{\kappa, J_-}^\dagger(T, 0)\, U_{\kappa, J_+}(T, 0) \big| \Psi_{\mathrm{in}} \big\rangle, \qquad W_\kappa[J_c, J_q] = -i \ln Z_\kappa[J_c, J_q].$$
Unitarity guarantees exact probability normalization without a partition-function denominator:
$$Z_\kappa[J, J] \equiv 1, \qquad W_\kappa[J_c, 0] \equiv 0.$$
Moreover, for any $n$-particle pure-power cyclic state $\Psi_{\mathrm{in}} = \psi^{\otimes n}$ under Quadratic Ordering $H_{\kappa, J}(t) = d\Gamma(h_\kappa - J(t)\mathcal{O}_{\mathrm{in}})$, $U_{\kappa, J}(T, 0) = \Gamma(u_{\kappa, J}(T, 0))$ implies **exact $n$-particle factorization**:
$$Z_\kappa^{(n)}[J_+, J_-] = \big(Z_\kappa^{(1)}[J_+, J_-]\big)^n, \qquad W_\kappa^{(n)}[J_c, J_q] = n\,W_\kappa^{(1)}[J_c, J_q], \qquad \Gamma_\kappa^{(n)}[\varphi_c, \varphi_q] = n\,\Gamma_\kappa^{(1)}\!\left[\frac{\varphi_c}{n},\,\frac{\varphi_q}{n}\right].$$

### 2.3 Exact Keldysh `2×2` Block Inverse, Wetterich Equation & 1-Point EOM Flow

With the modified Legendre transform $\Gamma_\kappa[\varphi_c, \varphi_q] = W_\kappa[J_c, J_q] - \int_0^T dt\,(J_c \varphi_q + J_q \varphi_c) - \Delta S_\kappa[\varphi_c, \varphi_q]$ and causal `2×2` regulator matrix in $(\varphi_c, \varphi_q)$ coordinates:
$$\mathcal{R}_\kappa = \begin{pmatrix} 0 & R_\kappa^A \\ R_\kappa^R & R_\kappa^K \end{pmatrix} \qquad (R_\kappa^{cc} \equiv 0;\ R_\kappa^K = 0 \text{ for purely Hamiltonian unitary regulation}),$$
the causal Keldysh Hessian at physical configurations $\varphi_q = 0$ (where $\Gamma_\kappa[\varphi_c, 0] \equiv 0 \implies \Gamma_\kappa^{cc}|_{\varphi_q=0} = 0$) and its exact `2×2` block inverse $G_\kappa = (\Gamma_\kappa^{(2)} + \mathcal{R}_\kappa)^{-1}$ are:
$$\Gamma_\kappa^{(2)} + \mathcal{R}_\kappa = \begin{pmatrix} 0 & \Gamma_\kappa^A + R_\kappa^A \\ \Gamma_\kappa^R + R_\kappa^R & \Gamma_\kappa^K + R_\kappa^K \end{pmatrix}, \qquad G_\kappa = \begin{pmatrix} G_\kappa^K & G_\kappa^R \\ G_\kappa^A & 0 \end{pmatrix},$$
with $G_\kappa^R = (\Gamma_\kappa^R + R_\kappa^R)^{-1}$, $G_\kappa^A = (\Gamma_\kappa^A + R_\kappa^A)^{-1}$, $G_\kappa^K = -G_\kappa^R (\Gamma_\kappa^K + R_\kappa^K) G_\kappa^A$, and $G_\kappa^{qq} \equiv 0$. Taking $\partial_\kappa$ at fixed $(\varphi_c, \varphi_q)$ gives the **exact real-time in-in Wetterich equation**:
$$\partial_\kappa \Gamma_\kappa[\varphi_c, \varphi_q] = \frac{i}{2}\,\operatorname{Tr}_{\mathcal{C},\,\vec{k}}\!\left[\partial_\kappa \mathcal{R}_\kappa \cdot \big(\Gamma_\kappa^{(2)}[\varphi_c, \varphi_q] + \mathcal{R}_\kappa\big)^{-1}\right].$$
At $\varphi_q = 0$ with Hamiltonian regulation ($R_\kappa^K = 0$), $\operatorname{Tr}(\partial_\kappa \mathcal{R}_\kappa \cdot G_\kappa) = \operatorname{Tr}(\partial_\kappa R_\kappa^A\,G_\kappa^A + \partial_\kappa R_\kappa^R\,G_\kappa^R)$ vanishes for equal-time local $R_\kappa(t, t') = R_\kappa\,\delta(t - t')$ by causality ($G_\kappa^R(t, t) + G_\kappa^A(t, t) = 0$). Differentiating once with respect to $\varphi_q(t)$ at $\varphi_q = 0$ kills any $\Gamma_\kappa^{qqq}$ vertex via $G_\kappa^{qq} \equiv 0$ and isolates the exact **initial-state-dependent 1-point EOM / effective-potential flow** through $G_\kappa^K$:
$$\partial_\kappa \!\left.\frac{\delta \Gamma_\kappa}{\delta \varphi_q(t)}\right|_{\varphi_q = 0} = -\frac{i}{2}\,\operatorname{Tr}\!\Big[\big(G_\kappa^A\,\partial_\kappa R_\kappa^A\,G_\kappa^K + G_\kappa^K\,\partial_\kappa R_\kappa^R\,G_\kappa^R\big)\,\Gamma_\kappa^{qcc}(t)\Big] = \frac{i}{2}\,\operatorname{Tr}\!\Big[\big(\tilde{\partial}_\kappa G_\kappa^K\big)\,\Gamma_\kappa^{qcc}(t)\Big].$$

---

## 3. Track A — Lean 4 Formalization Work Order (`IF1`–`IF5` in `timepiece`)

Target files (planned, not yet in tree): `BookProof/Phi4/ChapterScalarInInFrg.lean` and `Work/ScalarInInFrgAudit.lean` (zero `sorry`, `[propext, Classical.choice, Quot.sound]` only).

| ID | Target & anchor modules | Formal deliverable & acceptance criterion |
|---|---|---|
| **`IF1`** | `BookProof/Phi4/ChapterScalarInInFrg.lean` | **Keldysh causal algebra & 2×2 block inverse:** Formalize the Keldysh involution/rotation $(J_+, J_-) \leftrightarrow (J_c, J_q)$, unitarity identities $Z[J, J] = 1$, $W[J_c, 0] = 0$, $\Gamma[\varphi_c, 0] = 0$, the exact `2×2` block inverse proving $G^{qq} = 0$ and $G^K = -G^R (\Gamma^K + R^K) G^A$, and the exact 1-point EOM Keldysh contraction $\operatorname{Tr}((\partial_\kappa \mathcal{R}_\kappa) G_\kappa V G_\kappa) = \operatorname{Tr}((G_\kappa^A \partial_\kappa R_\kappa^A G_\kappa^K + G_\kappa^K \partial_\kappa R_\kappa^R G_\kappa^R)\Gamma_\kappa^{qcc})$. |
| **`IF2`** | `BookProof/Phi4/ChapterScalarInInFrg.lean` | **Exact in-in Wetterich theorem:** Prove `inin_wetterich_eq` on finite-dimensional Keldysh spectral windows (and differentiable inner/outer states) from the modified Legendre transform and connected second-moment identity, plus its $\delta/\delta\varphi_q$ derivative EOM theorem. |
| **`IF3`** | [`ChapterScalarMomentum.lean`](BookProof/Phi4/ChapterScalarMomentum.lean), [`ChapterSecondQuantizationFriedrichs.lean`](BookProof/ChapterSecondQuantizationFriedrichs.lean) | **Center-of-mass regulated scalar model `momContRegModel`:** Add both $R_\kappa^{\mathrm{CS}} = \kappa^2$ and bounded $SO(3)$-invariant $R_\kappa^{\mathrm{G}}(|\vec{k}|) = \kappa^2 e^{-|\vec{k}|^2/\kappa^2}$ to `momContModel`; prove $SO(3)$ rotation invariance in $\vec{k}$, positivity, inner/outer ESA (`momContReg_inner_esa`), unconditional outer Friedrichs conservation $\Gamma(e^{-it h_{\kappa,F}}) = e^{-it (d\Gamma(h_\kappa))_F}$, and exact $n$-particle factorization $W_\kappa^{(n)} = n W_\kappa^{(1)}$ and $\Gamma_\kappa^{(n)}[\varphi] = n \Gamma_\kappa^{(1)}[\varphi/n]$. |
| **`IF4`** | [`ChapterScalarAmplitudeDefect.lean`](BookProof/Phi4/ChapterScalarAmplitudeDefect.lean), [`ChapterScalarWindows.lean`](BookProof/Phi4/ChapterScalarWindows.lean) | **Certified real-time Shift-Invert SIRK error transfer to in-in observables:** Prove that certified SIRK amplitude defects bound regulated 1-point expectations $\lvert \varphi_c^{\mathrm{SIRK}}(t;\kappa) - \varphi_c^{\mathrm{exact}}(t;\kappa)\rvert \le 2\,\varepsilon_{\mathrm{SIRK}}(t;\kappa)$ and retarded/Keldysh two-point propagators on real time $t \in [0, T]$ (zero Euclidean continuation!). |
| **`IF5`** | [`ChapterScalarCrtCertificate.lean`](BookProof/Phi4/ChapterScalarCrtCertificate.lean), `Work/ScalarInInFrgAudit.lean` | **Live Rust $\to$ Lean dyadic CRT certificate & audit:** Transcribe a deterministic `κ = 1` vs `κ = 0` real-time Shift-Invert SIRK in-in expectation shift (`Δφ_c(t)` excluding `0` on a displaced cyclic initial state) via `crtSystem_47` and audit all declarations (`[propext, Classical.choice, Quot.sound]` only). |

---

## 4. Track B — Cadabra2 / SymPy Symbolic Verification Work Order (`IA1`–`IA5` in `unfer`)

Target files (planned): `docs/phi4_inin_frg.cdb` and `docs/fixtures/phi4_inin_frg.json` (executed under `cadabra2-cli` strict mode).

| ID | Target files | Symbolic deliverable & mandatory negative controls |
|---|---|---|
| **`IA1`** | `docs/phi4_inin_frg.cdb` | Verify exact Keldysh `2×2` block algebra: $Z[J, J] = 1$, $W[J_c, 0] = 0$, $\Gamma[\varphi_c, 0] = 0$, exact `G^{qq} = 0`, factor $\frac{i}{2}$ in the in-in Wetterich trace, causal cancellation of $\operatorname{Tr}(\partial_\kappa R_\kappa G_\kappa)$ at equal time, and exact 1-point Keldysh EOM trace `GA*GK*Vqcc*dRA + GK*GR*Vqcc*dRR`. Negative controls: reject Euclidean $\frac{1}{2}$ factor and non-zero $G^{qq}$. |
| **`IA2`** | `docs/phi4_inin_frg.cdb` | Verify closed-form Mehler–Hermite generating-function matrix elements of $e^{-\alpha Q^2}$ (`(2α+1)^{-1/2}`, `(2α+1)^{-3/2}`, `-√2 α (2α+1)^{-3/2}`, `(2α²+1)(2α+1)^{-5/2}`, odd vanishing) and exact `h_κ |0⟩` vacuum columns (`mean`, `var`, `deg=4` tail) on $L^2(\mathbb{R}^3_k \times \mathbb{R}_\varphi)$ for both $R_\kappa^{\mathrm{CS}}$ and $R_\kappa^{\mathrm{G}}$ (`Q = b†+b`, `P = i(b†-b)/2`). Mutation control: check $\alpha \to 0$ recovers unit operator and odd states vanish. |
| **`IA3`** | `docs/phi4_inin_frg.cdb` → `docs/fixtures/phi4_inin_frg.json` | Derive exact center-of-mass 3D continuous-momentum LPA / LPA' and 1-loop real-time in-in Wetterich perturbation theory per [`PHI4_ANALYTIC_PLAN.md`](../unfer/docs/PHI4_ANALYTIC_PLAN.md) §4.5 (`IA3a`–`IA3d`: tadpole $\delta m^2$ & $\eta^{(1)}=0$, $s,t,u$ retarded bubbles & real-time Cutkosky optical theorem, exact antiderivative identity giving scheme-independent $\beta(\lambda_{\mathrm{std}}) = \frac{3\lambda_{\mathrm{std}}^2}{16\pi^2}$ across 3D Litim / CS / Mehler Gaussian regulators, and $\Lambda$-cancellation renormalization + UV-finite $n_{\mathrm{in}}(\vec{q})$ medium split — zero 4D Euclidean $d^4 p_E$ integral!). |
| **`IA4`** | `docs/phi4_inin_frg.cdb` | Verify exact 1- and 2-particle nested-Fock outer factorization $Z_\kappa^{(2)} = (Z_\kappa^{(1)})^2$, $W_\kappa^{(2)} = 2 W_\kappa^{(1)}$, $\Gamma_\kappa^{(2)}[\varphi] = 2 \Gamma_\kappa^{(1)}[\varphi/2]$ under $H_\kappa = d\Gamma(h_\kappa)$, contrasted against $d\Gamma(A)d\Gamma(B) \neq d\Gamma(AB)$. |
| **`IA5`** | `scripts/verify_cdb_modules.sh` | Run `nix develop "git+file://$PWD#symbolic" -c bash scripts/verify_cdb_modules.sh --strict` (`PASS / FAIL 0`), lock SHA-256 checksums for `phi4_inin_frg.cdb` and `phi4_inin_frg.json`, and run `bash scripts/check-non-claims` (`exit 0`). |

---

## 5. Track C — Continuous-Momentum Rust & Shift-Invert SIRK Work Order (`IN1`–`IN5` in `unfer`)

Target files (planned): `nested_fock_algebra/src/phi4_inin_frg.rs`, `fock_sirk/examples/phi4_inin_frg.rs`, `fock_sirk/tests/phi4_inin_frg.rs`.

| ID | Target files | Implementation & numerical acceptance criterion |
|---|---|---|
| **`IN1`** | `nested_fock_algebra/src/phi4_inin_frg.rs` (wired in `lib.rs`) | Extend [`ScalarMomCont`](../unfer/nested_fock_algebra/src/phi4_momentum.rs) with center-of-mass IR regulators `hamiltonian_with_cs_regulator(kappa)` ($R_\kappa^{\mathrm{CS}} = \kappa^2$) and `hamiltonian_with_gaussian_regulator(kappa)` ($R_\kappa^{\mathrm{G}} = \kappa^2 \prod_{r=1}^3 e^{-\alpha Q_r^2}$ built from the exact analytic Hermite recurrence of $e^{-\alpha Q^2}$, zero momentum grid!); add unit tests pinning all SymPy/Cadabra2 entries (`IA2`) and $SO(3)$ rotation invariance in $\vec{k}$. |
| **`IN2`** | `fock_sirk/tests/phi4_inin_frg.rs` | Implement real-time Shift-Invert SIRK (`solve_joint_sirk`) evaluation of in-in expectation trajectories $\varphi_c(t; \kappa) = \langle \psi_\kappa(t) | \varphi | \psi_\kappa(t) \rangle$, Schwinger–Keldysh propagators $G_\kappa^R(t, t')$, $G_\kappa^A(t, t')$, $G_\kappa^K(t, t')$, and piecewise-source $W_\kappa[J_c, J_q]$ on continuous $L^2(\mathbb{R}^3_k \times \mathbb{R}_\varphi)$ (symmetric and displaced broken-symmetry cyclic initial states $\Psi_{\mathrm{in}}$). Assert $Z_\kappa[J, J] = 1$, $G_\kappa^{qq} = 0$, $G_\kappa^A(t, t') = (G_\kappa^R(t', t))^*$, $G_\kappa^R(t < t') = 0$ to `< 1e-12`, and attach 4-layer Duhamel bounds via [`sm_defect.rs`](../unfer/fock_sirk/src/sm_defect.rs). |
| **`IN3`** | `fock_sirk/tests/phi4_inin_frg.rs` | **Direct non-perturbative test of the in-in Wetterich equation:** Extract finite-difference $\partial_\kappa \Gamma_\kappa$ and 1-point EOM variation $\partial_\kappa (\delta \Gamma_\kappa / \delta \varphi_q(t))|_{\varphi_q = 0}$ directly from Shift-Invert SIRK $W_\kappa[J_c, J_q]$ runs at neighboring $\kappa$, and verify agreement with $\frac{i}{2}\operatorname{Tr}((\partial_\kappa \mathcal{R}_\kappa) G_\kappa)$ / $\frac{i}{2}\operatorname{Tr}((\tilde{\partial}_\kappa G_\kappa^K)\Gamma_\kappa^{qcc})$ to within discrete $\Delta\kappa$ + SIRK error budget! |
| **`IN4`** | `fock_sirk/examples/phi4_inin_frg.rs`, `fock_sirk/tests/phi4_inin_frg.rs` | Integrate the real-time center-of-mass in-in Wetterich ODE flow (`LPA` running $(m_\kappa^2, \lambda_\kappa)$ + 2-point self-energy with non-equilibrium $G_\kappa^K$, $\kappa : \Lambda \to 0$) across weak-to-strong coupling $\lambda \in \{0.001, 0.01, 0.1, 0.5, 1.0, 2.0\}$ and both symmetric / broken-symmetry initial states; benchmark FRG predictions against (a) $O(\lambda)$ real-time perturbation theory at small $\lambda$, (b) certified non-perturbative Shift-Invert SIRK at $\kappa = 0$ across all $\lambda$, and (c) exact `1`- vs `2`-particle outer factorization $W_\kappa^{(2)} = 2 W_\kappa^{(1)}$. |
| **`IN5`** | `docs/fixtures/phi4_inin_frg.json`, `fock_sirk/tests/phi4_inin_frg.rs` | Export deterministic dyadic CRT certificate JSON for `IF5` (`κ = 1` vs `κ = 0` regulated $\Delta\varphi_c(t)$ excluding `0`), pin `IA3` exact symbolic checks to live Rust evaluations, and verify all targeted Cargo release tests + non-claim/doc gates exit `0`. |

---

## 6. Execution Sequence & Verification Gates

1. **Sequence:** `IA1`–`IA2` + `IF1`–`IF2` (Keldysh causality, Mehler $e^{-\alpha Q^2}$, and Wetterich theorem) $\to$ `IN1`–`IN2` + `IF3` (continuous `momContRegModel` + Shift-Invert $G_\kappa^{R,A,K}$) $\to$ `IA3`–`IA5` + `IN3`–`IN4` (Wetterich ODE flow benchmarked against non-perturbative SIRK across $\lambda$) $\to$ `IF4`–`IF5` + `IN5` (dyadic CRT live certificate + audit).
2. **Required per-repo verification commands (never run bare `lake build` or bare workspace `cargo test`):**

```bash
# Lean 4 (timepiece, explicit targets only)
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.28.0/bin:$PATH"
lake build BookProof.Phi4.ChapterScalarInInFrg Work.ScalarInInFrgAudit
nix-shell -p python3 --run "python3 scripts/check-links"

# Cadabra2 & Rust (unfer, targeted release binaries only)
cd ../unfer
nix develop "git+file://$PWD#symbolic" -c bash scripts/verify_cdb_modules.sh --strict
cargo test -p nested_fock_algebra --release --lib phi4_inin_frg
cargo test -p fock_sirk --release --test phi4_inin_frg
cargo run -p fock_sirk --release --example phi4_inin_frg
bash scripts/check-non-claims
```

---

## 7. Honest Boundaries

- Truncated in-in FRG flows (LPA / LPA' / 2-point vertex truncations) are controlled effective approximations whose numerical accuracy at finite $\lambda$ and non-equilibrium initial state $\Psi_{\mathrm{in}}$ (or center-of-mass `DensityMix` / `translationMix` / `outerTranslationMix` ensembles proved in [`ChapterScalarMomentumConstraint.lean`](BookProof/Phi4/ChapterScalarMomentumConstraint.lean) and audited in [`Work/ScalarMomentumConstraintAudit.lean`](Work/ScalarMomentumConstraintAudit.lean)) is benchmarked against certified Shift-Invert SIRK; no claim is made that a fixed-order vertex truncation is exact for all $\lambda > 0$, nor that a literal continuous-$L^2$ integral $\int \lvert x\rangle\langle x\rvert p(x)\,dx$ is trace-class without finite-weight discretization (`DensityMix`).
- Continuous $\lambda\varphi^4$ in [`book.tex`](book.tex) is already mathematically defined and essentially self-adjoint without UV regularization (`PHI4_IMPROVEMENT_PLAN.md` §A); the in-in Wetterich flow here resolves center-of-mass momentum scales and effective real-time dynamics rather than serving as a continuum-existence prerequisite.
- No claim is made of mainstream 4D Euclidean Osterwalder–Schrader equivalence or Yang–Mills mass gap closure.

---

## 8. Execution Status (2026-12-20)

- **IF1 done** (`BookProof/Phi4/ChapterScalarInInFrg.lean`): Keldysh rotation/involution, unitarity identities, exact 2x2 causal block inverse (`G^{qq} = 0`, `G^K = -G^R (Γ^K+R^K) G^A`), and explicit 1-point EOM Keldysh trace contraction.
- **IF2 done** (`BookProof/Phi4/ChapterScalarInInFrg.lean`): finite-window `inin_wetterich_eq` from the modified Legendre transform and the connected second-moment identity, derivative EOM contraction `inin_eom_trace_variation`, plus concrete one-mode Gaussian discharge. The general-window theorem keeps the connected second-moment identity as an explicit hypothesis.
- **Audit done**: `Work/ScalarInInFrgAudit.lean` (`lake build Work.ScalarInInFrgAudit` passes; allowed axioms only).
- **IA1-IA2 done**: `../unfer/docs/phi4_inin_frg.cdb` (42 zero-checks, 7 negative controls) and `../unfer/docs/fixtures/phi4_inin_frg.json`. Module reports PASS in `scripts/verify_cdb_modules.sh`; the full `--strict` gate over all `.cdb` modules was not completed within a 200 s timeout.
- **IA3-IA4 done (2026-12-20):** `../unfer/docs/phi4_inin_frg.cdb` now has 66 zero-checks and 13 negative controls: one-loop tadpole and eta^(1)=0, zero-momentum bubble and Cutkosky Im B^R, scheme-independent beta integral for Litim/CS/Mehler Gaussian regulators, Lambda cancellation and Gaussian-damped UV finiteness, and 1-/2-particle outer factorization contrast. Fixture regenerated.
- **IA5 partial (2026-12-20):** SHA-256 lock for `phi4_inin_frg.cdb` and its fixture added in `../unfer/scripts/verify_cdb_modules.sh`. The module passes under the gate; the complete `--strict` run over all `.cdb` files was not finished in a 200 s timeout.
- **IN1 partial (2026-12-20):** Added `../unfer/nested_fock_algebra/src/phi4_inin_frg.rs` (wired in `lib.rs`) with `ScalarMomCont::hamiltonian_with_cs_regulator`, closed-form `gaussian_mehler_element`/`gaussian_mehler_matrix`, and `hamiltonian_with_gaussian_regulator` returning a finite-window `GaussianRegulatedHamiltonian`. Five release tests pin the Mehler analytic table, the CS vacuum shift `kappa^2/2` and variance `kappa^4/2`, the Gaussian vacuum shift `(kappa^2/2)(1+2 alpha)^(-3/2)`, the Gaussian second moment `3 kappa^4/4 (1+4 alpha)^(-3/2)` (within `1e-4` at degree-16 window), and SO(3) invariance under momentum-mode swap. `IN2` (Shift-Invert trajectory/Schwinger-Keldysh propagators) is not started.
- **IN2 partial (2026-12-20):** Added `../unfer/fock_sirk/tests/phi4_inin_frg.rs` with two Shift-Invert Hashimoto trajectory tests on the CS-regulated continuous-momentum Hamiltonian: norm/parity of the real-time trajectory and constant-source contour overlap `Z[J,J]=1` with Cauchy-Schwarz `|Z|<=1`. At a degree-4 window and `N=250, h=25, m=8`, the observed SIRK norm/overlap error is `~1.6e-7`, so the tests assert `1e-5`; the full propagator identities, displaced initial states, `G^{R,A,K}` and the `< 1e-12` target are not yet implemented.
- **Remaining**: `IF3`-`IF5`, `IN2` complete propagator suite, `IN3`-`IN5` (continuous regulated `momContRegModel`, live CRT certificate).

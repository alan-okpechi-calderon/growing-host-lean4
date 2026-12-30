/-
  GrowingHost/Deep.lean

  PURPOSE.  This file states the deep PDE analysis steps of the growing-host results of the
  manuscript "Tumour invasion fronts in a growing host" (statements transcribed from revision 3;
  revision 4 is the corrected paper published with this release, same theorem labels).  Up to
  v1.1.0's first candidate these steps were Lean theorems whose proof was the placeholder
  `sorry`.  In v1.1.0 as released EVERY theorem of this file is proved: each former `sorry` is
  replaced by `exact <name>_proof ...`, where `<name>_proof` (in a separate module, named in the
  docstring) has exactly the same binders and type as the statement here.  No file of the
  library contains a `sorry`, and no statement of this file was changed to make it provable
  (statements and binders are byte-identical to v1.1.0's first candidate; only the proof lines,
  the imports, this header and the docstrings changed).

  WHAT A STATEMENT HERE MEANS.  Each statement is intended to be a faithful transcription of a
  result that the manuscript presents as proved; deviations from the paper are listed in the
  docstring of each lemma, together with the exact paper location (theorem label and line of
  growing_host_rev3.tex).  The "Why true as stated" paragraphs record the paper's argument as
  checked in the audit, and why the v1.0.0 counterexamples no longer apply; the "*Proved:*"
  line gives the route of the Lean proof, which in several places differs from the paper's
  (see the README, section "Correction to v1.0.0").  The paper's open problems and conjectures
  are NOT stated here; they appear only as unproved `Prop` definitions in
  `GrowingHost/Conjectures.lean`.

  PAPER LINE NUMBERS.  The tex line numbers in this file refer to growing_host_rev3.tex (the
  version the statements were transcribed from).  The headers of the proof modules added in
  v1.1.0 cite growing_host_rev3.tex or growing_host_rev4.tex, as marked there ("rev3"/"rev4").
  Labels are identical in both revisions and line numbers differ by at most 3 at the cited
  results (for example thm:sat-radial is at rev3 line 382, rev4 line 383); paper/rev3-to-rev4.diff
  gives the full correspondence.

  HISTORY (audit findings GH-L1, GH-L4, GH-L7).  In v1.0.0 the solution structures did not tie
  the t = 0 value to the solution for t > 0, so 14 of the 15 `sorry` statements of this file were
  false as written and the file could derive `False`.  v1.1.0 adds an L¹_loc initial-trace field
  and classical regularity to the structures (`Framework.lean`), restates several
  conclusions to match the paper (see each docstring), proves lemma 11 outright, derives
  lemmas 2 and 10 from lemmas 13 and 14, and proves the remaining twelve lemmas in the proof
  modules named below.

  AXIOM HYGIENE.  The project declares ZERO `axiom`s.  `#print axioms` reports only Lean's three
  standard axioms (`propext`, `Classical.choice`, `Quot.sound`) for every theorem of this file
  and of the whole library (pinned in `Audit.lean`; raw output for Deep.lean and Main.lean in
  `AXIOMS.txt`).

  THE 15 NUMBERED STATEMENTS OF THIS FILE (labels are the paper's \label keys):
      1. fkpp_heat_upper_1d         — Theorem (unbdd-spread)(a), eq:upper-1d          [PROVED, HeatUpper]
      2. fkpp_dirichlet_lower_1d    — Theorem (unbdd-spread)(c), d = 1                [derived from 13]
      3. fkpp_saturating_speed_1d   — Theorem (sat-speed), Lagrangian part (1D)        [PROVED, SatSpeed]
      4. ode_washout_ceiling        — Theorem (washout-dichotomy)(a), Fisher–KPP case  [PROVED, Comparison]
      5. colson_weighted_L2_ceiling — Theorem (colson-L2-d)                            [PROVED, ColsonL2]
      6. fkpp_bernoulli_supersol    — Theorem (bern-sup)                               [PROVED, Bernoulli]
      7. fkpp_log_gradient_bound    — Corollary (width)(b), via Theorem (loggrad)      [PROVED, LogGrad]
      8. colson_log_energy_break    — Theorem (colson-break)(b) (limsup breakthrough)  [PROVED, ColsonBreak]
      9. no_stationary_comoving     — Theorem (no-exact) (failure of (C1))             [PROVED, NoExact]
     10. fkpp_sat_bramson_1d        — Theorem (sat-radial)(a)                          [derived from 14]
     11. colson_m2_dilution_bound   — Theorem (case-m2)(a)                             [PROVED in this file]
     12. fkpp_bernoulli_subsol_d    — Lemma (bernoulli-sub)                            [PROVED, Bernoulli]
     13. fkpp_spreading_d           — Theorem (unbdd-spread)(c)                        [PROVED, Spreading]
     14. fkpp_sat_radial_d          — Theorem (sat-radial)(b)                          [PROVED, SatRadialFinal]
     15. allee_extinct_comparison   — Proposition (allee)(a)                           [PROVED, Comparison]
  So this file contains no `sorry` (it contained 12 in v1.1.0's first candidate).  "[PROVED, M]"
  means: proved by `<name>_proof` in `GrowingHost/M.lean` (and the modules it imports).

  REDUNDANT HYPOTHESES.  The proofs show that some hypotheses, kept so that the statements match
  the paper and stay unchanged, are not needed: `hmono0` in lemma 7 (non-increasing data), `hmb0`
  and `hθ0` in lemma 8 (and κ > 0 is used only as κ ≥ 0), `hd` and `hmb0` in lemma 9, `hκ` and
  `hN0` in lemma 5, `hδ` in lemma 15 (δ > 0 is not used), and
  `hgInf` (1 ≤ g_∞) in lemmas 3 and 14, which follows from g(0) = 1 and g non-decreasing.  The
  binders keep their names in the `_proof` theorems, so the linter reports the unused ones there.

  HOW THE v1.0.0 COUNTEREXAMPLES ARE BLOCKED.  The audit refuted v1.0.0 with (i) solutions whose
  t = 0 value differs from their t ↓ 0 limit ("decoupled" data, e.g. Z = u₀ at t = 0 and 0 for
  t > 0), (ii) the junk value `yFront = sSup ∅ = 0`, (iii) unconstrained shifts in (C2*).
  (i) is impossible now: every structure's `trace` field (`N_trace`, `M_trace` for Colson) makes the
  t = 0 value the initial trace of the solution (`not_HasInitialTrace_of_tendsto_ne`,
  `not_FKPPSol_decoupled` and the root file `AuditRegression.lean` are the regression checks).  (ii) is handled by asserting
  `FrontWellDefined` in every conclusion that reads `yFront`, or by level-set formulations.
  (iii) is handled by `CoherenceC2StarAt` with the shift x_f(t; 1/2) fixed by the paper.
-/
import GrowingHost.Framework
import GrowingHost.Comparison
import GrowingHost.NoExact
import GrowingHost.Bernoulli
import GrowingHost.HeatUpper
import GrowingHost.ColsonL2
import GrowingHost.SatSpeed
import GrowingHost.Spreading
import GrowingHost.LogGrad
import GrowingHost.ColsonBreak
import GrowingHost.SatRadialFinal

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost

/-! ## Spreading bounds and washout -/

/-- **[1/15] rev3 Theorem (unbdd-spread)(a), 1D erfc bound, eq:upper-1d (tex:353-357).**
    If 0 ≤ û₀ ≤ M₀ · 1_{[0, y₀]}, then for all t > 0 and y ≥ y₀,
      û(y, t) ≤ (M₀/2) exp(G(t) - (y - y₀)² / (4 s(t))),
    and consequently, for every θ > 0, û(y, t) < θ whenever
      y > y_up(t; θ) := y₀ + √(4 s(t) (G(t) + ln(M₀ / (2θ)))₊)
    (Lean's `Real.sqrt` is 0 on negative arguments, which encodes the positive part (·)₊ since
    s(t) > 0).  The second conjunct is the level-set form of "y_f(t; θ) ≤ y_up(t; θ)": it does not
    read `yFront`, so no junk value is involved (audit finding GH-L6), and it also implies that the
    level set is bounded.

    Deviations from the paper: the paper states the bound with no assumption on G or s ("valid
    without the assumptions s_∞ < ∞ and dγ_sup < 1"); v1.0.0 assumed G → ∞ and added a limsup
    conjunct that is not part of the theorem.  Both were removed (audit finding GH-L4).
    `CompactInitData` also asks û₀ ≥ η₀ on [0, y_*], which the paper does not need here (harmless
    extra hypothesis).

    Why true as stated: by the `trace` field the initial datum is the L¹_loc initial trace of the
    solution, so the parabolic comparison û ≤ e^{G(t)} v(y, s(t)) with the Neumann heat solution v
    from M₀ 1_{[0,y₀]} applies; for y ≥ y₀, v ≤ (M₀/2) erfc((y - y₀)/(2√s)) ≤ (M₀/2) e^{-(y-y₀)²/(4s)}.
    The v1.0.0 counterexample (a solution started from 1_{[0,100]} with its t = 0 value replaced
    by a narrow step) is no longer a solution: its t ↓ 0 limit differs from its t = 0 value on a
    set of positive measure, so it has no initial trace (`not_HasInitialTrace_of_tendsto_ne`).

    *Proved:* `fkpp_heat_upper_1d_proof` (HeatUpper.lean): `radial_max_principle`
    (MaxPrinciple.lean) applied to û − e^{G(t)} v(y, s(t)), with v the explicit Neumann heat
    solution from M₀ 1_{[0,y₀]}; the erfc bound and the level-θ case are proved, not assumed. -/
theorem fkpp_heat_upper_1d (L : GrowthLaw) (sol : FKPPSol L 1)
    (init : CompactInitData (fun y => sol.uHat y 0)) {θ : ℝ} (hθ : 0 < θ) :
    (∀ t > 0, ∀ y ≥ init.y0,
      sol.uHat y t ≤ init.M0 / 2 * Real.exp (L.G t - (y - init.y0) ^ 2 / (4 * L.s t))) ∧
    (∀ t > 0, ∀ y > init.y0 + Real.sqrt (4 * L.s t * (L.G t + Real.log (init.M0 / (2 * θ)))),
      sol.uHat y t < θ) := by
  exact fkpp_heat_upper_1d_proof L sol init hθ

/-- **[3/15] rev3 Theorem (sat-speed), Lagrangian part, eq:sat-speed-2 (tex:373-378).**
    If g(t) ↑ g_∞ < ∞ and γ(t) → 0, then for every θ ∈ (0, 1) and compactly supported non-trivial
    data, the θ-level set is eventually non-empty and bounded, and y_f(t; θ) / t → 2 / g_∞.
    (The physical statement x_f(t; θ)/t → 2 is derived in `goal1_thm_sat_phys`.)

    Why true as stated: hypotheses are those of the paper (g non-decreasing with g(0) = 1 is built
    into `GrowthLaw`; 0 ≤ û₀ ≤ M₀ 1_{[0,y₀]}, û₀ ≥ η₀ 1_{[0,y_*]} is `CompactInitData`).  The
    `FrontWellDefined` conjunct is implied by the paper's proof (lower bound: û ≥ θ near the origin
    for large t; upper heat bound: û(·, t) → 0 as y → ∞), so the limit is about the genuine y_f
    and not about the junk value 0 (audit finding GH-L6).  The v1.0.0 refutation (Z ≡ 0 for t > 0)
    is not a solution: `trace` forces Z(·, t) → u₀ in L¹_loc, and u₀ ≥ η₀ on [0, y_*].

    *Proved:* `fkpp_saturating_speed_1d_proof` (SatSpeed.lean): upper bound from lemma 1; lower
    bound in three stages: an explicit Gaussian lower bound at a fixed time (in place of the
    paper's strong-maximum-principle step), a tilted cosine (Dirichlet eigenfunction)
    subsolution on a moving interval through `fkpp_moving_lower` (MovingMP.lean), and a
    logistic-amplitude cosine window that lifts û above θ.  `hgInf` is redundant (see header). -/
theorem fkpp_saturating_speed_1d (L : GrowthLaw) (sol : FKPPSol L 1)
    (init : CompactInitData (fun y => sol.uHat y 0))
    {gInf : ℝ} (hgInf : 1 ≤ gInf) (hg : Tendsto L.g atTop (𝓝 gInf))
    (hγ : Tendsto L.gamma atTop (𝓝 0))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (∀ᶠ t in atTop, FrontWellDefined sol.uHat t θ) ∧
    Tendsto (fun t => yFront sol.uHat t θ / t) atTop (𝓝 (2 / gInf)) := by
  exact fkpp_saturating_speed_1d_proof L sol init hgInf hg hγ hθ0 hθ1

/-- **[4/15] rev3 Theorem (washout-dichotomy)(a), Fisher–KPP case, eq:general-washout
    (tex:237-241).**  For d ≥ 1 and any bounded non-negative classical solution of d-dimensional
    growing-host Fisher–KPP with 0 ≤ û₀ ≤ m₀ (m₀ > 0),
      û(y, t) ≤ m₀ e^{G_d(t)} / (1 + m₀ ∫₀ᵗ e^{G_d(τ)} dτ)   for all y ≥ 0, t ≥ 0.

    Deviation: v1.0.0 allowed d = 0; the paper fixes d ≥ 1, now required (`hd`).  The Colson case
    of the paper's part (a) is not formalized.

    Why true as stated: the right side m(t) solves m' = (1 - dγ)m - m², m(0) = m₀, and is a
    spatially constant supersolution; since `trace` makes û(·, 0) the L¹_loc initial trace,
    (û(·, ε) - m(ε))₊ → 0 in L¹_loc as ε ↓ 0 and the maximum principle for bounded classical
    solutions gives û ≤ m.  The v1.0.0 refutation (û = 0 at t = 0, the steady state 1 for t > 0)
    has no initial trace (`not_FKPPSol_decoupled`).

    *Proved:* `ode_washout_ceiling_proof` (Comparison.lean): `radial_max_principle`
    (MaxPrinciple.lean) applied to û − m(t), with the initial trace from `sol.trace`. -/
theorem ode_washout_ceiling (L : GrowthLaw) (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d)
    {m0 : ℝ} (hm0 : 0 < m0) (hinit : ∀ y ≥ 0, sol.uHat y 0 ≤ m0) :
    ∀ y ≥ 0, ∀ t ≥ 0,
      sol.uHat y t ≤
        m0 * Real.exp (L.Gd d t) / (1 + m0 * ∫ τ in (0 : ℝ)..t, Real.exp (L.Gd d τ)) := by
  exact ode_washout_ceiling_proof L d hd sol hm0 hinit

/-- **[5/15] rev3 Theorem (colson-L2-d), eq:colson-L2-d (tex:628-634).**
    For a classical bounded non-negative radial solution of d-dimensional Colson (Case M1 or M2,
    κ ≥ 0; 0 ≤ M̂ ≤ 1 is part of `ColsonSol`) with supp N̂₀ ⊂ [0, y₀] and finite radial L²-energy
    uniformly on bounded time intervals,
      ∫_{y₀ + r}^∞ N̂(y, t)² y^{d-1} dy ≤ ‖N̂₀‖²_{L²_rad} · exp(2 G_d(t) - r² / (2 s(t))).

    Hypotheses `hL2` (integrability for every t ≥ 0) and `hE` (a bound uniform on [0, T] for every
    T) together are exactly the paper's finite-energy hypothesis sup_{t∈[0,T]} ‖N̂(·,t)‖_{L²} < ∞.
    v1.0.0 had only `hL2` (audit finding GH-L4).  Both are needed in Lean: a Bochner integral of a
    non-integrable function is 0, so `hE` alone would be vacuous.  No weighted integrability is
    needed: the paper's proof (tex:1343-1359) uses the truncated weight
    e^{2λ min(y - y₀, K)} χ_R(y)², Grönwall on [0, t], R → ∞ (using `hE`) and then K → ∞.

    Why true as stated: `N_trace` (L¹_loc convergence, N̂ bounded) makes the truncated energy
    E_{R,K}(t) (compactly supported weight) continuous at t = 0 with E_{R,K}(0) ≤ ‖N̂₀‖²
    (supp N̂₀ ⊂ [0, y₀] by `hsupp`); `cont_My` (up to y = 0) makes the divergence form
    ∂_y(y^{d-1}(1 - M̂)∂_y N̂) of the tumour equation integrable on [0, 2R].  The v1.0.0 refutation
    (N̂ set to 0 at t = 0 only) has no initial trace, since N̂(·, t) ↛ 0 in L¹_loc.

    *Proved:* `colson_weighted_L2_ceiling_proof` (ColsonL2.lean): weighted energy identity with
    the truncated exponential weight, Grönwall, then R → ∞ and K → ∞, as in the paper (no
    maximum principle).  `hκ` and `hN0` are not used. -/
theorem colson_weighted_L2_ceiling (L : GrowthLaw) (d : ℕ) (hd : 0 < d) (κ : ℝ) (hκ : 0 ≤ κ)
    (model : MatrixModel) (sol : ColsonSol L d κ model)
    {y0 N0L2sq : ℝ} (hy0 : 0 < y0) (hN0 : 0 ≤ N0L2sq)
    (hsupp : ∀ y > y0, sol.NHat y 0 = 0)
    (hL2 : ∀ t ≥ 0, IntegrableOn (fun y => (sol.NHat y t) ^ 2 * y ^ (d - 1)) (Ioi 0))
    (hE : ∀ T ≥ 0, ∃ E : ℝ, ∀ t ∈ Icc (0 : ℝ) T,
      (∫ y in Ioi (0 : ℝ), (sol.NHat y t) ^ 2 * y ^ (d - 1)) ≤ E)
    (hL2init : (∫ y in Ioi (0 : ℝ), (sol.NHat y 0) ^ 2 * y ^ (d - 1)) = N0L2sq) :
    ∀ r > 0, ∀ t > 0,
      (∫ y in Ioi (y0 + r), (sol.NHat y t) ^ 2 * y ^ (d - 1)) ≤
        N0L2sq * Real.exp (2 * L.Gd d t - r ^ 2 / (2 * L.s t)) := by
  exact colson_weighted_L2_ceiling_proof L d hd κ hκ model sol hy0 hN0 hsupp hL2 hE hL2init

/-! ## Front shape, width lower bound, and Colson breakthrough -/

/-- **[6/15] rev3 Theorem (bern-sup), eq:bern-sup (tex:422-427).**
    If 0 ≤ û₀ ≤ v₀ and v ≥ 0 solves the Neumann heat equation ∂_s v = ∂_{yy} v with v(·, 0) = v₀,
    then û(y, t) ≤ e^{G(t)} v(y, s(t)) / (1 + I(t) v(y, s(t))), I(t) = ∫₀ᵗ e^{G(τ)} dτ.
    (`RadialHeatSol 1` additionally requires v bounded, a harmless restriction.)

    Why true as stated: w̄ = e^G v/(1 + I v) is a supersolution (diffusive defect
    2 I e^G v_y² / (g²(1 + I v)³) ≥ 0), w̄(·, 0) = v₀ ≥ û₀ (`hv_init`), and both `sol.trace` and
    `heat.trace` make the t = 0 values the L¹_loc initial traces, so bounded comparison applies.
    The v1.0.0 refutation (heat v = 2 at s = 0 and 0 for s > 0) has no initial trace.

    *Proved:* `fkpp_bernoulli_supersol_proof` (Bernoulli.lean): `radial_max_principle`
    (MaxPrinciple.lean) applied to û − e^G v/(1 + I v). -/
theorem fkpp_bernoulli_supersol (L : GrowthLaw) (sol : FKPPSol L 1)
    (heat : RadialHeatSol 1) (hv_init : ∀ y ≥ 0, sol.uHat y 0 ≤ heat.v y 0) :
    ∀ y ≥ 0, ∀ t ≥ 0,
      sol.uHat y t ≤
        Real.exp (L.G t) * heat.v y (L.s t) /
          (1 + (∫ τ in (0 : ℝ)..t, Real.exp (L.G τ)) * heat.v y (L.s t)) := by
  exact fkpp_bernoulli_supersol_proof L sol heat hv_init

/-- **[7/15] rev3 Corollary (width)(b), eq:asymp-width (tex:472-475), via Theorem (loggrad).**
    For bounded non-increasing compactly supported data with û₀ ≥ η₀ on [0, y_*], G(t) → ∞,
    0 < θ₁ < θ₂ < 1 - γ_sup, in either the s_∞ < ∞ regime or the saturating regime
    (g → g_∞ < ∞ with γ → 0): both level sets are eventually non-empty and bounded, and
      liminf_{t → ∞} λ_eff(t) · W_x(t; θ₁, θ₂) ≥ ln(θ₂ / θ₁).

    The paper's corollary assumes "y_f(t; θ₂) > 0 for all sufficiently large t" and states that
    this holds in exactly these two regimes (tex:472); `hregime` encodes the two regimes.
    v1.0.0 omitted the regime and so also covered g → ∞ with s_∞ = ∞, which the paper lists as
    OPEN (status of results, tex:1106) (audit finding GH-L4).

    Why true as stated: in each regime the cited theorems (unbdd-spread (c), resp. sat-speed) give
    û ≥ θ₂ near the origin for large t, so the θ₂- and θ₁-level sets are non-empty; the heat
    upper bound (lemma 1) bounds them; then the log-gradient bound integrates between the genuine
    fronts.  The v1.0.0 refutation (Z ≡ 0 for t > 0, width 0) has no initial trace; the junk value
    `yFront = 0` cannot enter because `FrontWellDefined` is asserted (audit finding GH-L6).

    *Proved:* `fkpp_log_gradient_bound_proof` (LogGrad.lean), from `LogGrad.loggrad_finite`
    (LogGradMP.lean): a two-point maximum principle showing that y ↦ û(y, t) e^{y²/(4 s(t))} is
    non-decreasing for every bounded non-negative classical Neumann solution (C^{2,1} only; no
    monotone data, positivity or C^{3,1} regularity), an integrated form of the upper half of
    Theorem (loggrad), used in place of the paper's maximum principle for
    w = ∂_y ln û + y/(2 s(t)).  Front well-definedness comes from lemma 13 or lemma 3 (by regime),
    the upper front bound from lemma 1.  `hmono0` is not used (the paper states Theorem (loggrad)
    for non-increasing data; its argument for the upper half does not use monotonicity). -/
theorem fkpp_log_gradient_bound (L : GrowthLaw) (sol : FKPPSol L 1)
    (init : CompactInitData (fun y => sol.uHat y 0))
    (hmono0 : AntitoneOn (fun y => sol.uHat y 0) (Ici 0))
    (hregime : (∃ sInf : ℝ, Tendsto L.s atTop (𝓝 sInf)) ∨
      (∃ gInf : ℝ, Tendsto L.g atTop (𝓝 gInf) ∧ Tendsto L.gamma atTop (𝓝 0)))
    (hG : Tendsto L.G atTop atTop)
    {γSup : ℝ} (hγSup : γSup < 1) (hγ : ∀ᶠ t in atTop, L.gamma t ≤ γSup)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ12 : θ₁ < θ₂) (hθ₂ : θ₂ < 1 - γSup) :
    (∀ᶠ t in atTop, FrontWellDefined sol.uHat t θ₁ ∧ FrontWellDefined sol.uHat t θ₂) ∧
    ∀ ε > 0, ∀ᶠ t in atTop,
      Real.log (θ₂ / θ₁) - ε ≤ lamEff L t * widthX L sol.uHat t θ₁ θ₂ := by
  exact fkpp_log_gradient_bound_proof L sol init hmono0 hregime hG hγSup hγ hθ₁ hθ12 hθ₂

/-- **[8/15] rev3 Theorem (colson-break)(b), eq:colson-lb (tex:667-671).**
    Colson Case M1, κ > 0, m̄ ∈ [0, 1), d ≥ 1, s_∞ < ∞, d γ_sup < 1, 0 ≤ M̂₀ ≤ m̄,
    η₀ 1_{[0,y_*]} ≤ N̂₀ ≤ M₀ 1_{[0,y₀]}: for every θ ∈ (0, 1 - d γ_sup) there is c > 0 such that,
    for arbitrarily large t, some y ≥ c √(s(t) G_d(t)) has N̂(y, t) ≥ θ.

    This level-set form is equivalent to the paper's limsup_{t→∞} y_f(t; θ)/√(s G_d) ≥ c̲ > 0
    (take c = c̲/2; conversely the existence of such y gives y_f ≥ c √(s G_d) with the paper's
    convention, whether or not the level set is bounded), and it does not read `yFront`, so the
    junk value 0 of an unbounded level set cannot make it false (audit finding GH-L6).
    v1.0.0 assumed κ ≥ 0; the paper assumes κ > 0 (tex:656), now required (audit finding GH-L4).

    Why true as stated: hypotheses are the paper's.  `N_trace`/`M_trace` give the initial traces
    used (in the paper) for the Aronson lower bound at t₁ = 1 and M̂ ≤ m̄ for all t (M̂ is
    non-increasing in t); `cont_My` up to y = 0 gives the divergence form used in the paper's
    log-energy identity (the Lean proof works on windows away from y = 0 and does not need it).  The v1.0.0
    refutation (N̂ = Z, 0 for t > 0) has no initial trace, since N̂₀ ≥ η₀ on [0, y_*].

    *Proved:* `colson_log_energy_break_proof` (ColsonBreak.lean): the logarithmic energy
    inequality (part (a), ColsonBreakEnergy.lean) on windows [y_c - 1, y_c + 1] with the
    unnormalised weight y^{d-1}(1 - (y - y_c)²)², and the contradiction lemma
    (lem:log-contradict, tex:1366).  The positive lower bound at the seed time comes from a
    moving bump in the adapted coordinate Z = ∫₀^y (1 - M̂)⁻¹ (ColsonBreakZ.lean,
    ColsonBreakGauss.lean, with the drift maximum principle of ColsonBreakMP.lean) instead of an
    Aronson bound.  `hmb0` and `hθ0` are not used, and κ > 0 is used only as κ ≥ 0. -/
theorem colson_log_energy_break (L : GrowthLaw) (d : ℕ) (hd : 0 < d)
    {κ mb : ℝ} (hκ : 0 < κ) (hmb0 : 0 ≤ mb) (hmb1 : mb < 1)
    (sol : ColsonSol L d κ .M1)
    (init : CompactInitData (fun y => sol.NHat y 0))
    (hM0 : ∀ y ≥ 0, sol.MHat y 0 ≤ mb)
    {sInf γSup : ℝ} (hs : Tendsto L.s atTop (𝓝 sInf))
    (hγSup : (d : ℝ) * γSup < 1) (hγ : ∀ᶠ t in atTop, L.gamma t ≤ γSup)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 - (d : ℝ) * γSup) :
    ∃ c > 0, ∀ T ≥ 0, ∃ t ≥ T, ∃ y ≥ c * Real.sqrt (L.s t * L.Gd d t), θ ≤ sol.NHat y t := by
  exact colson_log_energy_break_proof L d hd hκ hmb0 hmb1 sol init hM0 hs hγSup hγ hθ0 hθ1

/-! ## Non-existence of exact waves and Case M2 dilution -/

/-- **[9/15] rev3 Theorem (no-exact), eq:stat-ode (tex:532-538).**
    For any d ≥ 1, γ₀ > 0, c₀ ∈ ℝ, m̄ ∈ [0, 1) and C¹ matrix profile with 0 ≤ M ≤ m̄, the
    stationary co-moving equation
      ((1 - M(z)) Φ'(z))' + (c₀ - γ₀ z) Φ'(z) + Φ(z)(1 - d γ₀ - Φ(z)) = 0
    admits no bounded non-trivial non-negative C² solution with Φ(+∞) = 0.  (The half-line
    Neumann variant is not encoded.)

    Why true as stated: the statement involves no initial data, so GH-L1 never affected it (the
    audit lists it as true and sketches a proof: with p = (1 - M)Φ', ψ' = (c₀ - γ₀ z)/(1 - M),
    q = p e^ψ satisfies q' = -Φ(1 - dγ₀ - Φ)e^ψ; boundedness forces q(±∞) = 0, and a sign /
    uniqueness argument gives Φ ≡ 0).  `M_bounds` holds on all of ℝ with m̄ < 1, so 1 - M ≥ 1 - m̄ > 0.

    *Proved:* `no_stationary_comoving_proof` (NoExact.lean): integrating-factor identity and
    ODE uniqueness (Mathlib's `ODE_solution_unique_of_mem_Ioo`).  `hd` and `hmb0` are not used. -/
theorem no_stationary_comoving {d : ℕ} (hd : 0 < d) {γ₀ c₀ mb : ℝ}
    (hγ₀ : 0 < γ₀) (hmb0 : 0 ≤ mb) (hmb1 : mb < 1) :
    IsEmpty (StationaryComovingProfile d γ₀ c₀ mb) := by
  exact no_stationary_comoving_proof hd hγ₀ hmb0 hmb1

/-- **[11/15] rev3 Theorem (case-m2)(a), eq:m2-exact (tex:778-781).  PROVED in this file.**
    For d-dimensional Colson Case M2 with κ ≥ 0 and M̂₀ ≤ m̄, M̂(y, t) ≤ m̄ · g(t)^{-d} for all
    y ≥ 0 and t ≥ 0.  (The paper assumes κ > 0; the argument needs only κ ≥ 0.)

    Proof: along each ray y ≥ 0, f(t) := g(t)^d M̂(y, t) is continuous on [0, ∞) (at t = 0 by
    `M_trace`, the v1.1.0 trace field, and for t > 0 by `hasDeriv_Mt`; the trace is exactly what
    v1.0.0 lacked, cf. the audit's refutation with M̂ = 0 at t = 0 and 1/2 for t > 0) and, by the Case M2 matrix ODE, f'(t) = -κ N̂ f ≤ 0 for t > 0.
    Hence f(t) ≤ f(0) = M̂(y, 0) ≤ m̄. -/
theorem colson_m2_dilution_bound (L : GrowthLaw) (d : ℕ) {κ mb : ℝ} (hκ : 0 ≤ κ)
    (sol : ColsonSol L d κ .M2) (hM0 : ∀ y ≥ 0, sol.MHat y 0 ≤ mb) :
    ∀ y ≥ 0, ∀ t ≥ 0, sol.MHat y t ≤ mb / (L.g t) ^ d := by
  intro y hy t ht
  set f : ℝ → ℝ := fun τ => (L.g τ) ^ d * sol.MHat y τ with hf_def
  have hMc : ContinuousOn (fun τ => sol.MHat y τ) (Ici 0) := by
    intro τ hτ
    rcases (Set.mem_Ici.mp hτ).eq_or_lt with h0 | hpos
    · subst h0
      exact continuousWithinAt_Ioi_iff_Ici.mp (sol.M_trace y hy)
    · exact (sol.hasDeriv_Mt y hy τ hpos).continuousAt.continuousWithinAt
  have hfc : ContinuousOn f (Ici 0) := (L.g_continuousOn.pow d).mul hMc
  have hderiv : ∀ τ > 0, HasDerivAt f (-(κ * sol.NHat y τ) * f τ) τ := by
    intro τ hτ
    have hgpos := L.g_pos τ hτ.le
    have h1 : HasDerivAt (fun x => (L.g x) ^ d) ((d : ℝ) * (L.g τ) ^ (d - 1) * L.g' τ) τ :=
      (L.hasDeriv τ hτ.le).fun_pow d
    have h2 := sol.hasDeriv_Mt y hy τ hτ
    have hode : sol.MHat_t y τ =
        -(d : ℝ) * L.gamma τ * sol.MHat y τ - κ * sol.MHat y τ * sol.NHat y τ :=
      sol.matrix_ode y hy τ hτ
    have hpow : (d : ℝ) * (L.g τ) ^ (d - 1) * L.g' τ =
        (d : ℝ) * (L.g τ) ^ d * (L.g' τ / L.g τ) := by
      rcases Nat.eq_zero_or_pos d with hd0 | hdpos
      · simp [hd0]
      · have hsplit : (L.g τ) ^ d = (L.g τ) ^ (d - 1) * L.g τ := by
          rw [← pow_succ]
          congr 1
          omega
        have hgg : L.g τ * (L.g' τ / L.g τ) = L.g' τ := by
          rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hgpos.ne', mul_one]
        rw [hsplit]
        calc (d : ℝ) * (L.g τ) ^ (d - 1) * L.g' τ
            = (d : ℝ) * (L.g τ) ^ (d - 1) * (L.g τ * (L.g' τ / L.g τ)) := by rw [hgg]
          _ = (d : ℝ) * ((L.g τ) ^ (d - 1) * L.g τ) * (L.g' τ / L.g τ) := by ring
    have key : (d : ℝ) * (L.g τ) ^ (d - 1) * L.g' τ * sol.MHat y τ +
        (L.g τ) ^ d * sol.MHat_t y τ =
          -(κ * sol.NHat y τ) * ((L.g τ) ^ d * sol.MHat y τ) := by
      rw [hode, hpow, GrowthLaw.gamma]
      ring
    exact (h1.fun_mul h2).congr_deriv key
  have hanti : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hfc
    · intro τ hτ
      rw [interior_Ici] at hτ
      exact (hderiv τ (Set.mem_Ioi.mp hτ)).differentiableAt.differentiableWithinAt
    · intro τ hτ
      rw [interior_Ici] at hτ
      have hτ' : 0 < τ := Set.mem_Ioi.mp hτ
      rw [(hderiv τ hτ').deriv]
      have hN := sol.N_nonneg y hy τ (le_of_lt hτ')
      have hM := sol.M_nonneg y hy τ (le_of_lt hτ')
      have hgd : 0 < (L.g τ) ^ d := pow_pos (L.g_pos τ (le_of_lt hτ')) d
      have hk : 0 ≤ κ * sol.NHat y τ := mul_nonneg hκ hN
      have hfτ : 0 ≤ f τ := mul_nonneg hgd.le hM
      nlinarith
  have h0 : f t ≤ f 0 := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have hf0 : f 0 = sol.MHat y 0 := by simp [hf_def, L.g_zero]
  have hgt : 0 < (L.g t) ^ d := pow_pos (L.g_pos t ht) d
  have hft : f t = (L.g t) ^ d * sol.MHat y t := rfl
  rw [le_div_iff₀ hgt, mul_comm]
  have hb := hM0 y hy
  linarith

/-! ## Radial d-dimensional fronts, critical decay, and Allee contrast -/

/-- **[12/15] rev3 Lemma (bernoulli-sub), eq:bernoulli-sub (tex:219-224).**
    For d ≥ 1, bounded radial data 0 ≤ û₀ ≤ A (A > 0) and v solving the d-dimensional radial heat
    equation with v(·, 0) = û₀,
      û(y, t) ≥ e^{G_d(t)} v(y, s(t)) / (1 + A ∫₀ᵗ e^{G_d(τ)} dτ).
    (`RadialHeatSol d` requires v bounded, as the paper's maximum-principle step uses.)

    Why true as stated: the right side u̲ is a subsolution (defect e^{2G_d} v (v - A)/D² ≤ 0 since
    0 ≤ v ≤ A), u̲(·, 0) = û₀ by `hv_init`, and `sol.trace`, `heat.trace` make the t = 0 values the
    L¹_loc initial traces, so bounded comparison applies.  The v1.0.0 refutation (heat v = 0 at
    s = 0 and 1 for s > 0) has no initial trace.

    *Proved:* `fkpp_bernoulli_subsol_d_proof` (Bernoulli.lean): `radial_max_principle`
    (MaxPrinciple.lean), first for the heat equation (v ≤ A), then for û against the
    subsolution. -/
theorem fkpp_bernoulli_subsol_d (L : GrowthLaw) (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d)
    {A : ℝ} (hA : 0 < A) (hinit : ∀ y ≥ 0, sol.uHat y 0 ≤ A)
    (heat : RadialHeatSol d) (hv_init : ∀ y ≥ 0, heat.v y 0 = sol.uHat y 0) :
    ∀ y ≥ 0, ∀ t ≥ 0,
      Real.exp (L.Gd d t) * heat.v y (L.s t) /
        (1 + A * ∫ τ in (0 : ℝ)..t, Real.exp (L.Gd d τ)) ≤ sol.uHat y t := by
  exact fkpp_bernoulli_subsol_d_proof L d hd sol hA hinit heat hv_init

/-- **[13/15] rev3 Theorem (unbdd-spread)(c), eq:exact-limit-d (tex:361-364).**
    If s(t) → s_∞ < ∞ and d γ_sup < 1 (encoded as γ(t) ≤ γ_sup eventually, d γ_sup < 1), then for
    every θ ∈ (0, 1 - d γ_sup) and compactly supported non-trivial radial data, the θ-level set is
    eventually non-empty and bounded and y_f(t; θ) / √(4 s(t) G_d(t)) → 1.

    Why true as stated: hypotheses are the paper's (`CompactInitData` is 0 ≤ û₀ ≤ M₀ 1_{[0,y₀]},
    û₀ ≥ η₀ 1_{[0,y_*]}).  `FrontWellDefined` follows from the paper's parts (a) and (b), so the
    limit is about the genuine y_f (audit finding GH-L6).  The v1.0.0 refutation (Z ≡ 0 for t > 0)
    has no initial trace, since û₀ ≥ η₀ on [0, y_*].

    *Proved:* `fkpp_spreading_d_proof` (Spreading.lean): upper bound by comparison with an
    explicit radial Gaussian supersolution (SpreadUpper.lean); lower bound by radial half-line
    subsolutions with the drift (d - 1)/y absorbed, first a tilted moving C² bump, then a
    stationary bump times a Bernoulli amplitude (SpreadBump.lean, SpreadLower.lean), both
    through `Spread.compare_general` (SpreadCompare.lean).  This replaces the paper's
    d-dimensional heat-kernel bound and off-centre Dirichlet-ball eigenfunction (no Bessel zeros
    are needed). -/
theorem fkpp_spreading_d (L : GrowthLaw) (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d)
    (init : CompactInitData (fun y => sol.uHat y 0))
    {sInf γSup : ℝ} (hs : Tendsto L.s atTop (𝓝 sInf))
    (hγSup : (d : ℝ) * γSup < 1) (hγ : ∀ᶠ t in atTop, L.gamma t ≤ γSup)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 - (d : ℝ) * γSup) :
    (∀ᶠ t in atTop, FrontWellDefined sol.uHat t θ) ∧
    Tendsto (fun t => yFront sol.uHat t θ / Real.sqrt (4 * L.s t * L.Gd d t)) atTop (𝓝 1) := by
  exact fkpp_spreading_d_proof L d hd sol init hs hγSup hγ hθ0 hθ1

/-- **[14/15] rev3 Theorem (sat-radial)(b), eq:log-delay-d and eq:radial-phi2-conv
    (tex:398-406).**  Under g(t) ↑ g_∞ < ∞ with ∫₀^∞ (g_∞ - g(t)) dt < ∞ and radial data
    0 ≤ û₀ ≤ 1_{[0,y₀]} with û₀ ≥ η₀ > 0 on [0, y_*] (`CompactInitData` with M₀ ≤ 1; narrower than
    the paper's û₀ ≢ 0, see Deviation below), in every dimension d ≥ 1:
    (i)   sup_{r ≥ 0} |u(r, t) - Φ₂(r - r_f(t; 1/2))| → 0  (`CoherenceC2StarAt` with the shift
          r_f(t; 1/2) = `xFront L sol.uHat t (1/2)` prescribed by the paper);
    (ii)  for every θ ∈ (0, 1): the θ-level set is eventually non-empty and bounded, and
          r_f(t; θ) = 2t - ((d+2)/2) ln t + O(1);
    (iii) for 0 < θ₁ < θ₂ < 1, W_r(t; θ₁, θ₂) → Φ₂⁻¹(θ₁) - Φ₂⁻¹(θ₂) (written with z_i such that
          Φ₂(z_i) = θ_i; Φ₂ is strictly decreasing, so z_i is unique).
    NOT CLAIMED: the sharp additive constant (conditional/conjectural in rev3, see
    `SharpAdditiveShiftConjecture`).

    Changes from v1.0.0: the shift in (i) was unconstrained (`CoherenceC2Star`), which every
    solution with sup û(·, t) → 0 satisfies (audit finding GH-L5); `FrontWellDefined` added in
    (ii) (GH-L6); (iii) is new (it was listed as not formalized).

    Deviation: `CompactInitData` asks û₀ ≥ η₀ > 0 on [0, y_*]; the paper assumes only û₀ ≢ 0 (a
    harmless restriction, kept so that one data structure serves all lemmas).

    Why true as stated: the hypotheses are the paper's, except that the datum must be bounded below
    by η₀ > 0 near the origin (narrower); the t = 0 trace is tied to the solution by
    `trace`, so the v1.0.0 refutation (Z ≡ 0 for t > 0, x_f = junk 0) is not a solution, and in any
    case (ii) now asserts that the fronts are genuine.  (iii) follows from (i) and strict
    monotonicity of Φ₂, as the paper notes at the end of the proof (tex:1197).

    *Proved:* `fkpp_sat_radial_d_proof` (SatRadialFinal.lean).  Route: multiplicative sandwich
    reduction to the static radial Fisher–KPP equation Z_σ = Z_rr + ((d-1)/r) Z_r + Z - Z²
    (eq:d-sandwich; SatRadialReduce, SatRadialSandwich, SatRadialClock, SatRadialStatic);
    existence of the static solution Z with Z(·, 0) = û(·/g_∞, t₀) by a Duhamel/Picard
    construction in ℝ^d, with interior estimates proved from that construction (SatExist*,
    SatEst*; no Schauder theorem is assumed); logarithmic Bramson bounds, saturation behind and
    the two-sided exponential tail for Z by explicit barriers of
    Hamel–Nolen–Roquejoffre–Ryzhik / Roquejoffre–Rossi–Roussier-Michon type (SatBramson*,
    SatBridge*; the paper instead sandwiches compactly supported data and cites RRRM 2019);
    compactness of the translates by Arzelà–Ascoli, and a Liouville lemma for entire
    Fisher–KPP solutions in the spirit of [HNRR 2013, Lemma 4.1], proved by a strip minimum
    principle and a uniform-slope argument with the half-line Dirichlet heat kernel (SatConv*,
    SatLiou*).  `hgInf` is redundant (see header). -/
theorem fkpp_sat_radial_d (L : GrowthLaw) (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d)
    (init : CompactInitData (fun y => sol.uHat y 0)) (hM0 : init.M0 ≤ 1)
    (W : CriticalKPPWave)
    {gInf : ℝ} (hgInf : 1 ≤ gInf) (hg : Tendsto L.g atTop (𝓝 gInf))
    (hint : IntegrableOn (fun t => gInf - L.g t) (Ici 0)) :
    CoherenceC2StarAt L sol.uHat W (fun t => xFront L sol.uHat t (1 / 2)) ∧
    (∀ θ, 0 < θ → θ < 1 →
      (∀ᶠ t in atTop, FrontWellDefined sol.uHat t θ) ∧
      ∃ C > 0, ∀ᶠ t in atTop,
        |xFront L sol.uHat t θ - (2 * t - ((d : ℝ) + 2) / 2 * Real.log t)| ≤ C) ∧
    (∀ θ₁ θ₂ z₁ z₂, 0 < θ₁ → θ₁ < θ₂ → θ₂ < 1 → W.Phi2 z₁ = θ₁ → W.Phi2 z₂ = θ₂ →
      Tendsto (fun t => widthX L sol.uHat t θ₁ θ₂) atTop (𝓝 (z₁ - z₂))) := by
  exact fkpp_sat_radial_d_proof L d hd sol init hM0 W hgInf hg hint

/-- **[15/15] rev3 Proposition (allee)(a) (tex:324), with explicit rate.**
    For the bistable growing-host equation with constant γ ≥ 0 and reaction
    û((û - θ)(1 - û) - dγ), whenever (u - θ)(1 - u) - dγ ≤ -δ < 0 for all u ∈ ℝ, every bounded
    non-negative classical solution with 0 ≤ û₀ ≤ M₀ satisfies û(y, t) ≤ M₀ e^{-δ t}.
    (The paper's (a) is the case δ = dγ - (1 - θ)²/4 > 0; see `goal4_prop_allee_washout`.)

    Why true as stated: w = û - M₀e^{-δt} satisfies ∂_t w ≤ g⁻²Δw - δ w (because û ≥ 0 and the
    reaction factor is ≤ -δ), w(·, 0) ≤ 0 by `hinit`, (w(·, ε))₊ → 0 in L¹_loc by `trace`, and w is
    bounded, so w ≤ 0.  The v1.0.0 refutation (an ODE solution started at 1 for t > 0 with value 0
    at t = 0) has no initial trace.

    More general than the paper (any θ, any δ > 0 with the reaction ≤ −δ); the paper's one-line
    comparison proof (tex:332) covers it unchanged.

    *Proved:* `allee_extinct_comparison_proof` (Comparison.lean): `radial_max_principle`
    (MaxPrinciple.lean) applied to û − M₀e^{−δt}.  δ > 0 (`hδ`) is not used. -/
theorem allee_extinct_comparison {d : ℕ} (hd : 0 < d) {θ γ δ M0 : ℝ} (hγ : 0 ≤ γ)
    (sol : AlleeSol (expGrowth γ hγ) d θ) (hM0 : 0 < M0) (hδ : 0 < δ)
    (hreact : ∀ u, (u - θ) * (1 - u) - (d : ℝ) * γ ≤ -δ)
    (hinit : ∀ y ≥ 0, sol.uHat y 0 ≤ M0) :
    ∀ y ≥ 0, ∀ t ≥ 0, sol.uHat y t ≤ M0 * Real.exp (-δ * t) := by
  exact allee_extinct_comparison_proof hd hγ sol hM0 hδ hreact hinit

/-! ## Statements derived from the ones above (audit finding GH-L7) -/

/-- **[2/15] rev3 Theorem (unbdd-spread)(c), d = 1 (tex:361-364).**  Derived from lemma 13 at
    d = 1 (G is by definition G_1).  Same hypotheses and conclusion as
    lemma 13 with d = 1, including the `FrontWellDefined` conjunct (GH-L6). -/
theorem fkpp_dirichlet_lower_1d (L : GrowthLaw) (sol : FKPPSol L 1)
    (init : CompactInitData (fun y => sol.uHat y 0))
    {sInf γSup : ℝ} (hs : Tendsto L.s atTop (𝓝 sInf)) (hγSup : γSup < 1)
    (hγ : ∀ᶠ t in atTop, L.gamma t ≤ γSup)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 - γSup) :
    (∀ᶠ t in atTop, FrontWellDefined sol.uHat t θ) ∧
    Tendsto (fun t => yFront sol.uHat t θ / Real.sqrt (4 * L.s t * L.G t)) atTop (𝓝 1) := by
  have h := fkpp_spreading_d L 1 one_pos sol init hs (by simpa using hγSup) hγ hθ0
    (by simpa using hθ1)
  exact h

/-- **[10/15] rev3 Theorem (sat-radial)(a), eq:conv-xphys (tex:394-397).**  Derived from lemma 14
    at d = 1 and θ = 1/2 (the delay (d+2)/2 = 3/2).
    Under g(t) ↑ g_∞ < ∞ with ∫₀^∞ (g_∞ - g(t)) dt < ∞ and 0 ≤ û₀ ≤ 1_{[0,y₀]} with û₀ ≥ η₀ > 0 on
    [0, y_*] (narrower than the paper's û₀ ≢ 0):
    sup_{x ≥ 0} |u(x, t) - Φ₂(x - x_f(t; 1/2))| → 0 (shift prescribed, audit finding GH-L5), the
    1/2-level set is eventually non-empty and bounded (GH-L6), and
    x_f(t; 1/2) = 2t - (3/2) ln t + O(1).
    NOT CLAIMED: the sharp additive constant (see `SharpAdditiveShiftConjecture`). -/
theorem fkpp_sat_bramson_1d (L : GrowthLaw) (sol : FKPPSol L 1)
    (init : CompactInitData (fun y => sol.uHat y 0)) (hM0 : init.M0 ≤ 1)
    (W : CriticalKPPWave)
    {gInf : ℝ} (hgInf : 1 ≤ gInf) (hg : Tendsto L.g atTop (𝓝 gInf))
    (hint : IntegrableOn (fun t => gInf - L.g t) (Ici 0)) :
    CoherenceC2StarAt L sol.uHat W (fun t => xFront L sol.uHat t (1 / 2)) ∧
    (∀ᶠ t in atTop, FrontWellDefined sol.uHat t (1 / 2)) ∧
    ∃ C > 0, ∀ᶠ t in atTop,
      |xFront L sol.uHat t (1 / 2) - (2 * t - (3 / 2 : ℝ) * Real.log t)| ≤ C := by
  obtain ⟨hC2, hfront, -⟩ := fkpp_sat_radial_d L 1 one_pos sol init hM0 W hgInf hg hint
  obtain ⟨hwd, C, hC, hev⟩ := hfront (1 / 2) (by norm_num) (by norm_num)
  refine ⟨hC2, hwd, C, hC, ?_⟩
  have h32 : (((1 : ℕ) : ℝ) + 2) / 2 = (3 / 2 : ℝ) := by norm_num
  simpa only [h32] using hev

end GrowingHost

# Changelog: Lean release v1.1.0

Changes from release v1.0.0 to v1.1.0 of the Lean files, `Audit.lean`, `AuditRegression.lean`, `AXIOMS.txt`, `KERNEL-CHECK.txt` and the root `README.md`. The first sections are tagged with the audit finding they answer (findings GH-L1 to GH-L10 of the Lean audit, GH-P15 of the paper audit, REF2 of the second referee round). The last section, "Proofs of all Deep.lean statements", records the Lean proofs added afterwards, which remove every `sorry`; where an earlier line gives a `sorry` count or declaration count, that count is superseded there. The paper folder `paper/` is maintained separately (its own `paper/CHANGELOG-paper.md`) and is not covered here.

Version decision: these proofs are released as part of v1.1.0, not as a new version, because v1.1.0 was never published (v1.0.0 is the only published release). v1.1.0 therefore has 0 `sorry`.

## Changes

- [GH-L1] `Framework.lean`: new `HasInitialTrace u` (for every R > 0: u(·, 0) integrable on [0, R] and ∫₀ᴿ |u(y, t) − u(y, 0)| dy → 0 as t ↓ 0), the L¹_loc initial trace; the header of `Framework.lean` explains why this, and not joint continuity at t = 0, matches the paper's solutions with discontinuous step data (tex:160, 454, 840).
- [GH-L1] `Framework.lean`: `FKPPSol`, `AlleeSol`, `RadialHeatSol` gain `trace : HasInitialTrace …`, `cont` (joint continuity of the solution on [0,∞) × (0,∞)) and `cont_t`/`cont_s`, `cont_y`, `cont_yy` (derivatives continuous on [0,∞) × (0,∞)); `hasDeriv_t`/`hasDeriv_s` now also hold on the axis y = 0.
- [GH-L1] `Framework.lean`: `ColsonSol` gains `N_trace : HasInitialTrace NHat`, `M_trace` (M̂(y, t) → M̂(y, 0) as t ↓ 0 at every y ≥ 0, since M̂ solves an ODE in t at each y), `N_cont`, `M_cont` (joint continuity on [0,∞) × (0,∞)) and continuity of `NHat_t`, `NHat_y`, `NHat_yy`, `MHat_t`, `MHat_y` on [0,∞) × (0,∞); `hasDeriv_Nt` now also holds on y = 0. The matrix ODE is still imposed for t > 0 only (`M_trace` suffices for the integrating-factor argument).
- [GH-L1] `Framework.lean`: new proved theorems `not_HasInitialTrace_of_tendsto_ne` (a bounded function whose pointwise t ↓ 0 limit differs from its t = 0 value on some [0, R] has no initial trace) and `not_FKPPSol_decoupled` (the v1.0.0 counterexample, 0 at t = 0 and the steady state 1 for t > 0, is no longer an `FKPPSol`).
- [GH-L1] New root file `AuditRegression.lean` (not in the library target; `lake env lean AuditRegression.lean`, sorry-free): the v1.0.0 counterexample `jump` of `audit/FalseFromV100.lean` is not an `FKPPSol` (for any growth law and dimension), nor are the audit's step-then-zero `FKPPSol`, decoupled `RadialHeatSol` and decoupled Colson matrix; `oneSol` shows the repaired `FKPPSol` is inhabited.
- [GH-L1] Docstrings of every `sorry` statement in `Deep.lean` now give the paper location (label and line of `growing_host_rev3.tex`), deviations from the paper, and why the statement is true as formalized (which structure field or hypothesis blocks the v1.0.0 counterexample).
- [GH-L2] `Main.lean`: all derived theorems re-derived from the repaired lemmas; header and docstrings state that v1.0.0 versions were false as written. README carries the known-defect paragraph for v1.0.0 (past tense).
- [GH-L3] `Conjectures.lean`: Colson conjectures require 0 ≤ M̂₀ ≤ m̄ everywhere and M̂₀ = m̄ ahead of the tumour; every conclusion reading `yFront` also asserts `FrontWellDefined`.
- [GH-L3] `SharpC3CoherenceConjecture` restricted to exponential or linear growth with non-increasing data, as in rev3 Conjecture (c3).
- [GH-L3] `PushedToPulledTransitionConjecture` now encodes the paper's hypothesis c*(κ, m̄) > c₀(m̄) through `StaticColsonSpeed` (previously it quantified over all m̄).
- [GH-L3] `ColsonM1SaturatingCoherenceConjecture` docstring now says it encodes only the bounded-width (C2) part of Conjecture (p2p)(c); hypotheses on M̂₀ and a `FrontWellDefined` conjunct added.
- [GH-L3] `SharpAdditiveShiftConjecture`: `∃ cStar` replaced by a named constant c_{*,d}, the limit of the front shift in the static clock τ = g∞² s(t) (which equals the paper's lim_{τ₀} c̃_d(τ₀) by eq:d-sandwich), with conclusion c_{*,d} + 2C_g; extended from d = 1 to all d ≥ 1 as in Remark (sharp-cstar) and the status-of-results list.
- [GH-L3, GH-L9] `Conjectures.lean`: `set_option linter.unusedVariables false` removed; unused binders rewritten as plain implications.
- [GH-L4] `fkpp_log_gradient_bound` (lemma 7): new hypothesis `hregime` (s∞ < ∞, or g → g∞ with γ → 0), the two regimes of rev3 Corollary (width)(b) (tex:472); the intermediate regime is OPEN in the paper (tex:1106).
- [GH-L4] `colson_log_energy_break` (lemma 8) and `goal5_thm_target2_exp`: κ ≥ 0 replaced by κ > 0, as in rev3 Theorem (colson-break).
- [GH-L4] `colson_weighted_L2_ceiling` (lemma 5): new hypothesis `hE` (energy bound uniform on [0, T] for every T); with `hL2` this is exactly the paper's finite-energy hypothesis. No weighted integrability is needed (the paper's proof truncates the weight).
- [GH-L4] `fkpp_heat_upper_1d` (lemma 1): now states the paper's erfc bound eq:upper-1d and its level-set consequence for all t > 0; the hypothesis G → ∞ and the limsup conjunct (not in the paper) removed.
- [GH-L4] `ode_washout_ceiling` (lemma 4): hypothesis `0 < d` added (the paper fixes d ≥ 1).
- [GH-L4] `Deep.lean` header: "NONE of the statements below is an open problem" replaced by "each statement is intended to match a result the manuscript presents as proved; deviations are listed in each docstring".
- [GH-L5] `Framework.lean`: new `CoherenceC2StarAt` (uniform convergence to Φ₂ along a prescribed shift). `fkpp_sat_radial_d`, `fkpp_sat_bramson_1d` and `goal3_thm_sat_logistic_benchmark` now use it with the shift x_f(t; 1/2) of rev3 Theorem (sat-radial). The old `CoherenceC2Star` is kept, with a caution docstring, and is no longer used.
- [GH-L5] `fkpp_sat_radial_d` (lemma 14): radial width limit W_r(t; θ₁, θ₂) → Φ₂⁻¹(θ₁) − Φ₂⁻¹(θ₂) added (eq:radial-phi2-conv), previously listed as not formalized.
- [GH-L6] `Framework.lean`: new `FrontWellDefined` (level set non-empty and bounded above); `yFront`, `CoherenceC2`, `CoherenceC3`, `CoherenceC4` docstrings explain the junk value.
- [GH-L6] Lemmas 2, 3, 7, 10, 13, 14 and `goal1_cor_exp`, `goal1_thm_sat_phys`, `goal1_cor_lin`, `goal3_thm_sat_logistic_benchmark` now also conclude `FrontWellDefined` (eventually) for every level they read.
- [GH-L6] Lemma 1, lemma 8 and `goal5_thm_target2_exp` restated as level-set statements that do not read `yFront`.
- [GH-L7] `fkpp_dirichlet_lower_1d` (lemma 2) is now derived from `fkpp_spreading_d` (lemma 13) at d = 1, and `fkpp_sat_bramson_1d` (lemma 10) from `fkpp_sat_radial_d` (lemma 14) at d = 1, θ = 1/2; two `sorry`s removed.
- [GH-L1, GH-L7] `colson_m2_dilution_bound` (lemma 11, Theorem (case-m2)(a)) is now proved in Lean (integrating factor along each ray, using `M_trace` at t = 0 and `hasDeriv_Mt` for t > 0); one more `sorry` removed, and `goal3_thm_case_m2_entry` becomes sorry-free. `Deep.lean` now has 12 `sorry`s (was 15). (Superseded: 0 `sorry`, see the last section.)
- [GH-L9] `goal3_thm_C2_fails_exp` docstring: "Berestycki–Hamel physical coherence (C2)" replaced by "the width-based operational criterion (C2)".
- [GH-L9] `goal3_thm_case_m2_entry` docstring: the bound is unconditional; its static-range interpretation is conditional on the companion paper and not formalized.
- [GH-L9] README sentence on conditional/formal results (README:15) corrected, as also asked in GH-P15: conditional results appear with the companion paper's results as explicit hypotheses (`StaticColsonSpeed`); from Proposition (adjoint) only an algebraic identity is proved.
- [GH-L9] `StaticColsonSpeed` docstring cites [cstar, Corollary 8.7(c)] as the paper does (tex:717) and says it is an assumption.
- [GH-L9] `fkpp_saturating_speed_1d` docstring no longer claims the x_f part (which is `goal1_thm_sat_phys`).
- [GH-L9] New proved lemma `logisticGrowth_benchmark_intSat` (integrable saturation of the logistic benchmark law); the hypothesis `hint` of `goal3_thm_sat_logistic_benchmark` removed.
- [GH-L9] Unused hypotheses removed: `_hγ1` (`goal5_thm_nonexist`), `_hC` (`goal5_thm_target2_exp`), `_hmb`, `_hgInf` (`goal3_thm_case_m2_entry`).
- [GH-L9] `goal4_thm_washout_critical` given a docstring (it had none).
- [GH-L10] `Thresholds.lean`: section heading, file header and docstrings of `hermiteEig` and `hermite_unstable_modes` now say these are arithmetic facts about the closed-form list {1 − (n+1)γ}; the spectral claim is not formalized.
- [GH-L2, GH-P15] README: status section rewritten (known v1.0.0 defect, what v1.1.0 changes, counts, what is and is not verified); module and result tables updated.
- [GH-L8] `Audit.lean`: lists all 109 public theorems and lemmas (new: `logisticGrowth_benchmark_intSat`, `not_HasInitialTrace_of_tendsto_ne`, `not_FKPPSol_decoupled`); each `#print axioms` is wrapped in `#guard_msgs` with the actual output pinned (84 clean, 25 with `sorryAx`), so the file fails if any footprint changes. (Superseded: 1030 declarations, all clean, see the last section.)
- [GH-L1] `Framework.lean`: `ColsonSol` docstring states that its ∂_y M̂ fields force a C¹ matrix datum (as for any classical solution), so the paper's simulations with discontinuous matrix datum m̄ 1_{(y₀, Y_max]} (tex:840) are not covered.
- [GH-L2] README: counts filled in from the real build (8714 jobs; 12 `sorry`; 109 declarations, 84 clean, 25 `sorry`-dependent) and the solution-concept change described. (Superseded: see the last section.)

## Not changed, and why

- [GH-L8] No CI workflow was added: adding `.github/workflows` is a repository decision for the author; with the `#guard_msgs` pins, a local `lake env lean Audit.lean` now fails on any footprint change.
- [GH-L9] The name of `paper/growing_host_rev3_source_with_statements.zip`: `paper/` is maintained separately (its README now explains the name).
- [GH-L4] Lemma 1's extra hypothesis that û₀ ≥ η₀ on [0, y_*] (through `CompactInitData`) was kept: it only restricts the statement, and changing the shared structure would touch other lemmas.
- [GH-L5] The data hypothesis of lemmas 10/14 (`CompactInitData`, which asks a positive lower bound η₀ near 0) is stronger than the paper's û₀ ≢ 0; kept as a harmless restriction.
- [GH-L1] Joint continuity at t = 0 was NOT imposed (an earlier draft did): it would exclude the paper's step data. The L¹_loc trace is used instead (see above).
- [GH-L3] `ColsonM1SaturatingCoherenceConjecture` was not strengthened to uniform convergence to a static Colson wave, because no static Colson wave structure is formalized; its docstring now says so.
- [GH-L3] `SharpAdditiveShiftConjecture` does not define c_{*,d} through the paper's intermediate solutions U_max(·, τ₀) of eq:d-sandwich (that would require formalizing the whole sandwich construction); it uses the equivalent static-clock shift limit and says so.
- Lemmas 6, 12 and 15 keep their v1.0.0 statements: once the structures are repaired they are true as written. Lemma 9 (`no_stationary_comoving`) never involved initial data; its structure was narrowed to the paper's C¹ matrix and C² profile in the second referee round (REF2-S1).
- `CoherenceC2`, `CoherenceC3`, `CoherenceC4` keep their definitions (no `FrontWellDefined` guard): `CoherenceC2` is used only negatively and in one conjecture whose conclusion adds the guard; C3 and C4 are unused.
- The 79 clean v1.0.0 declarations are unchanged in statement and proof (only the Thresholds docstrings changed).

## Correction note and second referee round
- [Correction] README: new section "Correction to v1.0.0" stating what was wrong in v1.0.0, the compiled evidence that v1.0.0 derived `False` (`audit/FalseFromV100.lean`, compiles against tag v1.0.0 only), what v1.1.0 changes and why that removes the problem, and what is not claimed (12 `sorry` steps remain unproved). (Superseded: the 12 steps are now proved; the paragraph "What is not claimed" was rewritten, see the last section.)
- [REF2-S1] `StationaryComovingProfile`: added `M'_cont : Continuous M'` and `Phi''_cont : Continuous Phi''` (M ∈ C¹, Φ ∈ C², as in the paper's Theorem (no-exact)); lemma 9 is no longer stronger than the paper.
- [REF2-S2] `AuditRegression.lean`: non-vacuity witnesses for `RadialHeatSol`, `AlleeSol` and `ColsonSol` (Cases M1 and M2), with helper `trace_const`.
- [REF2-N1] `AuditRegression.lean`: every `#print axioms` pinned with `#guard_msgs`.
- [REF2-N2] `AuditRegression.lean`: added `NHat_stepThenZero_not_ColsonSol` (Colson N̂ decoupled counterexample).
- [REF2-N3] `goal4_thm_washout_supercritical` docstring no longer advertises part (b); points to `goal4_thm_washout_critical`.
- [REF2-N4] Framework.lean header: pointwise/a.e. sentence corrected.
- [REF2-N6] README: AuditRegression declaration count corrected.
- [REF2-N8] `allee_extinct_comparison` docstring: "more general than the paper; same proof".
- Not changed: REF2-N5 (`PushedToPulledTransitionConjecture` scope; documented, unused) and REF2-N7 (narrower data hypotheses in lemmas 1 and 14; documented).

## Proofs of all Deep.lean statements (v1.1.0)

Each proof is a theorem `<name>_proof` in a new module, with exactly the binders and type of the `Deep.lean` statement; `Deep.lean` closes the statement with `exact <name>_proof ...`. No statement of `Deep.lean`, `Main.lean`, `Framework.lean` or `Conjectures.lean` was changed. Every proof was checked in a hostile-referee pass run by an AI agent (a Claude sub-agent): statement equality by `rfl`, axiom footprint, kernel replay with `leanchecker`, comparison with the paper, and a reading of the proof route.

New module groups:
- `MaxPrinciple.lean`: `radial_max_principle`, a comparison principle on [0, ∞) × (0, ∞) for bounded-above radial subsolutions with Neumann condition and an L¹_loc initial trace; `hinit_of_initialTrace`, `hasInitialTrace_of_time`, `hasInitialTrace_of_continuousOn`.
- `Comparison.lean`: proofs of lemmas 4 and 15 from `radial_max_principle`.
- `NoExact.lean`: proof of lemma 9 (integrating factor, ODE uniqueness).
- `Bernoulli.lean`: proofs of lemmas 6 and 12 from `radial_max_principle`.
- `HeatUpper.lean`: explicit Neumann heat solution from M₀ 1_{[0,y₀]} and proof of lemma 1.
- `ColsonL2.lean`: truncated weighted energy argument and proof of lemma 5.
- `MovingMP.lean`: weak maximum principle on moving compact domains (`dirichlet_mp`) and `fkpp_moving_lower`.
- `SatSpeed.lean`: proof of lemma 3 (heat upper bound; explicit Gaussian lower bound; tilted cosine and logistic cosine subsolutions).
- `SpreadCompare.lean`, `SpreadBump.lean`, `SpreadUpper.lean`, `SpreadLower.lean`, `Spreading.lean`: time-shifted comparison (`Spread.compare_general`), C² bump subsolutions with the radial drift absorbed (`Spread.bump_le_sol`), explicit radial Gaussian supersolution, lower-bound stages, and proof of lemma 13.
- `LogGradMP.lean`, `LogGrad.lean`: two-point maximum principle (`LogGrad.loggrad_finite`: y ↦ û(y, t) e^{y²/(4 s(t))} is non-decreasing for every bounded non-negative classical Neumann solution) and proof of lemma 7.
- `ColsonBreakBasic.lean`, `ColsonBreakMP.lean`, `ColsonBreakZ.lean`, `ColsonBreakGauss.lean`, `ColsonBreakEnergy.lean`, `ColsonBreak.lean`: M̂ ≤ m̄ and seed; maximum principle with drift; adapted coordinate Z = ∫₀^y (1 − M̂)⁻¹; Gaussian-type lower bound by a moving Z-bump (`ColsonBreak.gauss_lower`, no Aronson bounds); window log-energy inequality (`ColsonBreak.energy_ineq`, a weaker form of Theorem (colson-break)(a), sufficient for (b)); proof of lemma 8.
- `SatRadialReduce.lean`, `SatRadialSandwich.lean`, `SatRadialClock.lean`, `SatRadialStatic.lean`, `SatRadialFinal.lean`: reduction of lemma 14 to the static radial Fisher–KPP equation (multiplicative sandwich, clock estimates) and final assembly.
- `SatExistDefs.lean`, `SatExistKernel.lean`, `SatExistPicard.lean`, `SatExistGrad.lean`, `SatExistHess.lean`, `SatExistTime.lean`, `SatExistRadial.lean`: existence of a static radial solution (`FKPPSol L1 d`) from continuous data in [0, 1] by a Duhamel/Picard construction in ℝ^d (`SatExist.static_exists`).
- `SatEstKernel.lean`, `SatEstBound.lean`, `SatEstInterp.lean`, `SatEstMain.lean`: interior C^{2,1} bounds and a uniform modulus for the constructed static solution (`SatEst.static_exists_est`, `SatEst.profile_interiorEst`).
- `SatBramsonMP.lean`, `SatBramsonUpper.lean`, `SatBramsonLow1.lean`, `SatBramsonLow2.lean`, `SatBramsonInv.lean`, `SatBramsonBump.lean`, `SatBramsonBehind.lean`, `SatBramsonTail.lean`, `SatBramson.lean`: logarithmic Bramson bounds with delay coefficient (d+2)/2, saturation behind the front and two-sided exponential tail for the static solution with Gaussian-tailed data, by explicit barriers (`SatBramson.static_bramson`).
- `SatBridgeUpper.lean`, `SatBridgeLower.lean`, `SatBridge.lean`: the datum û(·/g∞, t₀) meets the hypotheses of the static Bramson bounds.
- `SatConvPhi.lean`, `SatConvReduce.lean`, `SatConvLimit.lean`, `SatConvAA.lean`, `SatConvCompact.lean`, `SatConvWave.lean`, `SatConvMain.lean`: properties of Φ₂, convergence reduction, Arzelà–Ascoli compactness of the translates (`SatConv.compactness_of_interiorEst`), non-vacuity of `KPPLiouville` for wave translates.
- `SatConvLimit.lean`: new definitions `EntireKPP`, `EntireKPPB` (classical entire solution of U_s = U_zz + U − U², with bounded U_s, U_z for `EntireKPPB`) and `KPPLiouville W` (the Liouville lemma of HNRR 2013, Lemma 4.1, for solutions satisfying `EntireKPPB`, stated as a proposition and then proved).
- `SatLiouMin.lean`, `SatLiouKernel.lean`, `SatLiouGreen.lean`, `SatLiouApprox.lean`, `SatLiouRep.lean`, `SatLiouSlope.lean`, `SatLiouAlpha.lean`, `SatLiouFrame.lean`, `SatLiouMain.lean`: strip minimum principle, half-line Dirichlet heat kernel, Green's identity and representation inequality, uniform asymptotic slope, and the Liouville lemma (`SatLiou.liouville`, `SatLiou.kppLiouville`).
- `GrowingHost.lean`: imports the 65 new modules.

Proved `Deep.lean` statements:
- Lemma 1 `fkpp_heat_upper_1d`: proved (`fkpp_heat_upper_1d_proof`, HeatUpper.lean).
- Lemma 3 `fkpp_saturating_speed_1d`: proved (`fkpp_saturating_speed_1d_proof`, SatSpeed.lean).
- Lemma 4 `ode_washout_ceiling`: proved (`ode_washout_ceiling_proof`, Comparison.lean).
- Lemma 5 `colson_weighted_L2_ceiling`: proved (`colson_weighted_L2_ceiling_proof`, ColsonL2.lean); `hκ`, `hN0` unused.
- Lemma 6 `fkpp_bernoulli_supersol`: proved (`fkpp_bernoulli_supersol_proof`, Bernoulli.lean).
- Lemma 7 `fkpp_log_gradient_bound`: proved (`fkpp_log_gradient_bound_proof`, LogGrad.lean); `hmono0` unused (kept to match the paper).
- Lemma 8 `colson_log_energy_break`: proved (`colson_log_energy_break_proof`, ColsonBreak.lean); `hmb0`, `hθ0` unused, κ > 0 used only as κ ≥ 0.
- Lemma 9 `no_stationary_comoving`: proved (`no_stationary_comoving_proof`, NoExact.lean); `hd`, `hmb0` unused.
- Lemma 12 `fkpp_bernoulli_subsol_d`: proved (`fkpp_bernoulli_subsol_d_proof`, Bernoulli.lean).
- Lemma 13 `fkpp_spreading_d`: proved (`fkpp_spreading_d_proof`, Spreading.lean).
- Lemma 14 `fkpp_sat_radial_d`: proved (`fkpp_sat_radial_d_proof`, SatRadialFinal.lean); `hgInf` redundant.
- Lemma 15 `allee_extinct_comparison`: proved (`allee_extinct_comparison_proof`, Comparison.lean); `hδ` unused.
- Lemmas 2 and 10 (derived from 13 and 14) and all 13 theorems of `Main.lean` are now free of `sorry`; lemma 11 was already proved.
- `Deep.lean` now has 0 `sorry` (v1.0.0: 15); the library has no `sorry` and no custom `axiom`.

Documentation and checks:
- `Deep.lean`: header and docstrings updated (every statement marked proved with its proof module, a "*Proved:*" line giving the Lean route, unused or redundant hypotheses named); statements unchanged.
- `Main.lean`: header updated (all 13 theorems proved, axiom footprints pinned).
- `Audit.lean` regenerated by a script: all 1030 public theorems and lemmas of the library (70 modules), each `#print axioms` pinned with `#guard_msgs`; every footprint is `[propext, Classical.choice, Quot.sound]` and none contains `sorryAx`. `lake env lean Audit.lean` exits 0 with no output.
- New `AXIOMS.txt`: raw `#print axioms` output for the 15 statements of `Deep.lean` and the 13 theorems of `Main.lean`, with the command that produced it.
- New `KERNEL-CHECK.txt`: `lake env leanchecker GrowingHost.<Module>` run one at a time for each of the 72 library modules, with exit codes (all 0), the command and the date (the import-only root `GrowingHost` ran out of memory and is listed as giving no verdict).
- Linter clean-ups in the new proof modules (no statement changed): unused `fun` binders renamed `_` (SatRadialSandwich, SatRadialClock, SatRadialReduce, SatExistKernel, SatExistPicard, SatExistTime), unused `simp` arguments removed (SatExistKernel, SatExistHess, SatExistRadial), `simpa` replaced by `simp` (ColsonBreakZ). `lake build` now gives 23 warnings, all unused hypotheses in theorem signatures, and no `sorry` warning.
- README: rewritten for the complete formalization ("What this is", status, counts, module table, statement and result tables); "Correction to v1.0.0" kept, with "What is not claimed" rewritten (non-vacuity of compact-data hypotheses and existence of `CriticalKPPWave` not formalized; Lean routes that differ from the paper; redundant hypotheses kept); new section "Use of AI tools"; build section lists `lake env lean AuditRegression.lean` and `lake env leanchecker`.
- `paper/README.md` (outside this changelog's scope; listed for completeness): the note on the Lean companion now says that v1.1.0 has no `sorry`, and that the paper (rev 4) makes no claim about the Lean code and is unchanged.
- Documentation corrected after a hostile-referee check of the documentation (REF8): data hypothesis of lemmas 10 and 14 described as narrower than the paper's (û₀ ≥ η₀ > 0 near the origin), who did the faithfulness check stated precisely (hostile-referee passes run by AI agents), README scope ("a selection of the PDE results"), `ColsonBreak.energy_ineq` described as a weaker form of Theorem (colson-break)(a), rev 3 DOI labelled, missing table rows added (Corollary (width)(a), Lemma (log-contradict)), "spectral" wording removed from the Main and Thresholds headers, `goal5_thm_pulled_dominance` docstring aligned with rev 4 (c_lin is a leading-order proxy). No Lean statement or proof changed.

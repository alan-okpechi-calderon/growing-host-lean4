/-
  GrowingHost/Comparison.lean

  Proofs of two comparison statements of `Deep.lean` from the parabolic comparison principle
  `radial_max_principle` (`MaxPrinciple.lean`):

    * `allee_extinct_comparison_proof` — same hypotheses and conclusion as
      `allee_extinct_comparison` (rev3 Proposition (allee)(a), tex:324):  û ≤ M₀ e^{-δt}.
    * `ode_washout_ceiling_proof` — same hypotheses and conclusion as `ode_washout_ceiling`
      (rev3 Theorem (washout-dichotomy)(a), Fisher–KPP case, eq:general-washout, tex:237-241):
      û ≤ m₀ e^{G_d(t)} / (1 + m₀ ∫₀ᵗ e^{G_d}).

  In both cases w = û - U with U the spatially constant ODE super-solution; w is a sub-solution
  with a = g⁻² ∈ (0, 1] (g ≥ 1), the L¹_loc initial trace of û (`trace` field) and the continuity
  of U at t = 0 give the `hinit` hypothesis, and the t = 0 case of the conclusion is the hypothesis
  on the datum.

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.MaxPrinciple

open Real Set Filter Topology MeasureTheory

noncomputable section

namespace GrowingHost

/-- The diffusion coefficient g(t)⁻² lies in (0, 1] for t ≥ 0. -/
lemma GrowthLaw.diffCoef_mem (L : GrowthLaw) {t : ℝ} (ht : 0 ≤ t) :
    0 < (L.g t)⁻¹ ^ 2 ∧ (L.g t)⁻¹ ^ 2 ≤ 1 := by
  have h1 := L.one_le_g ht
  have hp := L.g_pos t ht
  refine ⟨by positivity, ?_⟩
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h1)

/-- **rev3 Proposition (allee)(a)**: proof of `allee_extinct_comparison` (statement copied
verbatim from `Deep.lean`). -/
theorem allee_extinct_comparison_proof {d : ℕ} (hd : 0 < d) {θ γ δ M0 : ℝ} (hγ : 0 ≤ γ)
    (sol : AlleeSol (expGrowth γ hγ) d θ) (hM0 : 0 < M0) (hδ : 0 < δ)
    (hreact : ∀ u, (u - θ) * (1 - u) - (d : ℝ) * γ ≤ -δ)
    (hinit : ∀ y ≥ 0, sol.uHat y 0 ≤ M0) :
    ∀ y ≥ 0, ∀ t ≥ 0, sol.uHat y t ≤ M0 * Real.exp (-δ * t) := by
  -- (the sign condition δ > 0 is not used: the comparison argument works for every δ)
  have _ := hδ
  have hVd : ∀ t : ℝ, HasDerivAt (fun t => M0 * Real.exp (-δ * t))
      (-δ * (M0 * Real.exp (-δ * t))) t := by
    intro t
    have h := (((hasDerivAt_id t).const_mul (-δ)).exp).const_mul M0
    refine h.congr_deriv ?_
    simp only [id, mul_one]; ring
  have hVc : Continuous fun t : ℝ => M0 * Real.exp (-δ * t) := by fun_prop
  obtain ⟨Mb, _, hbdd⟩ := sol.bdd
  have hmp := radial_max_principle hd (fun t => ((expGrowth γ hγ).g t)⁻¹ ^ 2)
    (A := 1) (K := -δ) (B := Mb)
    (fun t ht => (expGrowth γ hγ).diffCoef_mem ht.le)
    (fun y t => sol.uHat y t - M0 * Real.exp (-δ * t))
    (fun y t => sol.uHat_t y t - (-δ * (M0 * Real.exp (-δ * t)))) sol.uHat_y sol.uHat_yy
    (fun y hy t ht => by
      have h1 := hbdd y hy t ht.le
      have h2 : 0 < M0 * Real.exp (-δ * t) := by positivity
      linarith)
    (sol.cont.sub (hVc.comp continuous_snd).continuousOn)
    (sol.cont_t.sub ((continuous_const.mul hVc).comp continuous_snd).continuousOn)
    sol.cont_y sol.cont_yy
    (fun y hy t ht => (sol.hasDeriv_t y hy t ht).sub (hVd t))
    (fun y hy t ht => (sol.hasDeriv_y y hy t ht).sub_const _)
    sol.hasDeriv_yy sol.neumann
    (fun y hy t ht _ => by
      have hpde := sol.pde y hy t ht
      have hgam : (expGrowth γ hγ).gamma t = γ := expGrowth_gamma hγ t
      rw [hgam] at hpde
      have hu0 := sol.nonneg y hy.le t ht.le
      have hr := mul_le_mul_of_nonneg_left (hreact (sol.uHat y t)) hu0
      rw [hpde]
      linarith)
    (hinit_of_initialTrace sol.trace (hasInitialTrace_of_time
      ((hVc.tendsto 0).mono_left nhdsWithin_le_nhds)) sol.cont (hVc.comp continuous_snd).continuousOn
      (fun y hy => by simpa using hinit y hy))
  intro y hy t ht
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0; simpa using hinit y hy
  · have h := hmp y hy t hpos
    have h' : sol.uHat y t - M0 * Real.exp (-δ * t) ≤ 0 := h
    linarith

/-- **rev3 Theorem (washout-dichotomy)(a), Fisher–KPP case**: proof of `ode_washout_ceiling`
(statement copied verbatim from `Deep.lean`). -/
theorem ode_washout_ceiling_proof (L : GrowthLaw) (d : ℕ) (hd : 0 < d) (sol : FKPPSol L d)
    {m0 : ℝ} (hm0 : 0 < m0) (hinit : ∀ y ≥ 0, sol.uHat y 0 ≤ m0) :
    ∀ y ≥ 0, ∀ t ≥ 0,
      sol.uHat y t ≤
        m0 * Real.exp (L.Gd d t) / (1 + m0 * ∫ τ in (0 : ℝ)..t, Real.exp (L.Gd d τ)) := by
  -- the integrand e^{G_d}
  have hGcont : ContinuousOn (L.Gd d) (Ici 0) := fun t ht =>
    (L.hasDerivAt_Gd d ht).continuousAt.continuousWithinAt
  have hfcont : ContinuousOn (fun τ => Real.exp (L.Gd d τ)) (Ici 0) :=
    continuous_exp.comp_continuousOn hGcont
  -- its primitive I(t) = ∫₀ᵗ e^{G_d}
  obtain ⟨I, hI⟩ : ∃ I : ℝ → ℝ, I = fun t => ∫ τ in (0:ℝ)..t, Real.exp (L.Gd d τ) := ⟨_, rfl⟩
  have hI0 : ∀ t ≥ 0, 0 ≤ I t := fun t ht => by
    rw [hI]; exact intervalIntegral.integral_nonneg ht (fun τ _ => (exp_pos _).le)
  have hId : ∀ t > 0, HasDerivAt I (Real.exp (L.Gd d t)) t := by
    intro t ht
    rw [hI]
    have hmem : Ici (0:ℝ) ∈ 𝓝 t := Ici_mem_nhds ht
    have hint : IntervalIntegrable (fun τ => Real.exp (L.Gd d τ)) volume 0 t :=
      (hfcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.le
    have hsm : StronglyMeasurableAtFilter (fun τ => Real.exp (L.Gd d τ)) (𝓝 t) volume := by
      have h := hfcont.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Ici t
      rwa [nhdsWithin_eq_nhds.mpr hmem] at h
    exact intervalIntegral.integral_hasDerivAt_right hint hsm (hfcont.continuousAt hmem)
  have hIcont : ContinuousOn I (Ici 0) := by
    intro t ht
    have hint : IntegrableOn (fun τ => Real.exp (L.Gd d τ)) (uIcc 0 (t + 1)) := by
      rw [uIcc_of_le (by linarith [show (0:ℝ) ≤ t from ht])]
      exact (hfcont.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc
    have hc := intervalIntegral.continuousOn_primitive_interval hint
    rw [← hI, uIcc_of_le (by linarith [show (0:ℝ) ≤ t from ht])] at hc
    refine (hc t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, by simp,
      fun z hz => ⟨hz.2, le_of_lt hz.1⟩⟩
  -- the ODE super-solution V(t) = m₀ e^{G_d(t)} / (1 + m₀ I(t))
  obtain ⟨V, hV⟩ : ∃ V : ℝ → ℝ, V = fun t => m0 * Real.exp (L.Gd d t) / (1 + m0 * I t) :=
    ⟨_, rfl⟩
  have hden : ∀ t ≥ 0, 0 < 1 + m0 * I t := fun t ht => by
    have := hI0 t ht; positivity
  have hVnn : ∀ t ≥ 0, 0 ≤ V t := fun t ht => by
    rw [hV]; exact div_nonneg (mul_nonneg hm0.le (exp_pos _).le) (hden t ht).le
  have hVd : ∀ t > 0, HasDerivAt V ((1 - (d : ℝ) * L.gamma t) * V t - V t ^ 2) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => m0 * Real.exp (L.Gd d t))
        (m0 * (Real.exp (L.Gd d t) * (1 - (d : ℝ) * L.gamma t))) t :=
      ((L.hasDerivAt_Gd d ht.le).exp).const_mul m0
    have h2 : HasDerivAt (fun t => 1 + m0 * I t) (m0 * Real.exp (L.Gd d t)) t :=
      ((hId t ht).const_mul m0).const_add 1
    rw [hV]
    refine (h1.div h2 (hden t ht.le).ne').congr_deriv ?_
    have := (hden t ht.le).ne'
    field_simp
  have hVcont : ContinuousOn V (Ici 0) := by
    rw [hV]
    exact (continuousOn_const.mul hfcont).div (continuousOn_const.add (continuousOn_const.mul hIcont))
      (fun t ht => (hden t ht).ne')
  have hV0 : V 0 = m0 := by
    rw [hV, hI]; simp [L.Gd_zero]
  have hgam : ContinuousOn L.gamma (Ici 0) := by
    show ContinuousOn (fun t => L.g' t / L.g t) (Ici 0)
    exact L.g'_cont.div L.g_continuousOn (fun t ht => (L.g_pos t ht).ne')
  have hV'cont : ContinuousOn (fun t => (1 - (d : ℝ) * L.gamma t) * V t - V t ^ 2) (Ici 0) :=
    ((continuousOn_const.sub (continuousOn_const.mul hgam)).mul hVcont).sub (hVcont.pow 2)
  have hsnd : Set.MapsTo Prod.snd (Ici (0:ℝ) ×ˢ Ioi (0:ℝ)) (Ici 0) := fun p hp => Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hp.2))
  obtain ⟨Mb, _, hbdd⟩ := sol.bdd
  have hmp := radial_max_principle hd (fun t => (L.g t)⁻¹ ^ 2) (A := 1) (K := 1) (B := Mb)
    (fun t ht => L.diffCoef_mem ht.le)
    (fun y t => sol.uHat y t - V t)
    (fun y t => sol.uHat_t y t - ((1 - (d : ℝ) * L.gamma t) * V t - V t ^ 2))
    sol.uHat_y sol.uHat_yy
    (fun y hy t ht => by
      have h1 := hbdd y hy t ht.le
      have h2 := hVnn t ht.le
      linarith)
    (sol.cont.sub (hVcont.comp continuous_snd.continuousOn hsnd))
    (sol.cont_t.sub (hV'cont.comp continuous_snd.continuousOn hsnd))
    sol.cont_y sol.cont_yy
    (fun y hy t ht => (sol.hasDeriv_t y hy t ht).sub (hVd t ht))
    (fun y hy t ht => (sol.hasDeriv_y y hy t ht).sub_const _)
    sol.hasDeriv_yy sol.neumann
    (fun y hy t ht hw => by
      have hpde := sol.pde y hy t ht
      have hu0 := sol.nonneg y hy.le t ht.le
      have hVt := hVnn t ht.le
      have hγ0 : 0 ≤ (d : ℝ) * L.gamma t := mul_nonneg (Nat.cast_nonneg d) (L.gamma_nonneg ht.le)
      have hw' : 0 < sol.uHat y t - V t := hw
      have key := mul_nonneg (add_nonneg (add_nonneg hγ0 hu0) hVt) hw'.le
      rw [hpde]
      nlinarith [key])
    (hinit_of_initialTrace sol.trace (hasInitialTrace_of_time (V := V)
      ((hVcont 0 (Set.mem_Ici.mpr le_rfl)).tendsto.mono_left
        (nhdsWithin_mono _ Ioi_subset_Ici_self)))
      sol.cont (hVcont.comp continuous_snd.continuousOn hsnd)
      (fun y hy => by simpa [hV0] using hinit y hy))
  intro y hy t ht
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0; simpa [L.Gd_zero] using hinit y hy
  · have h' : sol.uHat y t - V t ≤ 0 := hmp y hy t hpos
    have hVt : V t = m0 * Real.exp (L.Gd d t) / (1 + m0 * ∫ τ in (0 : ℝ)..t, Real.exp (L.Gd d τ)) := by
      rw [hV, hI]
    linarith

end GrowingHost
end

/-
  GrowingHost/ColsonBreak.lean

  **rev4 Theorem (colson-break)(b), eq:colson-lb (tex:657-690), with Lemma (log-contradict)
  (tex:1368-1410)**: proof of the statement `colson_log_energy_break` of `Deep.lean`, copied
  verbatim below as `colson_log_energy_break_proof`.

  Route (no Nash–Aronson theory):
  * `ColsonBreakBasic`: M̂ ≤ m̄ for all t; a seed N̂(·, t₀) ≥ η₁ on an interval (L¹_loc trace +
    continuity);
  * `ColsonBreakGauss`: N̂(Y, t_f) ≥ exp(-C(1 + Y²)) for Y ≥ y_a/(1 - m̄), from a moving bump in
    the adapted coordinate Z(y, t) = ∫₀^y (1 - M̂)⁻¹, in which M̂_y cancels; this replaces the
    paper's Aronson lower bound at t₁ and also gives N̂ > 0 for t > t₀ on the windows;
  * `ColsonBreakEnergy`: the log-energy inequality (part (a)) on windows [y_c - 1, y_c + 1];
  * here: the contradiction of Lemma (log-contradict), run on [T'', T] with T'' ≥ any prescribed
    time (so the paper's upper Aronson bound, used only to show τ_T → ∞, is not needed).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.ColsonBreakGauss
import GrowingHost.ColsonBreakEnergy

open Real Set Filter Topology MeasureTheory
open scoped Interval

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.ColsonBreak

open MaxPrinciple (slice)

variable {L : GrowthLaw} {d : ℕ} {κ : ℝ}

/-- Q/H is bounded uniformly over windows with y_c ≥ 2, and H > 0. -/
lemma window_ratio (d : ℕ) : ∃ ρ ≥ 0, ∀ yc ≥ 2, Qc d yc ≤ ρ * Hc d yc ∧ 0 < Hc d yc := by
  set k1 := ∫ u in (-1:ℝ)..1, (1 - u ^ 2) ^ 2 with hk1
  set k2 := ∫ u in (-1:ℝ)..1, (-(2 * u)) ^ 2 with hk2
  have hk1pos : 0 < k1 := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((by fun_prop : Continuous fun u : ℝ => (1 - u ^ 2) ^ 2).intervalIntegrable _ _)
      (fun u hu => ?_) (by norm_num)
    have : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
    have : 0 < 1 - u ^ 2 := by linarith
    positivity
  have hk2nn : 0 ≤ k2 := intervalIntegral.integral_nonneg (by norm_num) (fun u _ => sq_nonneg _)
  refine ⟨3 ^ (d - 1) * k2 / k1, by positivity, fun yc hyc => ?_⟩
  have hab : yc - 1 ≤ yc + 1 := by linarith
  have htr1 : ∫ y in (yc - 1)..(yc + 1), qf yc y ^ 2 = k1 := by
    have := intervalIntegral.integral_comp_sub_right (fun u : ℝ => (1 - u ^ 2) ^ 2)
      (a := yc - 1) (b := yc + 1) yc
    rw [show yc - 1 - yc = -1 by ring, show yc + 1 - yc = 1 by ring] at this
    unfold qf; rw [this]
  have htr2 : ∫ y in (yc - 1)..(yc + 1), (-(2 * (y - yc))) ^ 2 = k2 := by
    have := intervalIntegral.integral_comp_sub_right (fun u : ℝ => (-(2 * u)) ^ 2)
      (a := yc - 1) (b := yc + 1) yc
    rw [show yc - 1 - yc = -1 by ring, show yc + 1 - yc = 1 by ring] at this
    rw [this]
  have hy1 : 0 < yc - 1 := by linarith
  -- H ≥ (yc-1)^{d-1} k1
  have hH : (yc - 1) ^ (d - 1) * k1 ≤ Hc d yc := by
    rw [← htr1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab
      ((by unfold qf; fun_prop : Continuous fun y => (yc - 1) ^ (d - 1) * qf yc y ^ 2).intervalIntegrable _ _)
      ((hw_contOn yc).intervalIntegrable _ _) (fun y hy => ?_)
    unfold hw
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy1.le hy.1 _) (sq_nonneg _)
  -- Q ≤ (yc+1)^{d-1} k2
  have hQ : Qc d yc ≤ (yc + 1) ^ (d - 1) * k2 := by
    rw [← htr2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab ((qw_cont yc).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun y : ℝ => (yc + 1) ^ (d - 1) * (-(2 * (y - yc))) ^ 2).intervalIntegrable _ _)
      (fun y hy => ?_)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [hy.1]) hy.2 _) (sq_nonneg _)
  have h3 : (yc + 1) ^ (d - 1) ≤ 3 ^ (d - 1) * (yc - 1) ^ (d - 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hpow : 0 < (yc - 1) ^ (d - 1) := pow_pos hy1 _
  refine ⟨?_, lt_of_lt_of_le (mul_pos hpow hk1pos) hH⟩
  calc Qc d yc ≤ (yc + 1) ^ (d - 1) * k2 := hQ
    _ ≤ 3 ^ (d - 1) * (yc - 1) ^ (d - 1) * k2 := mul_le_mul_of_nonneg_right h3 hk2nn
    _ = 3 ^ (d - 1) * k2 / k1 * ((yc - 1) ^ (d - 1) * k1) := by field_simp
    _ ≤ 3 ^ (d - 1) * k2 / k1 * Hc d yc := mul_le_mul_of_nonneg_left hH (by positivity)

/-- E(T) ≤ ln θ · H when 0 < N̂ < θ on the window. -/
lemma E_upper (sol : ColsonSol L d κ .M1) {yc T θ : ℝ} (hyc : 2 ≤ yc) (hT : 0 < T)
    (hpos : ∀ y ∈ Icc (yc - 1) (yc + 1), 0 < sol.NHat y T)
    (hlt : ∀ y ∈ Icc (yc - 1) (yc + 1), sol.NHat y T ≤ θ) :
    Efun sol yc T ≤ Real.log θ * Hc d yc := by
  have hab : yc - 1 ≤ yc + 1 := by linarith
  unfold Efun Hc
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab ?_ ?_ (fun y hy => ?_)
  · exact ((hw_contOn yc).continuousOn.mul (((slice sol.N_cont hT).mono (win_sub' hyc)).log
      (fun y hy => (hpos y hy).ne'))).intervalIntegrable_of_Icc hab
  · exact (continuous_const.mul (hw_contOn yc)).intervalIntegrable _ _
  · have hw0 : 0 ≤ hw d yc y := by
      unfold hw; exact mul_nonneg (pow_nonneg (win_sub hyc hy).le _) (sq_nonneg _)
    have := Real.log_le_log (hpos y hy) (hlt y hy)
    nlinarith

/-- E(t₁) ≥ -C₁ (1 + (y_c + 1)²) H from the Gaussian lower bound. -/
lemma E_lower (sol : ColsonSol L d κ .M1) {yc t1 C1 : ℝ} (hyc : 2 ≤ yc) (ht1 : 0 < t1)
    (hC1 : 0 ≤ C1)
    (hg : ∀ y ∈ Icc (yc - 1) (yc + 1), Real.exp (-C1 * (1 + y ^ 2)) ≤ sol.NHat y t1) :
    -C1 * (1 + (yc + 1) ^ 2) * Hc d yc ≤ Efun sol yc t1 := by
  have hab : yc - 1 ≤ yc + 1 := by linarith
  have hpos : ∀ y ∈ Icc (yc - 1) (yc + 1), 0 < sol.NHat y t1 :=
    fun y hy => lt_of_lt_of_le (Real.exp_pos _) (hg y hy)
  unfold Efun Hc
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab ?_ ?_ (fun y hy => ?_)
  · exact (continuous_const.mul (hw_contOn yc)).intervalIntegrable _ _
  · exact ((hw_contOn yc).continuousOn.mul (((slice sol.N_cont ht1).mono (win_sub' hyc)).log
      (fun y hy => (hpos y hy).ne'))).intervalIntegrable_of_Icc hab
  · have hy0 := win_sub hyc hy
    have hw0 : 0 ≤ hw d yc y := by
      unfold hw; exact mul_nonneg (pow_nonneg hy0.le _) (sq_nonneg _)
    have hl : -C1 * (1 + y ^ 2) ≤ Real.log (sol.NHat y t1) := by
      rw [Real.le_log_iff_exp_le (hpos y hy)]; exact hg y hy
    have hy2 : y ^ 2 ≤ (yc + 1) ^ 2 := pow_le_pow_left₀ hy0.le hy.2 2
    have : -C1 * (1 + (yc + 1) ^ 2) ≤ -C1 * (1 + y ^ 2) := by nlinarith
    have h2 : -C1 * (1 + (yc + 1) ^ 2) ≤ Real.log (sol.NHat y t1) := le_trans this hl
    nlinarith

/-- The contradiction step (Lemma (log-contradict)): if the numerical inequality holds then the
θ-level is reached on I × [T'', T]. -/
lemma contra_step (sol : ColsonSol L d κ .M1) (hd : 0 < d) {t0 t1 T'' T yc C1 B θ : ℝ}
    (ht0 : 0 ≤ t0) (ht01 : t0 < t1) (ht1 : t1 ≤ T'') (hT : T'' ≤ T) (hyc : 2 ≤ yc)
    (hC1 : 0 ≤ C1)
    (hB : ∀ y ≥ 0, ∀ t ≥ 0, sol.NHat y t ≤ B)
    (hpos : ∀ y ∈ Icc (yc - 1) (yc + 1), ∀ σ > t0, 0 < sol.NHat y σ)
    (hg : ∀ y ∈ Icc (yc - 1) (yc + 1), Real.exp (-C1 * (1 + y ^ 2)) ≤ sol.NHat y t1)
    (hnum : Real.log θ * Hc d yc < -C1 * (1 + (yc + 1) ^ 2) * Hc d yc -
      (L.s T - L.s t1) * Qc d yc + (L.Gd d T - L.Gd d t1) * Hc d yc -
      B * (T'' - t1) * Hc d yc - θ * (T - T'') * Hc d yc) :
    ∃ τ ∈ Icc T'' T, ∃ y ∈ Icc (yc - 1) (yc + 1), θ ≤ sol.NHat y τ := by
  by_contra hcon
  push Not at hcon
  have ht1p : 0 < t1 := lt_of_le_of_lt ht0 ht01
  have e1 := energy_ineq (sol := sol) hd hyc ht0 ht01 ht1 hpos (Bd := B)
    (fun y hy σ hσ => hB y (win_sub hyc hy).le σ (le_trans ht1p.le hσ.1))
  have e2 := energy_ineq (sol := sol) hd hyc ht0 (lt_of_lt_of_le ht01 ht1) hT hpos (Bd := θ)
    (fun y hy σ hσ => (hcon σ hσ y hy).le)
  have eu := E_upper (sol := sol) hyc (lt_of_lt_of_le ht1p (le_trans ht1 hT))
    (fun y hy => hpos y hy T (lt_of_lt_of_le ht01 (le_trans ht1 hT)))
    (fun y hy => (hcon T ⟨hT, le_rfl⟩ y hy).le)
  have el := E_lower (sol := sol) hyc ht1p hC1 hg
  nlinarith

/-- G_d grows at least linearly with slope 1 - dγ_sup once γ ≤ γ_sup. -/
lemma Gd_lin (d : ℕ) {γSup T0 : ℝ} (hT0 : 0 ≤ T0) (hγ : ∀ t ≥ T0, L.gamma t ≤ γSup)
    {a b : ℝ} (ha : T0 ≤ a) (hab : a ≤ b) :
    (1 - (d : ℝ) * γSup) * (b - a) ≤ L.Gd d b - L.Gd d a := by
  set c := 1 - (d : ℝ) * γSup
  have hmono : MonotoneOn (fun τ => L.Gd d τ - c * τ) (Ici T0) := by
    refine Spread.mono_Ici (((BernoulliComp.Gd_contOn L d).mono (Ici_subset_Ici.mpr hT0)).sub
      (continuousOn_const.mul continuousOn_id))
      (f' := fun τ => (1 - (d : ℝ) * L.gamma τ) - c * 1)
      (fun τ hτ => (L.hasDerivAt_Gd d (le_trans hT0 hτ.le)).sub
        ((hasDerivAt_id τ).const_mul c)) ?_
    intro τ hτ
    have h1 : L.gamma τ ≤ γSup := hγ τ hτ.le
    have h2 : (d : ℝ) * L.gamma τ ≤ (d : ℝ) * γSup := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)
    simp only [c]; linarith
  have h := hmono (mem_Ici.mpr ha) (mem_Ici.mpr (le_trans ha hab)) hab
  simp only at h
  linarith

/-- The numerical inequality of Lemma (log-contradict). -/
lemma num_bound {H Q ρ C1 c sInf sT st1 GT GT'' Gt1 B T'' t1 T θ δ u γc : ℝ}
    (hH : 0 < H) (hQ : Q ≤ ρ * H) (hC1 : 0 ≤ C1) (hst1 : 0 ≤ st1) (hsT : sT ≤ sInf)
    (hst : st1 ≤ sT) (hu2 : u ^ 2 ≤ sInf * T) (hT0 : 0 ≤ T) (hcδ : 2 * C1 * c ^ 2 * sInf ≤ δ)
    (hρ : 0 ≤ ρ) (hGlin : γc * (T - T'') ≤ GT - GT'') (hγc : γc = θ + 2 * δ)
    (hbig : Real.log θ + 1 + 2 * δ * T'' + 9 * C1 + sInf * ρ - (GT'' - Gt1 - B * (T'' - t1)) ≤
      δ * T) :
    Real.log θ * H < -C1 * (1 + (c * u + 1 + 1) ^ 2) * H - (sT - st1) * Q + (GT - Gt1) * H -
      B * (T'' - t1) * H - θ * (T - T'') * H := by
  have h1 : (c * u + 1 + 1) ^ 2 ≤ 2 * (c ^ 2 * u ^ 2) + 8 := by
    nlinarith [sq_nonneg (c * u - 2)]
  have h2 : c ^ 2 * u ^ 2 ≤ c ^ 2 * (sInf * T) := mul_le_mul_of_nonneg_left hu2 (sq_nonneg c)
  have h3 : C1 * (1 + (c * u + 1 + 1) ^ 2) ≤ C1 * (9 + 2 * (c ^ 2 * (sInf * T))) :=
    mul_le_mul_of_nonneg_left (by linarith) hC1
  have h4 : (2 * C1 * c ^ 2 * sInf) * T ≤ δ * T := mul_le_mul_of_nonneg_right hcδ hT0
  have h5 : C1 * (9 + 2 * (c ^ 2 * (sInf * T))) = 9 * C1 + (2 * C1 * c ^ 2 * sInf) * T := by ring
  have h6 : (sT - st1) * ρ ≤ sInf * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ
  set X := -C1 * (1 + (c * u + 1 + 1) ^ 2) - (sT - st1) * ρ + (GT - Gt1) - B * (T'' - t1) -
    θ * (T - T'') with hX
  have hXgt : Real.log θ < X := by
    rw [hX]
    have e : -C1 * (1 + (c * u + 1 + 1) ^ 2) = -(C1 * (1 + (c * u + 1 + 1) ^ 2)) := by ring
    rw [hγc] at hGlin
    nlinarith
  have hmul : Real.log θ * H < X * H := mul_lt_mul_of_pos_right hXgt hH
  have h7 : (sT - st1) * Q ≤ (sT - st1) * (ρ * H) := mul_le_mul_of_nonneg_left hQ (by linarith)
  have h8 : X * H = -C1 * (1 + (c * u + 1 + 1) ^ 2) * H - (sT - st1) * (ρ * H) +
      (GT - Gt1) * H - B * (T'' - t1) * H - θ * (T - T'') * H := by rw [hX]; ring
  linarith

end GrowingHost.ColsonBreak

namespace GrowingHost

open ColsonBreak

/-- **rev4 Theorem (colson-break)(b)** (statement copied verbatim from `Deep.lean`,
`colson_log_energy_break`). -/
theorem colson_log_energy_break_proof (L : GrowthLaw) (d : ℕ) (hd : 0 < d)
    {κ mb : ℝ} (hκ : 0 < κ) (hmb0 : 0 ≤ mb) (hmb1 : mb < 1)
    (sol : ColsonSol L d κ .M1)
    (init : CompactInitData (fun y => sol.NHat y 0))
    (hM0 : ∀ y ≥ 0, sol.MHat y 0 ≤ mb)
    {sInf γSup : ℝ} (hs : Tendsto L.s atTop (𝓝 sInf))
    (hγSup : (d : ℝ) * γSup < 1) (hγ : ∀ᶠ t in atTop, L.gamma t ≤ γSup)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 - (d : ℝ) * γSup) :
    ∃ c > 0, ∀ T ≥ 0, ∃ t ≥ T, ∃ y ≥ c * Real.sqrt (L.s t * L.Gd d t), θ ≤ sol.NHat y t := by
  -- basic data
  have hM := M_le_mb sol hκ.le hM0
  obtain ⟨B, hB0, hB⟩ := sol.N_bdd
  obtain ⟨t0, ht0, ya, hya, l, hl, η1, hη1, hlya, hseed⟩ := seed sol init
  have h1mb : 0 < 1 - mb := by linarith
  set Y0 := ya * (1 - mb)⁻¹ with hY0
  have hY00 : 0 ≤ Y0 := by positivity
  set t1 := t0 + 1 with ht1
  have ht01 : t0 < t1 := by linarith
  obtain ⟨C1', hC1'⟩ := gauss_lower sol hd hκ.le hmb1 hM hB ht0 hya hl hη1 hlya hseed ht01
  set C1 := max C1' 0 with hC1
  have hC10 : 0 ≤ C1 := le_max_right _ _
  have hg1 : ∀ Y ≥ Y0, Real.exp (-C1 * (1 + Y ^ 2)) ≤ sol.NHat Y t1 := by
    intro Y hY
    refine le_trans (Real.exp_le_exp.mpr ?_) (hC1' Y hY)
    have : C1' * (1 + Y ^ 2) ≤ C1 * (1 + Y ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith
  have hposall : ∀ Y ≥ Y0, ∀ σ > t0, 0 < sol.NHat Y σ := by
    intro Y hY σ hσ
    obtain ⟨C, hC⟩ := gauss_lower sol hd hκ.le hmb1 hM hB ht0 hya hl hη1 hlya hseed hσ
    exact lt_of_lt_of_le (Real.exp_pos _) (hC Y hY)
  obtain ⟨ρ, hρ0, hρ⟩ := window_ratio d
  have hsI : 0 < sInf := Spread.lim_pos L hs
  set δ := (1 - (d : ℝ) * γSup - θ) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hGd := Spread.Gd_tendsto L d hγSup hγ
  obtain ⟨T0', hT0'⟩ := eventually_atTop.mp (hγ.and (hGd.eventually (eventually_ge_atTop 0)))
  set T0 := max T0' t1 with hT0
  have hT0t1 : t1 ≤ T0 := le_max_right _ _
  have hT0pos : 0 < T0 := lt_of_lt_of_le (by linarith) hT0t1
  have hγT0 : ∀ t ≥ T0, L.gamma t ≤ γSup := fun t ht => (hT0' t (le_trans (le_max_left _ _) ht)).1
  have hGT0 : ∀ t ≥ T0, 0 ≤ L.Gd d t := fun t ht => (hT0' t (le_trans (le_max_left _ _) ht)).2
  -- the constant c
  set c := Real.sqrt (δ / (2 * (C1 + 1) * (sInf + 1))) with hc
  have hc0 : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc2 : c ^ 2 = δ / (2 * (C1 + 1) * (sInf + 1)) := Real.sq_sqrt (by positivity)
  have hcδ : 2 * C1 * c ^ 2 * sInf ≤ δ := by
    rw [hc2]
    have hden : 0 < 2 * (C1 + 1) * (sInf + 1) := by positivity
    rw [show 2 * C1 * (δ / (2 * (C1 + 1) * (sInf + 1))) * sInf =
      δ * (2 * C1 * sInf) / (2 * (C1 + 1) * (sInf + 1)) by field_simp]
    rw [div_le_iff₀ hden]
    have : 2 * C1 * sInf ≤ 2 * (C1 + 1) * (sInf + 1) := by nlinarith
    nlinarith
  refine ⟨c, hc0, fun T' _ => ?_⟩
  set T'' := max T' T0 with hT''
  have hT''T0 : T0 ≤ T'' := le_max_right _ _
  set Y1 := max Y0 1 with hY1
  have hs1 : 0 < L.s 1 := BernoulliComp.s_pos L one_pos
  set K1 := L.Gd d T'' - L.Gd d t1 - B * (T'' - t1) with hK1
  set Tbig := (Real.log θ + 1 + 2 * δ * T'' + 9 * C1 + sInf * ρ - K1) / δ with hTbig
  obtain ⟨T, hT⟩ := ((hGd.eventually (eventually_ge_atTop ((Y1 / c) ^ 2 / L.s 1))).and
    ((eventually_ge_atTop T'').and ((eventually_ge_atTop 1).and
      (eventually_ge_atTop Tbig)))).exists
  obtain ⟨hTG, hTT'', hT1, hTbig'⟩ := hT
  have hT0le : T0 ≤ T := le_trans hT''T0 hTT''
  have hTpos : 0 < T := by linarith
  -- window
  set u := Real.sqrt (L.s T * L.Gd d T) with hu
  have hsT1 : L.s 1 ≤ L.s T := Spread.s_mono L (mem_Ici.mpr zero_le_one) (mem_Ici.mpr hTpos.le) hT1
  have hGT : 0 ≤ L.Gd d T := hGT0 T hT0le
  have hsGT : 0 ≤ L.s T * L.Gd d T := mul_nonneg (le_trans hs1.le hsT1) hGT
  have hcu : Y1 ≤ c * u := by
    have h1 : (Y1 / c) ^ 2 ≤ L.s T * L.Gd d T := by
      have : (Y1 / c) ^ 2 / L.s 1 * L.s 1 ≤ L.Gd d T * L.s T :=
        mul_le_mul hTG hsT1 hs1.le hGT
      rw [div_mul_cancel₀ _ hs1.ne'] at this
      linarith
    have h2 : Y1 / c ≤ u := by
      rw [hu]; exact Real.le_sqrt_of_sq_le h1
    rw [div_le_iff₀ hc0] at h2
    linarith
  set yc := c * u + 1 with hyc
  have hY1Y0 : Y0 ≤ Y1 := le_max_left _ _
  have hY11 : 1 ≤ Y1 := le_max_right _ _
  have hyc2 : 2 ≤ yc := by rw [hyc]; linarith
  have hwin : ∀ y ∈ Icc (yc - 1) (yc + 1), Y0 ≤ y := fun y hy => by
    have := hy.1; rw [hyc] at this; linarith
  -- the contradiction step
  obtain ⟨Hpos_le, Hpos⟩ := hρ yc hyc2
  have hu2 : u ^ 2 ≤ sInf * T := by
    rw [hu, Real.sq_sqrt hsGT]
    have hsle : L.s T ≤ sInf := Spread.s_le_lim L hs hTpos.le
    have hGle : L.Gd d T ≤ T := Spread.Gd_le_self L d hTpos.le
    exact mul_le_mul hsle hGle hGT hsI.le
  have hnum := num_bound (H := Hc d yc) (Q := Qc d yc) (ρ := ρ) (C1 := C1) (c := c) (sInf := sInf)
    (sT := L.s T) (st1 := L.s t1) (GT := L.Gd d T) (GT'' := L.Gd d T'') (Gt1 := L.Gd d t1)
    (B := B) (T'' := T'') (t1 := t1) (T := T) (θ := θ) (δ := δ) (u := u)
    (γc := 1 - (d : ℝ) * γSup)
    Hpos Hpos_le hC10 (L.s_nonneg (by linarith)) (Spread.s_le_lim L hs hTpos.le)
    (Spread.s_mono L (mem_Ici.mpr (by linarith)) (mem_Ici.mpr hTpos.le) (by linarith))
    hu2 hTpos.le hcδ hρ0
    (Gd_lin d hT0pos.le hγT0 hT''T0 hTT'') (by rw [hδ]; ring)
    (by
      have := (div_le_iff₀ hδ0).mp hTbig'
      rw [hK1] at this
      linarith)
  rw [show c * u + 1 + 1 = yc + 1 from (by rw [hyc])] at hnum
  obtain ⟨τ, hτ, y, hy, hθy⟩ := contra_step sol hd ht0.le ht01 (le_trans hT0t1 hT''T0) hTT''
    hyc2 hC10 hB (fun y hy σ hσ => hposall y (hwin y hy) σ hσ)
    (fun y hy => hg1 y (hwin y hy)) hnum
  refine ⟨τ, le_trans (le_max_left _ _) hτ.1, y, ?_, hθy⟩
  -- y ≥ c √(s(τ) G_d(τ))
  have hτT0 : T0 ≤ τ := le_trans hT''T0 hτ.1
  have hτpos : 0 < τ := lt_of_lt_of_le hT0pos hτT0
  have hsτ : L.s τ ≤ L.s T := Spread.s_mono L (mem_Ici.mpr hτpos.le) (mem_Ici.mpr hTpos.le) hτ.2
  have hGτ : L.Gd d τ ≤ L.Gd d T := by
    have := Gd_lin d hT0pos.le hγT0 hτT0 hτ.2
    have : 0 ≤ (1 - (d : ℝ) * γSup) * (T - τ) :=
      mul_nonneg (by linarith) (by linarith [hτ.2])
    linarith
  have hprod : L.s τ * L.Gd d τ ≤ L.s T * L.Gd d T :=
    mul_le_mul hsτ hGτ (hGT0 τ hτT0) (le_trans (L.s_nonneg hτpos.le) hsτ)
  have hsq : Real.sqrt (L.s τ * L.Gd d τ) ≤ u := Real.sqrt_le_sqrt hprod
  have := hy.1
  rw [hyc] at this
  have : c * Real.sqrt (L.s τ * L.Gd d τ) ≤ c * u := mul_le_mul_of_nonneg_left hsq hc0.le
  linarith

end GrowingHost

/-
  GrowingHost/ColsonBreakEnergy.lean

  rev4 Theorem (colson-break)(a): the radial logarithmic energy inequality on a window
  I = [y_c - 1, y_c + 1] (y_c ≥ 2), with the weight h(y) = y^{d-1} q(y)², q(y) = 1 - (y - y_c)²:
      E(t) = ∫_I h ln N̂(·, t),
      E(b) - E(a) ≥ -(s(b) - s(a)) Q + (G_d(b) - G_d(a)) H - B (b - a) H,
  where H = ∫_I h, Q = ∫_I y^{d-1} q'², provided N̂ > 0 on I × (t₀, ∞) and N̂ ≤ B on I × [a, b].
  Testing the equation against h/N̂ and integrating by parts once against the divergence form
  y^{1-d} ∂_y(y^{d-1} (1 - M̂) ∂_y N̂) eliminates M̂_y (pointwise identity `point_alg`).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.ColsonBreakBasic

open Real Set Filter Topology MeasureTheory
open scoped Interval

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.ColsonBreak

open MaxPrinciple (slice)

variable {L : GrowthLaw} {d : ℕ} {κ : ℝ}

/-- q(y) = 1 - (y - y_c)². -/
def qf (yc y : ℝ) : ℝ := 1 - (y - yc) ^ 2
/-- h(y) = y^{d-1} q(y)². -/
def hw (d : ℕ) (yc y : ℝ) : ℝ := y ^ (d - 1) * qf yc y ^ 2
/-- H = ∫_I h. -/
def Hc (d : ℕ) (yc : ℝ) : ℝ := ∫ y in (yc - 1)..(yc + 1), hw d yc y
/-- Q = ∫_I y^{d-1} q'². -/
def Qc (d : ℕ) (yc : ℝ) : ℝ := ∫ y in (yc - 1)..(yc + 1), y ^ (d - 1) * (-(2 * (y - yc))) ^ 2
/-- E(t) = ∫_I h ln N̂(·, t). -/
def Efun (sol : ColsonSol L d κ .M1) (yc t : ℝ) : ℝ :=
  ∫ y in (yc - 1)..(yc + 1), hw d yc y * Real.log (sol.NHat y t)

lemma qf_hasDerivAt (yc y : ℝ) : HasDerivAt (qf yc) (-(2 * (y - yc))) y := by
  unfold qf
  have := ((((hasDerivAt_id y).sub_const yc).pow 2)).const_sub 1
  refine this.congr_deriv ?_
  simp

lemma qf_end_hi (yc : ℝ) : qf yc (yc + 1) = 0 := by unfold qf; ring
lemma qf_end_lo (yc : ℝ) : qf yc (yc - 1) = 0 := by unfold qf; ring

lemma pow_deriv_rel (hd : 0 < d) {y : ℝ} (hy : 0 < y) :
    ((d - 1 : ℕ) : ℝ) * y ^ (d - 1 - 1) = ((d : ℝ) - 1) / y * y ^ (d - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rcases k with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

/-- **Pointwise algebra** of the log-energy identity: with J = w a' N_y, Φ = q² J / N,
w q² N_t / N ≥ G Φ' - G w q'² + (γ_d - B) w q². -/
lemma point_alg {G a' q q' N Ny Nyy My w w' D' γd Bd Nt : ℝ} (hG : 0 ≤ G) (ha0 : 0 ≤ a')
    (ha1 : a' ≤ 1) (hN : 0 < N) (hw : 0 ≤ w) (hNB : N ≤ Bd) (hw' : w' = D' * w)
    (hNt : Nt = G * (a' * (Nyy + D' * Ny) - My * Ny) + γd * N - N ^ 2) :
    G * (2 * q * q' * (w * a' * Ny) / N + q ^ 2 * (w' * a' * Ny + w * (-My * Ny + a' * Nyy)) / N -
        q ^ 2 * (w * a' * Ny) * Ny / N ^ 2) - G * (w * q' ^ 2) + (γd - Bd) * (w * q ^ 2) ≤
      w * q ^ 2 * (Nt / N) := by
  subst hw' hNt
  have hid : w * q ^ 2 * ((G * (a' * (Nyy + D' * Ny) - My * Ny) + γd * N - N ^ 2) / N) -
      (G * (2 * q * q' * (w * a' * Ny) / N +
        q ^ 2 * (D' * w * a' * Ny + w * (-My * Ny + a' * Nyy)) / N -
        q ^ 2 * (w * a' * Ny) * Ny / N ^ 2) - G * (w * q' ^ 2) + (γd - Bd) * (w * q ^ 2)) =
      G * w * a' * (q * (Ny / N) - q') ^ 2 + G * w * (1 - a') * q' ^ 2 + w * q ^ 2 * (Bd - N) := by
    field_simp
    ring
  have h1 : 0 ≤ G * w * a' * (q * (Ny / N) - q') ^ 2 := by positivity
  have h2 : 0 ≤ G * w * (1 - a') * q' ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hG hw) (by linarith)) (sq_nonneg _)
  have h3 : 0 ≤ w * q ^ 2 * (Bd - N) := mul_nonneg (by positivity) (by linarith)
  linarith

section window
variable (sol : ColsonSol L d κ .M1) (yc τ : ℝ)

/-- J(y) = y^{d-1} (1 - M̂) N̂_y. -/
def Jf (y : ℝ) : ℝ := y ^ (d - 1) * (1 - sol.MHat y τ) * sol.NHat_y y τ
/-- J'(y). -/
def J'f (y : ℝ) : ℝ :=
  (((d - 1 : ℕ) : ℝ) * y ^ (d - 1 - 1)) * (1 - sol.MHat y τ) * sol.NHat_y y τ +
    y ^ (d - 1) * (-sol.MHat_y y τ * sol.NHat_y y τ + (1 - sol.MHat y τ) * sol.NHat_yy y τ)
/-- Φ(y) = q² J / N̂. -/
def Phif (y : ℝ) : ℝ := qf yc y ^ 2 * Jf sol τ y / sol.NHat y τ
/-- Φ'(y). -/
def Phi'f (y : ℝ) : ℝ :=
  2 * qf yc y * (-(2 * (y - yc))) * Jf sol τ y / sol.NHat y τ +
    qf yc y ^ 2 * J'f sol τ y / sol.NHat y τ -
    qf yc y ^ 2 * Jf sol τ y * sol.NHat_y y τ / sol.NHat y τ ^ 2

end window

variable {sol : ColsonSol L d κ .M1}

lemma Jf_hasDerivAt {y τ : ℝ} (hy : 0 < y) (hτ : 0 < τ) :
    HasDerivAt (Jf sol τ) (J'f sol τ y) y := by
  have hp : HasDerivAt (fun r : ℝ => r ^ (d - 1)) (((d - 1 : ℕ) : ℝ) * y ^ (d - 1 - 1)) y :=
    hasDerivAt_pow (d - 1) y
  have hm : HasDerivAt (fun r => 1 - sol.MHat r τ) (-sol.MHat_y y τ) y := by
    simpa using (sol.hasDeriv_My y hy τ hτ).const_sub 1
  have hn : HasDerivAt (fun r => sol.NHat_y r τ) (sol.NHat_yy y τ) y := sol.hasDeriv_Nyy y hy τ hτ
  refine ((hp.mul hm).mul hn).congr_deriv ?_
  unfold J'f; simp only [Pi.mul_apply]; ring

lemma Phif_hasDerivAt {yc y τ : ℝ} (hy : 0 < y) (hτ : 0 < τ) (hN : 0 < sol.NHat y τ) :
    HasDerivAt (Phif sol yc τ) (Phi'f sol yc τ y) y := by
  have hq := (qf_hasDerivAt yc y).pow 2
  have hJ := Jf_hasDerivAt (sol := sol) hy hτ
  have hNd : HasDerivAt (fun r => sol.NHat r τ) (sol.NHat_y y τ) y :=
    (sol.hasDeriv_Ny y hy.le τ hτ).hasDerivAt (Ici_mem_nhds hy)
  refine ((hq.mul hJ).div hNd hN.ne').congr_deriv ?_
  unfold Phi'f
  simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat]
  field_simp
  ring

/-- Continuity on the window of the functions entering the integrals. -/
lemma win_sub {yc : ℝ} (hyc : 2 ≤ yc) {y : ℝ} (hy : y ∈ Icc (yc - 1) (yc + 1)) : 0 < y := by
  linarith [hy.1]

lemma win_sub' {yc : ℝ} (hyc : 2 ≤ yc) : Icc (yc - 1) (yc + 1) ⊆ Ici 0 := fun _ hy =>
  le_of_lt (win_sub hyc hy)

lemma Phi'f_contOn {yc τ : ℝ} (hyc : 2 ≤ yc) (hτ : 0 < τ)
    (hpos : ∀ y ∈ Icc (yc - 1) (yc + 1), 0 < sol.NHat y τ) :
    ContinuousOn (Phi'f sol yc τ) (Icc (yc - 1) (yc + 1)) := by
  have hs : Icc (yc - 1) (yc + 1) ⊆ Ici 0 := win_sub' hyc
  have hN := (slice sol.N_cont hτ).mono hs
  have hNy := (slice sol.cont_Ny hτ).mono hs
  have hNyy := (slice sol.cont_Nyy hτ).mono hs
  have hM := (slice sol.M_cont hτ).mono hs
  have hMy := (slice sol.cont_My hτ).mono hs
  have hne : ∀ y ∈ Icc (yc - 1) (yc + 1), sol.NHat y τ ≠ 0 := fun y hy => (hpos y hy).ne'
  have hne2 : ∀ y ∈ Icc (yc - 1) (yc + 1), sol.NHat y τ ^ 2 ≠ 0 :=
    fun y hy => pow_ne_zero 2 (hpos y hy).ne'
  have hq : Continuous (qf yc) := by unfold qf; fun_prop
  have hJ : ContinuousOn (Jf sol τ) (Icc (yc - 1) (yc + 1)) := by
    unfold Jf
    exact ((continuous_pow _).continuousOn.mul (continuousOn_const.sub hM)).mul hNy
  have hJ' : ContinuousOn (J'f sol τ) (Icc (yc - 1) (yc + 1)) := by
    unfold J'f
    exact ((continuousOn_const.mul (continuous_pow _).continuousOn).mul
      (continuousOn_const.sub hM)).mul hNy |>.add
      ((continuous_pow _).continuousOn.mul ((hMy.neg.mul hNy).add
        ((continuousOn_const.sub hM).mul hNyy)))
  unfold Phi'f
  refine ((((continuousOn_const.mul hq.continuousOn).mul (by fun_prop)).mul hJ).div hN hne).add
    (((hq.continuousOn.pow 2).mul hJ').div hN hne) |>.sub ?_
  exact (((hq.continuousOn.pow 2).mul hJ).mul hNy).div (hN.pow 2) hne2

lemma ratio_contOn {yc τ : ℝ} (hyc : 2 ≤ yc) (hτ : 0 < τ)
    (hpos : ∀ y ∈ Icc (yc - 1) (yc + 1), 0 < sol.NHat y τ) :
    ContinuousOn (fun y => hw d yc y * (sol.NHat_t y τ / sol.NHat y τ))
      (Icc (yc - 1) (yc + 1)) := by
  have hs : Icc (yc - 1) (yc + 1) ⊆ Ici 0 := win_sub' hyc
  have hN := (slice sol.N_cont hτ).mono hs
  have hNt := (slice sol.cont_Nt hτ).mono hs
  have hw : Continuous (hw d yc) := by unfold hw qf; fun_prop
  exact hw.continuousOn.mul (hNt.div hN (fun y hy => (hpos y hy).ne'))

lemma hw_contOn (yc : ℝ) : Continuous (hw d yc) := by unfold hw qf; fun_prop

lemma qw_cont (yc : ℝ) : Continuous (fun y : ℝ => y ^ (d - 1) * (-(2 * (y - yc))) ^ 2) := by
  fun_prop

/-- **Lower bound for E'.**  If N̂ > 0 and N̂ ≤ B on I at time τ, then
(1 - dγ - B) H - g⁻² Q ≤ ∫_I h N̂_t / N̂. -/
lemma deriv_lower (hd : 0 < d) {yc τ Bd : ℝ} (hyc : 2 ≤ yc) (hτ : 0 < τ)
    (hpos : ∀ y ∈ Icc (yc - 1) (yc + 1), 0 < sol.NHat y τ)
    (hNB : ∀ y ∈ Icc (yc - 1) (yc + 1), sol.NHat y τ ≤ Bd) :
    (1 - (d : ℝ) * L.gamma τ - Bd) * Hc d yc - (L.g τ)⁻¹ ^ 2 * Qc d yc ≤
      ∫ y in (yc - 1)..(yc + 1), hw d yc y * (sol.NHat_t y τ / sol.NHat y τ) := by
  set G := (L.g τ)⁻¹ ^ 2 with hGdef
  obtain ⟨hG0, _⟩ := L.diffCoef_mem hτ.le
  have hab : yc - 1 ≤ yc + 1 := by linarith
  set γd := 1 - (d : ℝ) * L.gamma τ
  have hPc := Phi'f_contOn (sol := sol) hyc hτ hpos
  have hRc := ratio_contOn (sol := sol) hyc hτ hpos
  have iP : IntervalIntegrable (Phi'f sol yc τ) volume (yc - 1) (yc + 1) :=
    hPc.intervalIntegrable_of_Icc hab
  have iQ : IntervalIntegrable (fun y : ℝ => y ^ (d - 1) * (-(2 * (y - yc))) ^ 2) volume
      (yc - 1) (yc + 1) := (qw_cont yc).intervalIntegrable _ _
  have iH : IntervalIntegrable (hw d yc) volume (yc - 1) (yc + 1) :=
    (hw_contOn yc).intervalIntegrable _ _
  have iR := hRc.intervalIntegrable_of_Icc (μ := volume) hab
  -- ∫ Φ' = 0
  have hPhi0 : ∫ y in (yc - 1)..(yc + 1), Phi'f sol yc τ y = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Phif sol yc τ)]
    · unfold Phif; rw [qf_end_hi, qf_end_lo]; simp
    · intro y hy
      rw [uIcc_of_le hab] at hy
      exact Phif_hasDerivAt (win_sub hyc hy) hτ (hpos y hy)
    · exact iP
  -- pointwise inequality
  have hpt : ∀ y ∈ Icc (yc - 1) (yc + 1),
      G * Phi'f sol yc τ y - G * (y ^ (d - 1) * (-(2 * (y - yc))) ^ 2) + (γd - Bd) * hw d yc y ≤
        hw d yc y * (sol.NHat_t y τ / sol.NHat y τ) := by
    intro y hy
    have hy0 : 0 < y := win_sub hyc hy
    have hN := hpos y hy
    have hM0 := sol.M_nonneg y hy0.le τ hτ.le
    have hM1 := sol.M_le_one y hy0.le τ hτ.le
    have h := point_alg (G := G) (a' := 1 - sol.MHat y τ) (q := qf yc y) (q' := -(2 * (y - yc)))
      (N := sol.NHat y τ) (Ny := sol.NHat_y y τ) (Nyy := sol.NHat_yy y τ) (My := sol.MHat_y y τ)
      (w := y ^ (d - 1)) (w' := ((d - 1 : ℕ) : ℝ) * y ^ (d - 1 - 1)) (D' := ((d : ℝ) - 1) / y)
      (γd := γd) (Bd := Bd) (Nt := sol.NHat_t y τ) hG0.le (by linarith) (by linarith) hN
      (by positivity) (hNB y hy) (pow_deriv_rel hd hy0) (by rw [sol.tumour_pde y hy0 τ hτ])
    unfold Phi'f Jf J'f hw
    convert h using 2
  have hmono := intervalIntegral.integral_mono_on hab
    (((iP.const_mul G).sub (iQ.const_mul G)).add (iH.const_mul (γd - Bd))) iR hpt
  rw [intervalIntegral.integral_add ((iP.const_mul G).sub (iQ.const_mul G)) (iH.const_mul _),
    intervalIntegral.integral_sub (iP.const_mul G) (iQ.const_mul G),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hPhi0] at hmono
  unfold Hc Qc
  linarith

/-- **Differentiability of E.** -/
lemma E_hasDerivAt {yc t0 τ : ℝ} (hyc : 2 ≤ yc) (ht0 : 0 ≤ t0) (hτ : t0 < τ)
    (hpos : ∀ y ∈ Icc (yc - 1) (yc + 1), ∀ σ > t0, 0 < sol.NHat y σ) :
    HasDerivAt (Efun sol yc)
      (∫ y in (yc - 1)..(yc + 1), hw d yc y * (sol.NHat_t y τ / sol.NHat y τ)) τ := by
  have hab : yc - 1 ≤ yc + 1 := by linarith
  set t' := (t0 + τ) / 2 with ht'
  have ht'0 : t0 < t' := by rw [ht']; linarith
  have ht'τ : t' < τ := by rw [ht']; linarith
  set K := Icc (yc - 1) (yc + 1) ×ˢ Icc t' (τ + 1) with hK
  have hKsub : K ⊆ Ici 0 ×ˢ Ioi 0 := fun p hp =>
    ⟨(win_sub hyc hp.1).le, lt_of_le_of_lt ht0 (lt_of_lt_of_le ht'0 hp.2.1)⟩
  have hKpos : ∀ p ∈ K, sol.NHat p.1 p.2 ≠ 0 := fun p hp =>
    (hpos p.1 hp.1 p.2 (lt_of_lt_of_le ht'0 hp.2.1)).ne'
  have hFc : ContinuousOn (fun p : ℝ × ℝ => hw d yc p.1 * (sol.NHat_t p.1 p.2 / sol.NHat p.1 p.2))
      K := ((hw_contOn yc).comp continuous_fst).continuousOn.mul
      ((sol.cont_Nt.mono hKsub).div (sol.N_cont.mono hKsub) hKpos)
  obtain ⟨Cb, hCb⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hFc
  have hsI : Ι (yc - 1) (yc + 1) ⊆ Icc (yc - 1) (yc + 1) := by
    rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self
  have hposσ : ∀ σ > t0, ∀ y ∈ Icc (yc - 1) (yc + 1), sol.NHat y σ ≠ 0 :=
    fun σ hσ y hy => (hpos y hy σ hσ).ne'
  have hlogc : ∀ σ > t0, ContinuousOn (fun y => hw d yc y * Real.log (sol.NHat y σ))
      (Icc (yc - 1) (yc + 1)) := fun σ hσ =>
    (hw_contOn yc).continuousOn.mul (((slice sol.N_cont (lt_of_le_of_lt ht0 hσ)).mono
      (win_sub' hyc)).log (hposσ σ hσ))
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := yc - 1) (b := yc + 1)
    (F := fun σ y => hw d yc y * Real.log (sol.NHat y σ))
    (F' := fun σ y => hw d yc y * (sol.NHat_t y σ / sol.NHat y σ))
    (x₀ := τ) (s := Ioo t' (τ + 1)) (bound := fun _ => Cb)
    (Ioo_mem_nhds ht'τ (by linarith)) ?_ ?_ ?_ ?_ (intervalIntegrable_const (μ := volume)) ?_
  · exact key.2
  · filter_upwards [Ioi_mem_nhds hτ] with σ hσ
    exact ((hlogc σ hσ).mono hsI).aestronglyMeasurable measurableSet_uIoc
  · exact (hlogc τ hτ).intervalIntegrable_of_Icc hab
  · exact ((ratio_contOn (sol := sol) hyc (lt_of_le_of_lt ht0 hτ)
      (fun y hy => hpos y hy τ hτ)).mono hsI).aestronglyMeasurable measurableSet_uIoc
  · refine Eventually.of_forall fun y hy σ hσ => ?_
    exact hCb (y, σ) ⟨hsI hy, hσ.1.le, hσ.2.le⟩
  · refine Eventually.of_forall fun y hy σ hσ => ?_
    have hy' := hsI hy
    have hσ0 : t0 < σ := lt_trans ht'0 hσ.1
    have hd := (sol.hasDeriv_Nt y (win_sub hyc hy').le σ (lt_of_le_of_lt ht0 hσ0)).log
      (hposσ σ hσ0 y hy')
    exact (hd.const_mul (hw d yc y)).congr_deriv (by ring)

/-- **A weaker form of rev4 Theorem (colson-break)(a), sufficient for (b): logarithmic energy
    inequality** on windows [y_c - 1, y_c + 1] with y_c ≥ 2 and the unnormalised weight
    y^{d-1}(1 - (y - y_c)²)², assuming N̂ > 0 on the window, with the term ∫∫ φ² N̂ replaced by
    its bound B·(b - a)·∫ weight when N̂ ≤ B.  The paper's general form (any φ, any R) is not
    formalized. -/
theorem energy_ineq (hd : 0 < d) {yc t0 a b Bd : ℝ} (hyc : 2 ≤ yc) (ht0 : 0 ≤ t0)
    (ha : t0 < a) (hab : a ≤ b)
    (hpos : ∀ y ∈ Icc (yc - 1) (yc + 1), ∀ σ > t0, 0 < sol.NHat y σ)
    (hNB : ∀ y ∈ Icc (yc - 1) (yc + 1), ∀ σ ∈ Icc a b, sol.NHat y σ ≤ Bd) :
    -(L.s b - L.s a) * Qc d yc + (L.Gd d b - L.Gd d a) * Hc d yc - Bd * (b - a) * Hc d yc ≤
      Efun sol yc b - Efun sol yc a := by
  set F := fun σ => Efun sol yc σ + L.s σ * Qc d yc - L.Gd d σ * Hc d yc + Bd * σ * Hc d yc
    with hF
  have hderiv : ∀ σ ∈ Icc a b, HasDerivAt F
      ((∫ y in (yc - 1)..(yc + 1), hw d yc y * (sol.NHat_t y σ / sol.NHat y σ)) +
        (L.g σ)⁻¹ ^ 2 * Qc d yc - (1 - (d : ℝ) * L.gamma σ) * Hc d yc + Bd * 1 * Hc d yc) σ := by
    intro σ hσ
    have hσ0 : t0 < σ := lt_of_lt_of_le ha hσ.1
    have hσp : 0 < σ := lt_of_le_of_lt ht0 hσ0
    exact ((((E_hasDerivAt hyc ht0 hσ0 hpos).add ((L.hasDerivAt_s hσp).mul_const _)).sub
      ((L.hasDerivAt_Gd d hσp.le).mul_const _)).add
      (((hasDerivAt_id σ).const_mul Bd).mul_const _))
  have hmono : MonotoneOn F (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact HasDerivAt.continuousOn hderiv
    · intro σ hσ
      rw [interior_Icc] at hσ
      exact (hderiv σ (Ioo_subset_Icc_self hσ)).differentiableAt.differentiableWithinAt
    · intro σ hσ
      rw [interior_Icc] at hσ
      rw [(hderiv σ (Ioo_subset_Icc_self hσ)).deriv]
      have hσ0 : t0 < σ := lt_trans ha hσ.1
      have hσp : 0 < σ := lt_of_le_of_lt ht0 hσ0
      have := deriv_lower (sol := sol) (L := L) hd hyc hσp (Bd := Bd)
        (fun y hy => hpos y hy σ hσ0) (fun y hy => hNB y hy σ (Ioo_subset_Icc_self hσ))
      linarith
  have h := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp only [hF] at h
  linarith

end GrowingHost.ColsonBreak

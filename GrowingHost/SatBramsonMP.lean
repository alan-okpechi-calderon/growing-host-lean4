/-
  GrowingHost/SatBramsonMP.lean

  Comparison machinery for the STATIC radial Fisher–KPP equation
      Z_σ = Z_rr + ((d-1)/r) Z_r + Z - Z²      (Z : FKPPSol L1 d)
  on moving bounded domains, used for the logarithmic Bramson bounds (`SatBramson*.lean`).

  * `dirichlet_mp_drift`: weak maximum principle on a non-cylindrical compact domain
    {t ∈ [t₀,T], α(t) ≤ y ≤ β(t)} for w_t ≤ a(t) w_yy + b(y,t) w_y + K w (a ≥ 0), Dirichlet data.
    Same proof as `MovingMP.dirichlet_mp`; at an interior spatial maximum w_y = 0, so the drift
    term vanishes.
  * `static_lower_moving`, `static_upper_moving`: sub- and super-solution comparison for Z on such a
    domain contained in (0,∞) × [t₀, ∞).
  * `static_gauss`: global Gaussian upper bound Z(r,σ) ≤ C₀ e^{σ - r²/(4σ + C₀)} for data
    Z(r,0) ≤ C₀ e^{-r²/C₀} (comparison with an explicit super-solution via `compare_general`).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatRadialStatic
import GrowingHost.MovingMP

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatBramson

open GrowingHost.MovingMP GrowingHost.SatRadial GrowingHost.Spread

/-- **Weak maximum principle with drift on a non-cylindrical bounded domain.** -/
theorem dirichlet_mp_drift {t0 T : ℝ} (hT : t0 ≤ T) {α β : ℝ → ℝ}
    (hαβ : ∀ t ∈ Icc t0 T, α t ≤ β t)
    (hα : ContinuousOn α (Icc t0 T)) (hβ : ContinuousOn β (Icc t0 T))
    {w wt wy wyy : ℝ → ℝ → ℝ} {a : ℝ → ℝ} {b : ℝ → ℝ → ℝ} {K : ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) (Dom t0 T α β))
    (ha : ∀ t ∈ Ioc t0 T, 0 ≤ a t)
    (hdt : ∀ t ∈ Ioc t0 T, ∀ y ∈ Ioo (α t) (β t), HasDerivAt (fun τ => w y τ) (wt y t) t)
    (hdy : ∀ t ∈ Ioc t0 T, ∀ y ∈ Ioo (α t) (β t), HasDerivAt (fun r => w r t) (wy y t) y)
    (hdyy : ∀ t ∈ Ioc t0 T, ∀ y ∈ Ioo (α t) (β t), HasDerivAt (fun r => wy r t) (wyy y t) y)
    (hineq : ∀ t ∈ Ioc t0 T, ∀ y ∈ Ioo (α t) (β t), 0 < w y t →
      wt y t ≤ a t * wyy y t + b y t * wy y t + K * w y t)
    (hleft : ∀ t ∈ Icc t0 T, w (α t) t ≤ 0) (hright : ∀ t ∈ Icc t0 T, w (β t) t ≤ 0)
    (hinit : ∀ y ∈ Icc (α t0) (β t0), w y t0 ≤ 0) :
    ∀ t ∈ Icc t0 T, ∀ y ∈ Icc (α t) (β t), w y t ≤ 0 := by
  set μ := |K| + 1 with hμ
  set D := Dom t0 T α β
  have hDc : IsCompact D := isCompact_Dom hαβ hα hβ
  have hne : D.Nonempty := ⟨(α t0, t0), ⟨⟨le_rfl, hT⟩, le_rfl, hαβ t0 ⟨le_rfl, hT⟩⟩⟩
  have hvc : ContinuousOn (fun p : ℝ × ℝ => Real.exp (-μ * p.2) * w p.1 p.2) D :=
    ((continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn).mul hcont
  obtain ⟨p1, hp1, hmax⟩ := hDc.exists_isMaxOn hne hvc
  intro t ht y hy
  by_contra hcon
  push Not at hcon
  have hmem : (y, t) ∈ D := ⟨ht, hy⟩
  have hv1 : Real.exp (-μ * t) * w y t ≤ Real.exp (-μ * p1.2) * w p1.1 p1.2 := hmax hmem
  have hw1 : 0 < w p1.1 p1.2 := by
    have := mul_pos (exp_pos (-μ * t)) hcon
    by_contra h; push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos (exp_pos (-μ * p1.2)).le h
    linarith
  obtain ⟨y1, t1⟩ := p1
  simp only at hw1 hv1 hmax
  obtain ⟨ht1, hy1⟩ := hp1
  simp only at ht1 hy1
  have ht1' : t1 ∈ Ioc t0 T := by
    refine ⟨lt_of_le_of_ne ht1.1 ?_, ht1.2⟩
    rintro rfl
    exact absurd (hinit y1 hy1) (not_le.mpr hw1)
  have hy1' : y1 ∈ Ioo (α t1) (β t1) := by
    refine ⟨lt_of_le_of_ne hy1.1 ?_, lt_of_le_of_ne hy1.2 ?_⟩
    · rintro rfl; exact absurd (hleft t1 ht1) (not_le.mpr hw1)
    · rintro rfl; exact absurd (hright t1 ht1) (not_le.mpr hw1)
  have hloc : IsLocalMax (fun r => w r t1) y1 := by
    filter_upwards [Ioo_mem_nhds hy1'.1 hy1'.2] with r hr
    have h := hmax (show (r, t1) ∈ D from ⟨ht1, hr.1.le, hr.2.le⟩)
    simp only [Set.mem_ofPred_eq] at h
    exact le_of_mul_le_mul_left h (exp_pos _)
  have hyy : wyy y1 t1 ≤ 0 := by
    refine second_deriv_nonpos_of_localMax hloc ?_ (hdyy t1 ht1' y1 hy1')
    filter_upwards [Ioo_mem_nhds hy1'.1 hy1'.2] with r hr using hdy t1 ht1' r hr
  have hy0 : wy y1 t1 = 0 := hloc.hasDerivAt_eq_zero (hdy t1 ht1' y1 hy1')
  have hgd : HasDerivAt (fun τ => Real.exp (-μ * τ) * w y1 τ)
      (Real.exp (-μ * t1) * (-μ) * w y1 t1 + Real.exp (-μ * t1) * wt y1 t1) t1 := by
    have he : HasDerivAt (fun τ => Real.exp (-μ * τ)) (Real.exp (-μ * t1) * (-μ)) t1 := by
      have := ((hasDerivAt_id t1).const_mul (-μ)).exp
      simpa using this
    exact he.mul (hdt t1 ht1' y1 hy1')
  have hleft_ev : ∀ᶠ τ in 𝓝[<] t1, Real.exp (-μ * τ) * w y1 τ ≤ Real.exp (-μ * t1) * w y1 t1 := by
    have hsub : 𝓝[<] t1 ≤ 𝓝[Icc t0 T] t1 := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT ht1'.1]
      exact nhdsWithin_mono _ (fun τ hτ => ⟨hτ.1.le, hτ.2.le.trans ht1.2⟩)
    have hαc : ∀ᶠ τ in 𝓝[Icc t0 T] t1, α τ < y1 :=
      (hα t1 ht1).eventually (gt_mem_nhds hy1'.1)
    have hβc : ∀ᶠ τ in 𝓝[Icc t0 T] t1, y1 < β τ :=
      (hβ t1 ht1).eventually (lt_mem_nhds hy1'.2)
    filter_upwards [hsub hαc, hsub hβc, hsub self_mem_nhdsWithin] with τ h1 h2 h3
    exact hmax (show (y1, τ) ∈ D from ⟨h3, h1.le, h2.le⟩)
  have hg' := deriv_nonneg_of_left_max hgd hleft_ev
  have hwt : μ * w y1 t1 ≤ wt y1 t1 := by
    have he := exp_pos (-μ * t1)
    have : 0 ≤ Real.exp (-μ * t1) * (wt y1 t1 - μ * w y1 t1) := by linarith
    have := (mul_nonneg_iff_of_pos_left he).mp this
    linarith
  have hin := hineq t1 ht1' y1 hy1' hw1
  rw [hy0, mul_zero, add_zero] at hin
  have hay := mul_nonpos_of_nonneg_of_nonpos (ha t1 ht1') hyy
  have hK : K * w y1 t1 < μ * w y1 t1 :=
    mul_lt_mul_of_pos_right (by rw [hμ]; linarith [le_abs_self K]) hw1
  linarith

lemma Dom_sub {t0 T : ℝ} (ht0 : 0 ≤ t0) {α β : ℝ → ℝ} (hα0 : ∀ t ∈ Icc t0 T, 0 < α t) :
    Dom t0 T α β ⊆ Ici (0:ℝ) ×ˢ Ici 0 := fun p hp =>
  ⟨((hα0 p.2 hp.1).trans_le hp.2.1).le, ht0.trans hp.1.1⟩

/-- **Lower comparison for the static equation on a moving domain.** -/
theorem static_lower_moving {d : ℕ} (Z : FKPPSol L1 d)
    (hZc : ContinuousOn (fun p : ℝ × ℝ => Z.uHat p.1 p.2) (Ici 0 ×ˢ Ici 0))
    {t0 T : ℝ} (ht0 : 0 ≤ t0) (hT : t0 ≤ T) {α β : ℝ → ℝ}
    (hαβ : ∀ t ∈ Icc t0 T, α t ≤ β t)
    (hα : ContinuousOn α (Icc t0 T)) (hβ : ContinuousOn β (Icc t0 T))
    (hα0 : ∀ t ∈ Icc t0 T, 0 < α t)
    {P Pt Pr Prr : ℝ → ℝ → ℝ}
    (hPc : ContinuousOn (fun p : ℝ × ℝ => P p.1 p.2) (Dom t0 T α β))
    (hdt : ∀ t ∈ Ioc t0 T, ∀ y ∈ Ioo (α t) (β t), HasDerivAt (fun τ => P y τ) (Pt y t) t)
    (hdy : ∀ t ∈ Ioc t0 T, ∀ y ∈ Ioo (α t) (β t), HasDerivAt (fun r => P r t) (Pr y t) y)
    (hdyy : ∀ t ∈ Ioc t0 T, ∀ y ∈ Ioo (α t) (β t), HasDerivAt (fun r => Pr r t) (Prr y t) y)
    (hsub : ∀ t ∈ Ioc t0 T, ∀ y ∈ Ioo (α t) (β t), Z.uHat y t < P y t →
      Pt y t ≤ Prr y t + ((d : ℝ) - 1) / y * Pr y t + P y t - P y t ^ 2)
    (hleft : ∀ t ∈ Icc t0 T, P (α t) t ≤ Z.uHat (α t) t)
    (hright : ∀ t ∈ Icc t0 T, P (β t) t ≤ Z.uHat (β t) t)
    (hinit : ∀ y ∈ Icc (α t0) (β t0), P y t0 ≤ Z.uHat y t0) :
    ∀ t ∈ Icc t0 T, ∀ y ∈ Icc (α t) (β t), P y t ≤ Z.uHat y t := by
  have hpos : ∀ t ∈ Ioc t0 T, ∀ y ∈ Ioo (α t) (β t), 0 < y ∧ 0 < t := fun t ht y hy =>
    ⟨(hα0 t ⟨ht.1.le, ht.2⟩).trans hy.1, lt_of_le_of_lt ht0 ht.1⟩
  have hmp := dirichlet_mp_drift hT hαβ hα hβ
    (w := fun y t => P y t - Z.uHat y t)
    (wt := fun y t => Pt y t - Z.uHat_t y t)
    (wy := fun y t => Pr y t - Z.uHat_y y t)
    (wyy := fun y t => Prr y t - Z.uHat_yy y t)
    (a := fun _ => 1) (b := fun y _ => ((d : ℝ) - 1) / y) (K := 1)
    (hPc.sub (hZc.mono (Dom_sub ht0 hα0)))
    (fun _ _ => zero_le_one)
    (fun t ht y hy => (hdt t ht y hy).sub
      (Z.hasDeriv_t y (hpos t ht y hy).1.le t (hpos t ht y hy).2))
    (fun t ht y hy => (hdy t ht y hy).sub
      ((Z.hasDeriv_y y (hpos t ht y hy).1.le t (hpos t ht y hy).2).hasDerivAt
        (Ici_mem_nhds (hpos t ht y hy).1)))
    (fun t ht y hy => (hdyy t ht y hy).sub
      (Z.hasDeriv_yy y (hpos t ht y hy).1 t (hpos t ht y hy).2))
    (fun t ht y hy hw => by
      obtain ⟨hy0, ht0'⟩ := hpos t ht y hy
      have hpde := static_pde Z hy0 ht0'
      have hu0 := Z.nonneg y hy0.le t ht0'.le
      have hlt : Z.uHat y t < P y t := by linarith
      have hs := hsub t ht y hy hlt
      have k2 : 0 ≤ (P y t - Z.uHat y t) * (P y t + Z.uHat y t) :=
        mul_nonneg (by linarith) (by linarith)
      rw [hpde]
      nlinarith)
    (fun t ht => by linarith [hleft t ht])
    (fun t ht => by linarith [hright t ht])
    (fun y hy => by linarith [hinit y hy])
  intro t ht y hy
  have := hmp t ht y hy
  linarith

/-- **Upper comparison for the static equation on a moving domain** (linear super-solution). -/
theorem static_upper_moving {d : ℕ} (Z : FKPPSol L1 d)
    (hZc : ContinuousOn (fun p : ℝ × ℝ => Z.uHat p.1 p.2) (Ici 0 ×ˢ Ici 0))
    {t0 T : ℝ} (ht0 : 0 ≤ t0) (hT : t0 ≤ T) {α β : ℝ → ℝ}
    (hαβ : ∀ t ∈ Icc t0 T, α t ≤ β t)
    (hα : ContinuousOn α (Icc t0 T)) (hβ : ContinuousOn β (Icc t0 T))
    (hα0 : ∀ t ∈ Icc t0 T, 0 < α t)
    {Q Qt Qr Qrr : ℝ → ℝ → ℝ}
    (hQc : ContinuousOn (fun p : ℝ × ℝ => Q p.1 p.2) (Dom t0 T α β))
    (hdt : ∀ t ∈ Ioc t0 T, ∀ y ∈ Ioo (α t) (β t), HasDerivAt (fun τ => Q y τ) (Qt y t) t)
    (hdy : ∀ t ∈ Ioc t0 T, ∀ y ∈ Ioo (α t) (β t), HasDerivAt (fun r => Q r t) (Qr y t) y)
    (hdyy : ∀ t ∈ Ioc t0 T, ∀ y ∈ Ioo (α t) (β t), HasDerivAt (fun r => Qr r t) (Qrr y t) y)
    (hsup : ∀ t ∈ Ioc t0 T, ∀ y ∈ Ioo (α t) (β t),
      Qrr y t + ((d : ℝ) - 1) / y * Qr y t + Q y t ≤ Qt y t)
    (hleft : ∀ t ∈ Icc t0 T, Z.uHat (α t) t ≤ Q (α t) t)
    (hright : ∀ t ∈ Icc t0 T, Z.uHat (β t) t ≤ Q (β t) t)
    (hinit : ∀ y ∈ Icc (α t0) (β t0), Z.uHat y t0 ≤ Q y t0) :
    ∀ t ∈ Icc t0 T, ∀ y ∈ Icc (α t) (β t), Z.uHat y t ≤ Q y t := by
  have hpos : ∀ t ∈ Ioc t0 T, ∀ y ∈ Ioo (α t) (β t), 0 < y ∧ 0 < t := fun t ht y hy =>
    ⟨(hα0 t ⟨ht.1.le, ht.2⟩).trans hy.1, lt_of_le_of_lt ht0 ht.1⟩
  have hmp := dirichlet_mp_drift hT hαβ hα hβ
    (w := fun y t => Z.uHat y t - Q y t)
    (wt := fun y t => Z.uHat_t y t - Qt y t)
    (wy := fun y t => Z.uHat_y y t - Qr y t)
    (wyy := fun y t => Z.uHat_yy y t - Qrr y t)
    (a := fun _ => 1) (b := fun y _ => ((d : ℝ) - 1) / y) (K := 1)
    ((hZc.mono (Dom_sub ht0 hα0)).sub hQc)
    (fun _ _ => zero_le_one)
    (fun t ht y hy => (Z.hasDeriv_t y (hpos t ht y hy).1.le t (hpos t ht y hy).2).sub
      (hdt t ht y hy))
    (fun t ht y hy => ((Z.hasDeriv_y y (hpos t ht y hy).1.le t (hpos t ht y hy).2).hasDerivAt
        (Ici_mem_nhds (hpos t ht y hy).1)).sub (hdy t ht y hy))
    (fun t ht y hy => (Z.hasDeriv_yy y (hpos t ht y hy).1 t (hpos t ht y hy).2).sub
      (hdyy t ht y hy))
    (fun t ht y hy _ => by
      obtain ⟨hy0, ht0'⟩ := hpos t ht y hy
      have hpde := static_pde Z hy0 ht0'
      have hs := hsup t ht y hy
      have : 0 ≤ Z.uHat y t ^ 2 := sq_nonneg _
      rw [hpde]
      nlinarith)
    (fun t ht => by linarith [hleft t ht])
    (fun t ht => by linarith [hright t ht])
    (fun y hy => by linarith [hinit y hy])
  intro t ht y hy
  have := hmp t ht y hy
  linarith

/-! ### Global Gaussian upper bound -/

/-- G(r,σ) = C₀ exp(σ - r²/(4σ + C₀)). -/
def gauss (C0 r σ : ℝ) : ℝ := C0 * Real.exp (σ - r ^ 2 / (4 * σ + C0))

def gaussT (C0 r σ : ℝ) : ℝ := gauss C0 r σ * (1 + 4 * r ^ 2 / (4 * σ + C0) ^ 2)

def gaussR (C0 r σ : ℝ) : ℝ := gauss C0 r σ * (-(2 * r / (4 * σ + C0)))

def gaussRR (C0 r σ : ℝ) : ℝ :=
  gauss C0 r σ * ((2 * r / (4 * σ + C0)) ^ 2 - 2 / (4 * σ + C0))

lemma gauss_hasDerivAt_t {C0 r σ : ℝ} (h : 4 * σ + C0 ≠ 0) :
    HasDerivAt (fun τ => gauss C0 r τ) (gaussT C0 r σ) σ := by
  have h1 : HasDerivAt (fun τ => 4 * τ + C0) 4 σ := by
    simpa using ((hasDerivAt_id σ).const_mul 4).add_const C0
  have h2 : HasDerivAt (fun τ => τ - r ^ 2 / (4 * τ + C0))
      (1 - (-(r ^ 2 * 4) / (4 * σ + C0) ^ 2)) σ := by
    have := (h1.inv h).const_mul (r ^ 2)
    refine (hasDerivAt_id σ).sub (by simpa [div_eq_mul_inv] using this) |>.congr_deriv ?_
    ring
  have h3 := (h2.exp).const_mul C0
  refine h3.congr_deriv ?_
  unfold gaussT gauss
  field_simp
  ring

lemma gauss_hasDerivAt_r (C0 r σ : ℝ) :
    HasDerivAt (fun x => gauss C0 x σ) (gaussR C0 r σ) r := by
  have h2 : HasDerivAt (fun x => σ - x ^ 2 / (4 * σ + C0)) (-(2 * r / (4 * σ + C0))) r := by
    have := ((hasDerivAt_pow 2 r).div_const (4 * σ + C0)).const_sub σ
    refine this.congr_deriv ?_
    push_cast; ring
  have h3 := (h2.exp).const_mul C0
  refine h3.congr_deriv ?_
  unfold gaussR gauss; ring

lemma gaussR_hasDerivAt_r (C0 r σ : ℝ) :
    HasDerivAt (fun x => gaussR C0 x σ) (gaussRR C0 r σ) r := by
  have h1 := gauss_hasDerivAt_r C0 r σ
  have h2 : HasDerivAt (fun x => -(2 * x / (4 * σ + C0))) (-(2 / (4 * σ + C0))) r := by
    have := (((hasDerivAt_id r).const_mul 2).div_const (4 * σ + C0)).neg
    simp only [id, mul_one] at this
    exact this
  refine (h1.mul h2).congr_deriv ?_
  unfold gaussRR gaussR
  ring

lemma gauss_pos {C0 : ℝ} (hC0 : 0 < C0) (r σ : ℝ) : 0 < gauss C0 r σ :=
  mul_pos hC0 (exp_pos _)

lemma gauss_contOn (C0 : ℝ) (hC0 : 0 < C0) :
    ContinuousOn (fun p : ℝ × ℝ => gauss C0 p.1 p.2) (Ici 0 ×ˢ Ici 0) := by
  unfold gauss
  refine continuousOn_const.mul (continuous_exp.comp_continuousOn ?_)
  refine continuousOn_snd.sub (ContinuousOn.div (continuousOn_fst.pow 2)
    ((continuousOn_const.mul continuousOn_snd).add continuousOn_const) ?_)
  intro p hp
  have : (0:ℝ) ≤ p.2 := hp.2
  positivity

/-- **Global Gaussian upper bound.** -/
theorem static_gauss {d : ℕ} (hd : 0 < d) (Z : FKPPSol L1 d)
    {C0 : ℝ} (hC0 : 0 < C0) (htail : ∀ r ≥ 0, Z.uHat r 0 ≤ C0 * Real.exp (-(r ^ 2) / C0)) :
    ∀ r ≥ 0, ∀ σ > 0, Z.uHat r σ ≤ gauss C0 r σ := by
  obtain ⟨M, -, hM⟩ := Z.bdd
  have hDpos : ∀ σ : ℝ, 0 ≤ σ → 0 < 4 * σ + C0 := fun σ hσ => by positivity
  have hcI : ∀ {f : ℝ → ℝ → ℝ}, ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Ici 0 ×ˢ Ici 0) →
      ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Ici 0 ×ˢ Ioi 0) :=
    fun h => h.mono (prod_mono le_rfl Ioi_subset_Ici_self)
  have hGc := gauss_contOn C0 hC0
  have hden : ContinuousOn (fun p : ℝ × ℝ => 4 * p.2 + C0) (Ici 0 ×ˢ Ici 0) :=
    (continuousOn_const.mul continuousOn_snd).add continuousOn_const
  have hden0 : ∀ p ∈ Ici (0:ℝ) ×ˢ Ici 0, 4 * p.2 + C0 ≠ 0 := fun p hp =>
    (hDpos p.2 hp.2).ne'
  have hGTc : ContinuousOn (fun p : ℝ × ℝ => gaussT C0 p.1 p.2) (Ici 0 ×ˢ Ici 0) := by
    unfold gaussT
    exact hGc.mul (continuousOn_const.add (((continuousOn_const.mul (continuousOn_fst.pow 2))).div
      (hden.pow 2) (fun p hp => pow_ne_zero 2 (hden0 p hp))))
  have hGRc : ContinuousOn (fun p : ℝ × ℝ => gaussR C0 p.1 p.2) (Ici 0 ×ˢ Ici 0) := by
    unfold gaussR
    exact hGc.mul ((continuousOn_const.mul continuousOn_fst).div hden hden0).neg
  have hGRRc : ContinuousOn (fun p : ℝ × ℝ => gaussRR C0 p.1 p.2) (Ici 0 ×ˢ Ici 0) := by
    unfold gaussRR
    exact hGc.mul ((((continuousOn_const.mul continuousOn_fst).div hden hden0).pow 2).sub
      (continuousOn_const.div hden hden0))
  have key := compare_general L1 d hd le_rfl Z.uHat Z.uHat_t Z.uHat_y Z.uHat_yy
    (gauss C0) (gaussT C0) (gaussR C0) (gaussRR C0)
    (trace_shift_sol Z le_rfl) (trace_shift_of_contOn (t0 := 0) hGc)
    Z.cont Z.cont_t Z.cont_y Z.cont_yy (hcI hGc) (hcI hGTc) (hcI hGRc) (hcI hGRRc)
    (fun y hy t ht => Z.hasDeriv_t y hy t ht) (fun y hy t ht => Z.hasDeriv_y y hy t ht)
    (fun y hy t ht => Z.hasDeriv_yy y hy t ht) (fun t ht => Z.neumann t ht)
    (fun y _ t ht => gauss_hasDerivAt_t (hDpos t ht.le).ne')
    (fun y _ t _ => (gauss_hasDerivAt_r C0 y t).hasDerivWithinAt)
    (fun y _ t _ => gaussR_hasDerivAt_r C0 y t)
    (fun t _ => by simp [gaussR])
    (B := M) (fun y hy t ht => hM y hy t ht.le)
    (fun y _ t _ => (gauss_pos hC0 y t).le) ?_ ?_ ?_
  · exact key
  · intro y hy t ht hlt
    rw [Z.pde y hy t ht, L1_g, L1_gamma]
    have hu := Z.nonneg y hy.le t ht.le
    have : gauss C0 y t * Z.uHat y t ≤ Z.uHat y t ^ 2 := by nlinarith
    simp only [inv_one, one_pow, one_mul, mul_zero, sub_zero]
    linarith
  · intro y hy t _ _
    rw [L1_g, L1_gamma]
    simp only [inv_one, one_pow, one_mul, mul_zero, sub_zero]
    have hD := hDpos t (le_of_lt ‹0 < t›)
    have hG := gauss_pos hC0 y t
    have e : gaussT C0 y t - (gaussRR C0 y t + ((d : ℝ) - 1) / y * gaussR C0 y t +
        gauss C0 y t) = gauss C0 y t * (2 * d / (4 * t + C0)) := by
      unfold gaussT gaussRR gaussR
      field_simp
      ring
    have : 0 ≤ gauss C0 y t * (2 * d / (4 * t + C0)) := by positivity
    have : 0 ≤ gauss C0 y t ^ 2 := sq_nonneg _
    linarith
  · intro y hy
    simpa [gauss, neg_div] using htail y hy

end GrowingHost.SatBramson

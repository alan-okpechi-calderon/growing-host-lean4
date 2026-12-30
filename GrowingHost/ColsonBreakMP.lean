/-
  GrowingHost/ColsonBreakMP.lean

  `dirichlet_mp_var`: the weak maximum principle `MovingMP.dirichlet_mp` for
      w_t ≤ a(y,t) w_yy + b(y,t) w_y + K w   (where w > 0),   a ≥ 0,
  with Dirichlet data on a moving compact domain.  Same proof as `dirichlet_mp`; the drift term
  vanishes at an interior spatial maximum.

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.MovingMP

open Real Set Filter Topology

noncomputable section

namespace GrowingHost.ColsonBreak

open MovingMP

/-- **Weak maximum principle with a variable diffusion coefficient a(y,t) ≥ 0 and an arbitrary
drift b(y,t)** on the non-cylindrical domain of `MovingMP.dirichlet_mp`.  At an interior spatial
maximum w_y = 0, so the drift never enters (no bound on b is needed). -/
theorem dirichlet_mp_var {t0 T : ℝ} (hT : t0 ≤ T) {α β : ℝ → ℝ}
    (hαβ : ∀ t ∈ Icc t0 T, α t ≤ β t)
    (hα : ContinuousOn α (Icc t0 T)) (hβ : ContinuousOn β (Icc t0 T))
    {w wt wy wyy : ℝ → ℝ → ℝ} {a b : ℝ → ℝ → ℝ} {K : ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) (Dom t0 T α β))
    (ha : ∀ t ∈ Ioc t0 T, ∀ y ∈ Ioo (α t) (β t), 0 ≤ a y t)
    (hdt : ∀ t ∈ Ioc t0 T, ∀ y ∈ Ioo (α t) (β t), HasDerivAt (fun τ => w y τ) (wt y t) t)
    (hdy : ∀ t ∈ Ioc t0 T, ∀ y ∈ Ioo (α t) (β t), HasDerivAt (fun r => w r t) (wy y t) y)
    (hdyy : ∀ t ∈ Ioc t0 T, ∀ y ∈ Ioo (α t) (β t), HasDerivAt (fun r => wy r t) (wyy y t) y)
    (hineq : ∀ t ∈ Ioc t0 T, ∀ y ∈ Ioo (α t) (β t), 0 < w y t →
      wt y t ≤ a y t * wyy y t + b y t * wy y t + K * w y t)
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
  -- spatial local maximum
  have hloc : IsLocalMax (fun r => w r t1) y1 := by
    filter_upwards [Ioo_mem_nhds hy1'.1 hy1'.2] with r hr
    have h := hmax (show (r, t1) ∈ D from ⟨ht1, hr.1.le, hr.2.le⟩)
    simp only [Set.mem_ofPred_eq] at h
    exact le_of_mul_le_mul_left h (exp_pos _)
  have hyy : wyy y1 t1 ≤ 0 := by
    refine second_deriv_nonpos_of_localMax hloc ?_ (hdyy t1 ht1' y1 hy1')
    filter_upwards [Ioo_mem_nhds hy1'.1 hy1'.2] with r hr using hdy t1 ht1' r hr
  -- temporal one-sided maximum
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
  have hwy0 : wy y1 t1 = 0 := hloc.hasDerivAt_eq_zero (hdy t1 ht1' y1 hy1')
  have hin := hineq t1 ht1' y1 hy1' hw1
  rw [hwy0, mul_zero, add_zero] at hin
  have hay := mul_nonpos_of_nonneg_of_nonpos (ha t1 ht1' y1 hy1') hyy
  have hK : K * w y1 t1 < μ * w y1 t1 :=
    mul_lt_mul_of_pos_right (by rw [hμ]; linarith [le_abs_self K]) hw1
  linarith


end GrowingHost.ColsonBreak

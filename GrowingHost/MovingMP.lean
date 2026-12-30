/-
  GrowingHost/MovingMP.lean

  A weak maximum principle on a non-cylindrical bounded space–time domain
      D = {(y, t) : t ∈ [t₀, T], α(t) ≤ y ≤ β(t)}
  with Dirichlet data (`dirichlet_mp`), and its use as a lower comparison principle for the
  1D growing-host Fisher–KPP equation on a moving interval (`fkpp_moving_lower`).

  Proof of `dirichlet_mp` (classical, pointwise).  D is compact (image of [0,1] × [t₀,T]), so
  v = e^{-μt} w (μ = |K| + 1) attains its maximum on D at some (y₁, t₁).  If w > 0 somewhere then
  w(y₁, t₁) > 0, so (y₁, t₁) is neither on the initial line nor on the lateral boundary; hence
  y₁ is an interior spatial maximum (w_y = 0, w_yy ≤ 0) and t ↦ v(y₁, t) has a left maximum at
  t₁ (α, β continuous), so v_t ≥ 0, i.e. w_t ≥ μ w.  The differential inequality
  w_t ≤ a w_yy + K w (a ≥ 0) then gives μ w ≤ K w < μ w, a contradiction.  Only one-variable
  derivatives at single points are used (no joint differentiability, no integrals).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.Comparison

open Real Set Filter Topology

noncomputable section

namespace GrowingHost.MovingMP

/-- A function with a left local maximum at `t` has non-negative derivative there. -/
lemma deriv_nonneg_of_left_max {g : ℝ → ℝ} {g' t : ℝ} (hd : HasDerivAt g g' t)
    (hle : ∀ᶠ τ in 𝓝[<] t, g τ ≤ g t) : 0 ≤ g' := by
  have hs := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono _ (show Iio t ⊆ {t}ᶜ from fun y hy => ne_of_lt hy))
  refine ge_of_tendsto hs ?_
  filter_upwards [hle, self_mem_nhdsWithin] with τ h1 (h2 : τ < t)
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith) (by linarith)

/-- At a local maximum, a second derivative is non-positive. -/
lemma second_deriv_nonpos_of_localMax {f f' : ℝ → ℝ} {x f'' : ℝ} (hmax : IsLocalMax f x)
    (hd : ∀ᶠ y in 𝓝 x, HasDerivAt f (f' y) y) (hdd : HasDerivAt f' f'' x) : f'' ≤ 0 := by
  by_contra h
  push Not at h
  have h0 : f' x = 0 := hmax.hasDerivAt_eq_zero hd.self_of_nhds
  have hs := (hasDerivAt_iff_tendsto_slope.mp hdd).mono_left
    (nhdsWithin_mono _ (show Ioi x ⊆ {x}ᶜ from fun y hy => ne_of_gt hy))
  have hpos : ∀ᶠ y in 𝓝[>] x, 0 < slope f' x y := hs.eventually (lt_mem_nhds h)
  have hall : ∀ᶠ y in 𝓝[>] x, 0 < slope f' x y ∧ HasDerivAt f (f' y) y ∧ f y ≤ f x :=
    hpos.and ((hd.filter_mono nhdsWithin_le_nhds).and (hmax.filter_mono nhdsWithin_le_nhds))
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp hall
  set y := (x + u) / 2
  have hxy : x < y := by simp only [y]; linarith [hu.out]
  have hyu : y < u := by simp only [y]; linarith [hu.out]
  have hgood : ∀ z ∈ Ioc x y, 0 < f' z ∧ HasDerivAt f (f' z) z ∧ f z ≤ f x := by
    intro z hz
    obtain ⟨a1, a2, a3⟩ := hsub ⟨hz.1, lt_of_le_of_lt hz.2 hyu⟩
    refine ⟨?_, a2, a3⟩
    rw [slope_def_field, h0, sub_zero] at a1
    exact (div_pos_iff_of_pos_right (by linarith [hz.1])).mp a1
  have hfc : ContinuousOn f (Icc x y) := by
    intro z hz
    rcases eq_or_lt_of_le hz.1 with h1 | h1
    · subst h1; exact hd.self_of_nhds.continuousAt.continuousWithinAt
    · exact (hgood z ⟨h1, hz.2⟩).2.1.continuousAt.continuousWithinAt
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope f f' hxy hfc
    (fun z hz => (hgood z ⟨hz.1, hz.2.le⟩).2.1)
  have h1 := (hgood c ⟨hc.1, hc.2.le⟩).1
  have h2 := (hgood y ⟨hxy, le_rfl⟩).2.2
  rw [hceq] at h1
  have : 0 < f y - f x := (div_pos_iff_of_pos_right (by linarith)).mp h1
  linarith

/-- The non-cylindrical domain {(y,t) : t ∈ [t0,T], α t ≤ y ≤ β t}. -/
def Dom (t0 T : ℝ) (α β : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Icc t0 T ∧ p.1 ∈ Icc (α p.2) (β p.2)}

lemma isCompact_Dom {t0 T : ℝ} {α β : ℝ → ℝ} (hαβ : ∀ t ∈ Icc t0 T, α t ≤ β t)
    (hα : ContinuousOn α (Icc t0 T)) (hβ : ContinuousOn β (Icc t0 T)) :
    IsCompact (Dom t0 T α β) := by
  have heq : Dom t0 T α β =
      (fun q : ℝ × ℝ => (α q.2 + q.1 * (β q.2 - α q.2), q.2)) '' (Icc 0 1 ×ˢ Icc t0 T) := by
    ext ⟨y, t⟩
    constructor
    · rintro ⟨ht, hy⟩
      have hab := hαβ t ht
      rcases eq_or_lt_of_le hab with h | h
      · refine ⟨(0, t), ⟨⟨le_rfl, zero_le_one⟩, ht⟩, ?_⟩
        simp only [Prod.mk.injEq, and_true]
        have : y = α t := le_antisymm (h ▸ hy.2) hy.1
        rw [this]; ring
      · refine ⟨((y - α t) / (β t - α t), t), ⟨⟨?_, ?_⟩, ht⟩, ?_⟩
        · exact div_nonneg (by linarith [hy.1]) (by linarith)
        · rw [div_le_one (by linarith)]; linarith [hy.2]
        · simp only [Prod.mk.injEq, and_true]
          field_simp
          ring
    · rintro ⟨⟨l, s⟩, ⟨hl, hs⟩, hq⟩
      simp only [Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      have hab := hαβ s hs
      refine ⟨hs, ?_, ?_⟩
      · show α s ≤ α s + l * (β s - α s)
        nlinarith [hl.1]
      · show α s + l * (β s - α s) ≤ β s
        nlinarith [hl.2]
  rw [heq]
  refine (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ?_
  have h1 : ContinuousOn (fun q : ℝ × ℝ => α q.2) (Icc 0 1 ×ˢ Icc t0 T) :=
    hα.comp continuous_snd.continuousOn (fun q hq => hq.2)
  have h2 : ContinuousOn (fun q : ℝ × ℝ => β q.2) (Icc 0 1 ×ˢ Icc t0 T) :=
    hβ.comp continuous_snd.continuousOn (fun q hq => hq.2)
  exact (h1.add (continuous_fst.continuousOn.mul (h2.sub h1))).prodMk continuous_snd.continuousOn

/-- **Weak maximum principle on a non-cylindrical bounded domain with Dirichlet data.** -/
theorem dirichlet_mp {t0 T : ℝ} (hT : t0 ≤ T) {α β : ℝ → ℝ}
    (hαβ : ∀ t ∈ Icc t0 T, α t ≤ β t)
    (hα : ContinuousOn α (Icc t0 T)) (hβ : ContinuousOn β (Icc t0 T))
    {w wt wy wyy : ℝ → ℝ → ℝ} {a : ℝ → ℝ} {K : ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) (Dom t0 T α β))
    (ha : ∀ t ∈ Ioc t0 T, 0 ≤ a t)
    (hdt : ∀ t ∈ Ioc t0 T, ∀ y ∈ Ioo (α t) (β t), HasDerivAt (fun τ => w y τ) (wt y t) t)
    (hdy : ∀ t ∈ Ioc t0 T, ∀ y ∈ Ioo (α t) (β t), HasDerivAt (fun r => w r t) (wy y t) y)
    (hdyy : ∀ t ∈ Ioc t0 T, ∀ y ∈ Ioo (α t) (β t), HasDerivAt (fun r => wy r t) (wyy y t) y)
    (hineq : ∀ t ∈ Ioc t0 T, ∀ y ∈ Ioo (α t) (β t), 0 < w y t →
      wt y t ≤ a t * wyy y t + K * w y t)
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
  have hin := hineq t1 ht1' y1 hy1' hw1
  have hay := mul_nonpos_of_nonneg_of_nonpos (ha t1 ht1') hyy
  have hK : K * w y1 t1 < μ * w y1 t1 :=
    mul_lt_mul_of_pos_right (by rw [hμ]; linarith [le_abs_self K]) hw1
  linarith


end GrowingHost.MovingMP

namespace GrowingHost

open MovingMP

/-- **Lower comparison for 1D growing-host Fisher–KPP on a moving interval.**  If `V` is a
classical sub-solution, `V_t ≤ g⁻² V_yy + (1 - γ) V - V²` wherever `V > 0`, on the
non-cylindrical domain D = {t ∈ [t₀, T], α(t) ≤ y ≤ β(t)} ⊂ [0, ∞) × (0, ∞), with `V ≤ 0` on the
lateral boundary and `V ≤ û` at t = t₀, then `V ≤ û` on D. -/
theorem fkpp_moving_lower (L : GrowthLaw) (sol : FKPPSol L 1) {t0 T : ℝ} (ht0 : 0 < t0)
    (hT : t0 ≤ T) {α β : ℝ → ℝ} (hαβ : ∀ t ∈ Icc t0 T, α t ≤ β t)
    (hα : ContinuousOn α (Icc t0 T)) (hβ : ContinuousOn β (Icc t0 T))
    (hα0 : ∀ t ∈ Icc t0 T, 0 ≤ α t)
    {V Vt Vy Vyy : ℝ → ℝ → ℝ}
    (hVc : ContinuousOn (fun p : ℝ × ℝ => V p.1 p.2) (Dom t0 T α β))
    (hdt : ∀ t ∈ Ioc t0 T, ∀ y ∈ Ioo (α t) (β t), HasDerivAt (fun τ => V y τ) (Vt y t) t)
    (hdy : ∀ t ∈ Ioc t0 T, ∀ y ∈ Ioo (α t) (β t), HasDerivAt (fun r => V r t) (Vy y t) y)
    (hdyy : ∀ t ∈ Ioc t0 T, ∀ y ∈ Ioo (α t) (β t), HasDerivAt (fun r => Vy r t) (Vyy y t) y)
    (hsub : ∀ t ∈ Ioc t0 T, ∀ y ∈ Ioo (α t) (β t), 0 < V y t →
      Vt y t ≤ (L.g t)⁻¹ ^ 2 * Vyy y t + (1 - L.gamma t) * V y t - V y t ^ 2)
    (hleft : ∀ t ∈ Icc t0 T, V (α t) t ≤ 0) (hright : ∀ t ∈ Icc t0 T, V (β t) t ≤ 0)
    (hinit : ∀ y ∈ Icc (α t0) (β t0), V y t0 ≤ sol.uHat y t0) :
    ∀ t ∈ Icc t0 T, ∀ y ∈ Icc (α t) (β t), V y t ≤ sol.uHat y t := by
  have hdom : ∀ p ∈ Dom t0 T α β, p ∈ Ici (0:ℝ) ×ˢ Ioi 0 := fun p hp =>
    ⟨(hα0 p.2 hp.1).trans hp.2.1, ht0.trans_le hp.1.1⟩
  have hpos : ∀ t ∈ Ioc t0 T, ∀ y ∈ Ioo (α t) (β t), 0 < y ∧ 0 < t := fun t ht y hy =>
    ⟨lt_of_le_of_lt (hα0 t ⟨ht.1.le, ht.2⟩) hy.1, ht0.trans ht.1⟩
  have hmp := dirichlet_mp hT hαβ hα hβ
    (w := fun y t => V y t - sol.uHat y t)
    (wt := fun y t => Vt y t - sol.uHat_t y t)
    (wy := fun y t => Vy y t - sol.uHat_y y t)
    (wyy := fun y t => Vyy y t - sol.uHat_yy y t)
    (a := fun t => (L.g t)⁻¹ ^ 2) (K := 1)
    (hVc.sub (sol.cont.mono hdom))
    (fun t _ => by positivity)
    (fun t ht y hy => (hdt t ht y hy).sub
      (sol.hasDeriv_t y (hpos t ht y hy).1.le t (hpos t ht y hy).2))
    (fun t ht y hy => (hdy t ht y hy).sub
      ((sol.hasDeriv_y y (hpos t ht y hy).1.le t (hpos t ht y hy).2).hasDerivAt
        (Ici_mem_nhds (hpos t ht y hy).1)))
    (fun t ht y hy => (hdyy t ht y hy).sub
      (sol.hasDeriv_yy y (hpos t ht y hy).1 t (hpos t ht y hy).2))
    (fun t ht y hy hw => by
      obtain ⟨hy0, ht0'⟩ := hpos t ht y hy
      have hpde := sol.pde y hy0 t ht0'
      simp only [Nat.cast_one, sub_self, zero_div, zero_mul, add_zero, one_mul] at hpde
      have hu0 := sol.nonneg y hy0.le t ht0'.le
      have hγ := L.gamma_nonneg ht0'.le
      have hV : 0 < V y t := by linarith
      have hs := hsub t ht y hy hV
      have k2 : 0 ≤ (V y t - sol.uHat y t) * (L.gamma t + V y t + sol.uHat y t) :=
        mul_nonneg hw.le (by linarith)
      rw [hpde]
      nlinarith)
    (fun t ht => by
      have := sol.nonneg (α t) (hα0 t ht) t (ht0.le.trans ht.1)
      linarith [hleft t ht])
    (fun t ht => by
      have := sol.nonneg (β t) ((hα0 t ht).trans (hαβ t ht)) t (ht0.le.trans ht.1)
      linarith [hright t ht])
    (fun y hy => by linarith [hinit y hy])
  intro t ht y hy
  have := hmp t ht y hy
  linarith

end GrowingHost

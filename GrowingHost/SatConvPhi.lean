/-
  GrowingHost/SatConvPhi.lean

  Properties of the critical Fisher–KPP wave Φ₂ (`CriticalKPPWave`) used in the convergence
  step of `StaticCore`:
  * Φ₂' < 0 everywhere (`Phi2'_neg`);
  * |Φ₂'| ≤ e² and Φ₂' → 0 at ±∞ (`neg_Phi2'_le`, `Phi2'_tendsto_atTop`, `Phi2'_tendsto_atBot`);
  * the tail: w(z) := e^z Φ₂(z) satisfies w' = p := e^z (Φ₂ + Φ₂'), p' = e^z Φ₂² > 0, p → 0 at -∞,
    so p > 0 (i.e. -Φ₂' < Φ₂); eventually Φ₂' ≤ -Φ₂/2 (decay e^{-z/2}); p is bounded, with limit
    A := sup p > 0 (`tailA`), and w(z) - A z → B (`tail_asymptotics`): Φ₂(z) = (A z + B + o(1)) e^{-z};
  * two-sided tail bounds k₋ (1+z) e^{-z} ≤ Φ₂(z) ≤ k₊ (1+z) e^{-z} for z ≥ 0 (`tail_bounds`).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatRadialReduce

open Real Set Filter Topology

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatConv

open GrowingHost.SatRadial

/-! ### One-sided consequences of a signed derivative -/

lemma eventually_lt_left_of_deriv_pos {f : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt f d x) (hd : 0 < d) :
    ∀ᶠ y in 𝓝[<] x, f y < f x := by
  have hs := (hasDerivAt_iff_tendsto_slope.1 h).mono_left
    (nhdsWithin_mono x (fun y (hy : y < x) => ne_of_lt hy))
  filter_upwards [hs.eventually (lt_mem_nhds hd), self_mem_nhdsWithin] with y hy hyx
  rw [slope_def_field] at hy
  have hyx' : y - x < 0 := sub_neg.2 hyx
  have := (div_pos_iff.1 hy)
  rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
  · linarith
  · linarith

lemma eventually_gt_left_of_deriv_neg {f : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt f d x) (hd : d < 0) :
    ∀ᶠ y in 𝓝[<] x, f x < f y := by
  have h' : HasDerivAt (fun y => -f y) (-d) x := h.neg
  filter_upwards [eventually_lt_left_of_deriv_pos h' (by linarith)] with y hy
  linarith

variable (W : CriticalKPPWave)

/-! ### Sign of Φ₂' -/

lemma Phi2'_nonpos (z : ℝ) : W.Phi2' z ≤ 0 :=
  (W.hasDeriv1 z).nonpos_of_antitone W.strictAnti.antitone

lemma Phi2''_eq (z : ℝ) : W.Phi2'' z = -2 * W.Phi2' z - W.Phi2 z * (1 - W.Phi2 z) := by
  have := W.ode z; linarith

/-- Φ₂' < 0 everywhere. -/
lemma Phi2'_neg (z : ℝ) : W.Phi2' z < 0 := by
  rcases (Phi2'_nonpos W z).lt_or_eq with h | h
  · exact h
  exfalso
  have hpos := Phi2_pos W z
  have hlt := Phi2_lt_one W z
  have h2 : W.Phi2'' z < 0 := by
    rw [Phi2''_eq, h]; nlinarith
  obtain ⟨y, hy⟩ := (eventually_gt_left_of_deriv_neg (W.hasDeriv2 z) h2).exists
  have := Phi2'_nonpos W y
  linarith

/-! ### Bounds on Φ₂' -/

/-- -Φ₂'(z) ≤ e² (Φ₂(z) - Φ₂(z+1)). -/
lemma neg_Phi2'_le (z : ℝ) : -W.Phi2' z ≤ Real.exp 2 * (W.Phi2 z - W.Phi2 (z + 1)) := by
  -- E(z) = e^{2z} (-Φ₂'(z)) is monotone
  have hE : ∀ x, HasDerivAt (fun x => Real.exp (2 * x) * -W.Phi2' x)
      (Real.exp (2 * x) * (W.Phi2 x * (1 - W.Phi2 x))) x := by
    intro x
    have h1 : HasDerivAt (fun x => Real.exp (2 * x)) (Real.exp (2 * x) * (2 * 1)) x :=
      ((hasDerivAt_id' x).const_mul 2).exp
    have h3 : HasDerivAt (fun x => -W.Phi2' x) (-W.Phi2'' x) x := (W.hasDeriv2 x).neg
    refine (h1.mul h3).congr_deriv ?_
    rw [Phi2''_eq]; ring
  have hmono : Monotone (fun x => Real.exp (2 * x) * -W.Phi2' x) :=
    monotone_of_hasDerivAt_nonneg hE fun x => by
      have := Phi2_pos W x; have := Phi2_lt_one W x
      exact mul_nonneg (Real.exp_pos _).le (by nlinarith)
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope W.Phi2 W.Phi2' (lt_add_one z)
    (Phi2_continuous W).continuousOn (fun x _ => W.hasDeriv1 x)
  rw [show z + 1 - z = 1 by ring, div_one] at hcd
  have hle := hmono hc.1.le
  simp only at hle
  have hq : 0 ≤ -W.Phi2' c := by linarith [Phi2'_nonpos W c]
  have hexp : Real.exp (2 * c) ≤ Real.exp 2 * Real.exp (2 * z) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [hc.2])
  have h3 : Real.exp (2 * z) * -W.Phi2' z ≤ Real.exp (2 * z) * (Real.exp 2 * -W.Phi2' c) := by
    calc Real.exp (2 * z) * -W.Phi2' z ≤ Real.exp (2 * c) * -W.Phi2' c := hle
      _ ≤ (Real.exp 2 * Real.exp (2 * z)) * -W.Phi2' c := mul_le_mul_of_nonneg_right hexp hq
      _ = Real.exp (2 * z) * (Real.exp 2 * -W.Phi2' c) := by ring
  have h4 := le_of_mul_le_mul_left h3 (Real.exp_pos _)
  rw [hcd] at h4
  linarith

lemma abs_Phi2'_le (z : ℝ) : |W.Phi2' z| ≤ Real.exp 2 := by
  rw [abs_of_nonpos (Phi2'_nonpos W z)]
  have h := neg_Phi2'_le W z
  have := Phi2_pos W (z + 1); have := Phi2_lt_one W z
  have : W.Phi2 z - W.Phi2 (z + 1) ≤ 1 := by linarith
  nlinarith [Real.exp_pos 2]

lemma Phi2'_tendsto_atTop : Tendsto W.Phi2' atTop (𝓝 0) := by
  have hd : Tendsto (fun z => Real.exp 2 * (W.Phi2 z - W.Phi2 (z + 1))) atTop (𝓝 0) := by
    have := (W.lim_pos.sub (W.lim_pos.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)))
    simpa using this.const_mul (Real.exp 2)
  have hn : Tendsto (fun z => -W.Phi2' z) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
      (fun z => by linarith [Phi2'_nonpos W z]) (neg_Phi2'_le W)
  simpa using hn.neg

lemma Phi2'_tendsto_atBot : Tendsto W.Phi2' atBot (𝓝 0) := by
  have hd : Tendsto (fun z => Real.exp 2 * (W.Phi2 z - W.Phi2 (z + 1))) atBot (𝓝 0) := by
    have := (W.lim_neg.sub (W.lim_neg.comp (tendsto_atBot_add_const_right atBot 1 tendsto_id)))
    simpa using this.const_mul (Real.exp 2)
  have hn : Tendsto (fun z => -W.Phi2' z) atBot (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
      (fun z => by linarith [Phi2'_nonpos W z]) (neg_Phi2'_le W)
  simpa using hn.neg

/-! ### The tail: w = e^z Φ₂, p = w' -/

/-- w(z) = e^z Φ₂(z). -/
def tailW (z : ℝ) : ℝ := Real.exp z * W.Phi2 z

/-- p(z) = e^z (Φ₂(z) + Φ₂'(z)) = w'(z). -/
def tailP (z : ℝ) : ℝ := Real.exp z * (W.Phi2 z + W.Phi2' z)

lemma hasDerivAt_tailW (z : ℝ) : HasDerivAt (tailW W) (tailP W z) z := by
  have := (Real.hasDerivAt_exp z).mul (W.hasDeriv1 z)
  refine this.congr_deriv ?_
  unfold tailP; ring

lemma hasDerivAt_tailP (z : ℝ) :
    HasDerivAt (tailP W) (Real.exp z * W.Phi2 z ^ 2) z := by
  have := (Real.hasDerivAt_exp z).mul ((W.hasDeriv1 z).add (W.hasDeriv2 z))
  refine this.congr_deriv ?_
  simp only [Pi.add_apply]
  rw [Phi2''_eq]; ring

lemma tailP_strictMono : StrictMono (tailP W) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_tailP W) fun z =>
    mul_pos (Real.exp_pos _) (pow_pos (Phi2_pos W z) 2)

lemma tailP_tendsto_atBot : Tendsto (tailP W) atBot (𝓝 0) := by
  have ha : Tendsto (fun z => Real.exp z * (1 + Real.exp 2)) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.mul_const (1 + Real.exp 2)
  refine squeeze_zero_norm' (Eventually.of_forall fun z => ?_) ha
  rw [Real.norm_eq_abs, tailP, abs_mul, abs_of_pos (Real.exp_pos z)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos z).le
  have h1 := abs_Phi2'_le W z
  have h2 := Phi2_pos W z; have h3 := Phi2_lt_one W z
  calc |W.Phi2 z + W.Phi2' z| ≤ |W.Phi2 z| + |W.Phi2' z| := abs_add_le _ _
    _ ≤ 1 + Real.exp 2 := by rw [abs_of_pos h2]; linarith

/-- p > 0, i.e. -Φ₂' < Φ₂. -/
lemma tailP_pos (z : ℝ) : 0 < tailP W z := by
  have h0 : 0 ≤ tailP W (z - 1) := by
    refine le_of_tendsto (tailP_tendsto_atBot W) ?_
    filter_upwards [eventually_le_atBot (z - 1)] with w hw
    exact (tailP_strictMono W).monotone hw
  linarith [tailP_strictMono W (show z - 1 < z by linarith)]

lemma tailW_zero : tailW W 0 = 1 / 2 := by simp [tailW, W.norm_zero]

lemma tailW_pos (z : ℝ) : 0 < tailW W z := mul_pos (Real.exp_pos z) (Phi2_pos W z)

/-- Mean-value bounds for w: for a ≤ z, p(a)(z - a) ≤ w(z) - w(a) ≤ p(z)(z - a). -/
lemma tailW_sub_bounds {a z : ℝ} (h : a ≤ z) :
    tailP W a * (z - a) ≤ tailW W z - tailW W a ∧ tailW W z - tailW W a ≤ tailP W z * (z - a) := by
  rcases h.lt_or_eq with h | h
  · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (tailW W) (tailP W) h
      (fun x _ => (hasDerivAt_tailW W x).continuousAt.continuousWithinAt)
      (fun x _ => hasDerivAt_tailW W x)
    have hza : 0 < z - a := by linarith
    have e : tailW W z - tailW W a = tailP W c * (z - a) := by
      rw [hcd]; field_simp
    rw [e]
    exact ⟨mul_le_mul_of_nonneg_right ((tailP_strictMono W).monotone hc.1.le) hza.le,
      mul_le_mul_of_nonneg_right ((tailP_strictMono W).monotone hc.2.le) hza.le⟩
  · subst h; simp

/-! ### Decay of Φ₂: eventually Φ₂' ≤ -Φ₂/2 -/

/-- r = -Φ₂'/Φ₂ satisfies r' = (1 - r)² - Φ₂. -/
lemma hasDerivAt_ratio (z : ℝ) :
    HasDerivAt (fun z => -W.Phi2' z / W.Phi2 z)
      ((1 - (-W.Phi2' z / W.Phi2 z)) ^ 2 - W.Phi2 z) z := by
  have hp := (Phi2_pos W z).ne'
  have := ((W.hasDeriv2 z).neg).div (W.hasDeriv1 z) hp
  refine this.congr_deriv ?_
  simp only [Pi.neg_apply]
  rw [Phi2''_eq]
  field_simp
  ring

lemma eventually_ratio : ∃ z1 : ℝ, ∀ z ≥ z1, -W.Phi2 z / 2 ≥ W.Phi2' z := by
  set r : ℝ → ℝ := fun z => -W.Phi2' z / W.Phi2 z with hr
  have hrd : ∀ z, HasDerivAt r ((1 - r z) ^ 2 - W.Phi2 z) z := hasDerivAt_ratio W
  have hrc : Continuous r := continuous_iff_continuousAt.2 fun z => (hrd z).continuousAt
  have hrpos : ∀ z, 0 < r z := fun z =>
    div_pos (by linarith [Phi2'_neg W z]) (Phi2_pos W z)
  obtain ⟨z0, hz0⟩ : ∃ z0, ∀ z ≥ z0, W.Phi2 z ≤ 1 / 8 :=
    eventually_atTop.1 (W.lim_pos.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1 / 8)))
  -- Claim A: r exceeds 1/2 somewhere after z0
  obtain ⟨z1, hz1, hrz1⟩ : ∃ z1 ≥ z0, 1 / 2 < r z1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope r (fun z => (1 - r z) ^ 2 - W.Phi2 z)
      (show z0 < z0 + 8 by linarith) hrc.continuousOn (fun x _ => hrd x)
    have h1 := hcon c (by linarith [hc.1])
    have h2 := hz0 c (by linarith [hc.1])
    have h3 : 1 / 8 ≤ (1 - r c) ^ 2 - W.Phi2 c := by nlinarith
    rw [hcd, show z0 + 8 - z0 = 8 by ring] at h3
    have h4 := hcon (z0 + 8) (by linarith)
    have h5 := hrpos z0
    have : 1 ≤ r (z0 + 8) - r z0 := by linarith [(le_div_iff₀ (by norm_num : (0:ℝ) < 8)).1 h3]
    linarith
  -- Claim B: r ≥ 1/2 on [z1, ∞)
  have hB : ∀ z ≥ z1, 1 / 2 ≤ r z := by
    intro z2 hz2
    by_contra hcon
    push Not at hcon
    set S := {z : ℝ | z1 ≤ z ∧ z ≤ z2 ∧ r z ≤ 1 / 2} with hS
    have hSc : IsClosed S := by
      refine (isClosed_le continuous_const continuous_id).inter
        ((isClosed_le continuous_id continuous_const).inter (isClosed_le hrc continuous_const))
    have hSne : S.Nonempty := ⟨z2, hz2, le_rfl, hcon.le⟩
    have hSb : BddBelow S := ⟨z1, fun z hz => hz.1⟩
    have hm := hSc.csInf_mem hSne hSb
    set zs := sInf S
    have hzs1 : z1 < zs := by
      rcases hm.1.lt_or_eq with h | h
      · exact h
      · exfalso; rw [← h] at hm; linarith [hm.2.2]
    have hd : 0 < (1 - r zs) ^ 2 - W.Phi2 zs := by
      have := hz0 zs (by linarith); nlinarith [hm.2.2]
    obtain ⟨y, hy1, hy2⟩ := ((eventually_lt_left_of_deriv_pos (hrd zs) hd).and
      (Ioo_mem_nhdsLT hzs1)).exists
    have hyS : y ∈ S := ⟨hy2.1.le, by linarith [hy2.2, hm.2.1], by linarith [hm.2.2]⟩
    linarith [csInf_le hSb hyS, hy2.2]
  refine ⟨z1, fun z hz => ?_⟩
  have h := hB z hz
  have hp := Phi2_pos W z
  rw [hr] at h
  simp only at h
  rw [le_div_iff₀ hp] at h
  linarith

/-- Exponential decay: there is z₁ ≥ 0 with e^{z/2} Φ₂(z) ≤ e^{z₁/2} Φ₂(z₁) for z ≥ z₁. -/
lemma Phi2_decay : ∃ z1 ≥ (0 : ℝ), ∀ z ≥ z1,
    Real.exp (z / 2) * W.Phi2 z ≤ Real.exp (z1 / 2) * W.Phi2 z1 := by
  obtain ⟨z1, hz1⟩ := eventually_ratio W
  set z2 := max z1 0
  have hd : ∀ x, HasDerivAt (fun z => Real.exp (z / 2) * W.Phi2 z)
      (Real.exp (x / 2) * (W.Phi2 x / 2 + W.Phi2' x)) x := by
    intro x
    have h1 : HasDerivAt (fun z => Real.exp (z / 2)) (Real.exp (x / 2) * (1 / 2)) x :=
      ((hasDerivAt_id' x).div_const 2).exp
    refine (h1.mul (W.hasDeriv1 x)).congr_deriv ?_
    ring
  have hanti : AntitoneOn (fun z => Real.exp (z / 2) * W.Phi2 z) (Ici z2) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).hasDerivWithinAt)
      (fun x hx => ?_)
    rw [interior_Ici] at hx
    have := hz1 x (le_trans (le_max_left _ _) hx.le)
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  exact ⟨z2, le_max_right _ _, fun z hz => hanti ((Set.mem_Ici.2 le_rfl)) hz hz⟩

/-- Antiderivative used twice: d/dz [-2K(z - a + 3) e^{-z/2}] = K (z - a + 1) e^{-z/2}. -/
lemma hasDerivAt_expTail (K a z : ℝ) :
    HasDerivAt (fun z => -2 * K * (z - a + 3) * Real.exp (-(z / 2)))
      (K * (z - a + 1) * Real.exp (-(z / 2))) z := by
  have h1 : HasDerivAt (fun z => Real.exp (-(z / 2))) (Real.exp (-(z / 2)) * -(1 / 2)) z :=
    ((hasDerivAt_id' z).div_const 2).neg.exp
  have h2 : HasDerivAt (fun z => -2 * K * (z - a + 3)) (-2 * K * 1) z :=
    (((hasDerivAt_id' z).sub_const a).add_const 3).const_mul (-2 * K)
  refine (h2.mul h1).congr_deriv ?_
  ring

/-- p is bounded above. -/
lemma tailP_bddAbove : BddAbove (Set.range (tailP W)) := by
  obtain ⟨z1, hz10, hdec⟩ := Phi2_decay W
  set C := Real.exp (z1 / 2) * W.Phi2 z1 with hC
  have hC0 : 0 ≤ C := (mul_pos (Real.exp_pos _) (Phi2_pos W z1)).le
  have hPhi : ∀ z ≥ z1, W.Phi2 z ≤ C * Real.exp (-(z / 2)) := by
    intro z hz
    have := hdec z hz
    have e : W.Phi2 z = Real.exp (z / 2) * W.Phi2 z * Real.exp (-(z / 2)) := by
      rw [mul_comm (Real.exp (z / 2)), mul_assoc, ← Real.exp_add]; simp
    rw [e]; exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  set w1 := tailW W z1
  have hw1 : 0 < w1 := tailW_pos W z1
  set H : ℝ → ℝ := fun z => -2 * C * (z - z1 + 3) * Real.exp (-(z / 2)) with hH
  set F : ℝ → ℝ := fun z => (w1 + tailP W z) * Real.exp (-H z) with hF
  have hHd := hasDerivAt_expTail C z1
  have hFd : ∀ x, HasDerivAt F (Real.exp (-H x) *
      (Real.exp x * W.Phi2 x ^ 2 - C * (x - z1 + 1) * Real.exp (-(x / 2)) * (w1 + tailP W x))) x := by
    intro x
    have h1 := ((hasDerivAt_tailP W x).const_add w1).mul (hHd x).neg.exp
    refine h1.congr_deriv ?_
    simp only [hH, Pi.neg_apply]; ring
  have hanti : AntitoneOn F (Ici z1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun x _ => (hFd x).continuousAt.continuousWithinAt) (fun x _ => (hFd x).hasDerivWithinAt)
      (fun x hx => ?_)
    rw [interior_Ici] at hx
    have hx' : z1 ≤ x := hx.le
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    -- e^x Φ² = Φ · w ≤ C e^{-x/2} (w1 + p (x - z1)) ≤ C (x - z1 + 1) e^{-x/2} (w1 + p)
    have hpx := tailP_pos W x
    have hwx := (tailW_sub_bounds W hx').2
    have e1 : Real.exp x * W.Phi2 x ^ 2 = W.Phi2 x * tailW W x := by unfold tailW; ring
    have h2 : W.Phi2 x * tailW W x ≤ C * Real.exp (-(x / 2)) * (w1 + tailP W x * (x - z1)) :=
      mul_le_mul (hPhi x hx') (by linarith) (tailW_pos W x).le
        (mul_nonneg hC0 (Real.exp_pos _).le)
    have h3 : w1 + tailP W x * (x - z1) ≤ (x - z1 + 1) * (w1 + tailP W x) := by
      nlinarith
    have h4 : C * Real.exp (-(x / 2)) * (w1 + tailP W x * (x - z1)) ≤
        C * Real.exp (-(x / 2)) * ((x - z1 + 1) * (w1 + tailP W x)) :=
      mul_le_mul_of_nonneg_left h3 (mul_nonneg hC0 (Real.exp_pos _).le)
    rw [e1]; nlinarith
  refine ⟨(w1 + tailP W z1) * Real.exp (-H z1), ?_⟩
  rintro _ ⟨z, rfl⟩
  have hbound : ∀ x ≥ z1, tailP W x ≤ (w1 + tailP W z1) * Real.exp (-H z1) := by
    intro x hx
    have h1 := hanti (Set.mem_Ici.2 le_rfl) hx hx
    simp only [hF] at h1
    have hHx : H x ≤ 0 := by
      simp only [hH]
      have : 0 ≤ C * (x - z1 + 3) * Real.exp (-(x / 2)) :=
        mul_nonneg (mul_nonneg hC0 (by linarith)) (Real.exp_pos _).le
      linarith
    have h2 : (w1 + tailP W x) * Real.exp (-H x) ≥ w1 + tailP W x := by
      have : 1 ≤ Real.exp (-H x) := Real.one_le_exp (by linarith)
      have := tailP_pos W x
      nlinarith
    linarith
  rcases le_or_gt z1 z with hz | hz
  · exact hbound z hz
  · exact ((tailP_strictMono W).monotone hz.le).trans (hbound z1 le_rfl)

/-- The tail constant A := sup p = lim_{z → ∞} p(z). -/
def tailA : ℝ := ⨆ z, tailP W z

lemma tailP_le_A (z : ℝ) : tailP W z ≤ tailA W := le_ciSup (tailP_bddAbove W) z

lemma tailA_pos : 0 < tailA W := (tailP_pos W 0).trans_le (tailP_le_A W 0)

lemma tailP_tendsto : Tendsto (tailP W) atTop (𝓝 (tailA W)) :=
  tendsto_atTop_ciSup (tailP_strictMono W).monotone (tailP_bddAbove W)

/-- **Two-sided tail bounds.**  For z ≥ 0:
k₋ (1 + z) e^{-z} ≤ Φ₂(z) ≤ k₊ (1 + z) e^{-z} with k₋ = min (1/2) p(0) > 0, k₊ = max (1/2) A. -/
theorem tail_bounds : ∃ km > 0, ∃ kp > 0, ∀ z ≥ (0 : ℝ),
    km * (1 + z) * Real.exp (-z) ≤ W.Phi2 z ∧ W.Phi2 z ≤ kp * (1 + z) * Real.exp (-z) := by
  refine ⟨min (1 / 2) (tailP W 0), lt_min (by norm_num) (tailP_pos W 0),
    max (1 / 2) (tailA W), lt_max_of_lt_left (by norm_num), fun z hz => ?_⟩
  have hb := tailW_sub_bounds W hz
  rw [tailW_zero, sub_zero] at hb
  have e : W.Phi2 z = tailW W z * Real.exp (-z) := by
    unfold tailW; rw [mul_comm (Real.exp z), mul_assoc, ← Real.exp_add]; simp
  have hlo : min (1 / 2) (tailP W 0) * (1 + z) ≤ tailW W z := by
    have h1 : min (1 / 2) (tailP W 0) ≤ 1 / 2 := min_le_left _ _
    have h2 : min (1 / 2) (tailP W 0) ≤ tailP W 0 := min_le_right _ _
    nlinarith
  have hhi : tailW W z ≤ max (1 / 2) (tailA W) * (1 + z) := by
    have h1 : 1 / 2 ≤ max (1 / 2) (tailA W) := le_max_left _ _
    have h2 : tailA W ≤ max (1 / 2) (tailA W) := le_max_right _ _
    have h3 := tailP_le_A W z
    nlinarith
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right hlo (Real.exp_pos _).le,
    mul_le_mul_of_nonneg_right hhi (Real.exp_pos _).le⟩

lemma tendsto_poly_exp_half (a b : ℝ) :
    Tendsto (fun z => (a * z + b) * Real.exp (-(z / 2))) atTop (𝓝 0) := by
  have h2 : Tendsto (fun z : ℝ => z / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h2
  have h0 := (Real.tendsto_exp_atBot).comp (tendsto_neg_atTop_atBot.comp h2)
  have := (h1.const_mul (2 * a)).add (h0.const_mul b)
  simp only [mul_zero, add_zero] at this
  refine this.congr fun z => ?_
  simp only [Function.comp, pow_one]
  ring

/-- **Tail asymptotics of Φ₂**: with A = `tailA W` > 0 there is B with
e^z Φ₂(z) - A z - B → 0 and e^z (Φ₂(z) + Φ₂'(z)) → A as z → +∞, i.e.
Φ₂(z) = (A z + B + o(1)) e^{-z}. -/
theorem tail_asymptotics : ∃ A > 0, ∃ B : ℝ,
    Tendsto (fun z => Real.exp z * W.Phi2 z - A * z - B) atTop (𝓝 0) ∧
    Tendsto (fun z => Real.exp z * (W.Phi2 z + W.Phi2' z)) atTop (𝓝 A) := by
  set A := tailA W with hA
  obtain ⟨z1, hz10, hdec⟩ := Phi2_decay W
  set C := Real.exp (z1 / 2) * W.Phi2 z1 with hC
  have hC0 : 0 ≤ C := (mul_pos (Real.exp_pos _) (Phi2_pos W z1)).le
  have hPhi : ∀ z ≥ z1, W.Phi2 z ≤ C * Real.exp (-(z / 2)) := by
    intro z hz
    have := hdec z hz
    have e : W.Phi2 z = Real.exp (z / 2) * W.Phi2 z * Real.exp (-(z / 2)) := by
      rw [mul_comm (Real.exp (z / 2)), mul_assoc, ← Real.exp_add]; simp
    rw [e]; exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  set K := C * max (1 / 2) A with hK
  have hK0 : 0 ≤ K := mul_nonneg hC0 (le_trans (by norm_num) (le_max_left _ _))
  -- p' ≤ K (z + 1) e^{-z/2} on [z1, ∞)
  have hp' : ∀ z ≥ z1, Real.exp z * W.Phi2 z ^ 2 ≤ K * (z - 0 + 1) * Real.exp (-(z / 2)) := by
    intro z hz
    have hz0 : 0 ≤ z := hz10.trans hz
    have e1 : Real.exp z * W.Phi2 z ^ 2 = W.Phi2 z * tailW W z := by unfold tailW; ring
    have hw := (tailW_sub_bounds W hz0).2
    rw [tailW_zero, sub_zero] at hw
    have hw' : tailW W z ≤ max (1 / 2) A * (z + 1) := by
      have := tailP_le_A W z
      have h1 : 1 / 2 ≤ max (1 / 2) A := le_max_left _ _
      have h2 : A ≤ max (1 / 2) A := le_max_right _ _
      nlinarith
    rw [e1]
    calc W.Phi2 z * tailW W z ≤ C * Real.exp (-(z / 2)) * (max (1 / 2) A * (z + 1)) :=
          mul_le_mul (hPhi z hz) hw' (tailW_pos W z).le (mul_nonneg hC0 (Real.exp_pos _).le)
      _ = K * (z - 0 + 1) * Real.exp (-(z / 2)) := by rw [hK]; ring
  -- k(z) = -2K(z+3) e^{-z/2};  p - k is antitone on [z1, ∞), with limit A
  set k : ℝ → ℝ := fun z => -2 * K * (z - 0 + 3) * Real.exp (-(z / 2)) with hk
  have hkd := hasDerivAt_expTail K 0
  have hanti : AntitoneOn (fun z => tailP W z - k z) (Ici z1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun x _ => ((hasDerivAt_tailP W x).sub (hkd x)).continuousAt.continuousWithinAt)
      (fun x _ => ((hasDerivAt_tailP W x).sub (hkd x)).hasDerivWithinAt) (fun x hx => ?_)
    rw [interior_Ici] at hx
    have := hp' x hx.le
    linarith
  have hk0 : Tendsto k atTop (𝓝 0) := by
    have := tendsto_poly_exp_half (-2 * K) (-2 * K * 3)
    refine this.congr fun z => ?_
    simp only [hk]; ring
  have hpk : Tendsto (fun z => tailP W z - k z) atTop (𝓝 A) := by
    simpa using (tailP_tendsto W).sub hk0
  have hgap : ∀ z ≥ z1, A - tailP W z ≤ 2 * K * (z - 0 + 3) * Real.exp (-(z / 2)) := by
    intro z hz
    have : A ≤ tailP W z - k z := by
      refine le_of_tendsto hpk ?_
      filter_upwards [eventually_ge_atTop z] with y hy
      exact hanti (Set.mem_Ici.2 hz) (Set.mem_Ici.2 (hz.trans hy)) hy
    simp only [hk] at this
    linarith
  -- v = w - A z is antitone; J(z) = 4K(z+5) e^{-z/2}, v - J monotone on [z1, ∞)
  set v : ℝ → ℝ := fun z => tailW W z - A * z with hv
  have hvd : ∀ x, HasDerivAt v (tailP W x - A * 1) x := fun x =>
    (hasDerivAt_tailW W x).sub ((hasDerivAt_id' x).const_mul A)
  have hvanti : Antitone v :=
    antitone_of_hasDerivAt_nonpos hvd fun x => by
      have := tailP_le_A W x; show tailP W x - A * 1 ≤ 0; rw [hA]; linarith
  set J : ℝ → ℝ := fun z => 4 * K * (z + 5) * Real.exp (-(z / 2)) with hJ
  have hJd : ∀ x, HasDerivAt J (-2 * K * (x + 3) * Real.exp (-(x / 2))) x := by
    intro x
    have h1 : HasDerivAt (fun z => Real.exp (-(z / 2))) (Real.exp (-(x / 2)) * -(1 / 2)) x :=
      ((hasDerivAt_id' x).div_const 2).neg.exp
    have h2 : HasDerivAt (fun z => 4 * K * (z + 5)) (4 * K * 1) x :=
      ((hasDerivAt_id' x).add_const 5).const_mul (4 * K)
    refine (h2.mul h1).congr_deriv ?_
    ring
  have hmono : MonotoneOn (fun z => v z - J z) (Ici z1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x _ => ((hvd x).sub (hJd x)).continuousAt.continuousWithinAt)
      (fun x _ => ((hvd x).sub (hJd x)).hasDerivWithinAt) (fun x hx => ?_)
    rw [interior_Ici] at hx
    have := hgap x hx.le
    simp only [sub_zero] at this
    linarith
  have hJ0 : Tendsto J atTop (𝓝 0) := by
    have := tendsto_poly_exp_half (4 * K) (4 * K * 5)
    refine this.congr fun z => ?_
    simp only [hJ]; ring
  -- G(y) = (v - J)(max y z1) is monotone and bounded above
  set G : ℝ → ℝ := fun y => v (max y z1) - J (max y z1) with hG
  have hGm : Monotone G := fun a b hab =>
    hmono (Set.mem_Ici.2 (le_max_right _ _)) (Set.mem_Ici.2 (le_max_right _ _))
      (max_le_max hab le_rfl)
  have hGb : BddAbove (Set.range G) := by
    refine ⟨v z1, ?_⟩
    rintro _ ⟨y, rfl⟩
    have h1 := hvanti (le_max_right y z1)
    have h2 : 0 ≤ J (max y z1) := by
      simp only [hJ]
      have : 0 ≤ max y z1 := hz10.trans (le_max_right _ _)
      exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (Real.exp_pos _).le
    simp only [hG]; linarith
  have hGt := tendsto_atTop_ciSup hGm hGb
  refine ⟨A, tailA_pos W, ⨆ y, G y, ?_, tailP_tendsto W⟩
  have hsum := hGt.add hJ0
  rw [add_zero] at hsum
  have : Tendsto (fun z => v z - ⨆ y, G y) atTop (𝓝 0) := by
    have h2 := hsum.sub_const (⨆ y, G y)
    rw [sub_self] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop z1] with z hz
    simp only [hG, max_eq_left hz]; ring
  refine this.congr fun z => ?_
  simp only [hv, tailW]

end GrowingHost.SatConv

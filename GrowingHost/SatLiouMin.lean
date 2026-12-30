/-
  GrowingHost/SatLiouMin.lean

  Liouville lemma, part A: comparison of entire Fisher–KPP solutions on moving strips
  {a ≤ z - 2s ≤ b} by a perturbed-minimum argument (no compactness, no strong maximum principle).

  * `strip_min`: if F ≥ 0 on the two lines z - 2s = a, b, F is bounded below on the strip, and
    F_s - F_zz ≥ c > 0 wherever F < 0 inside, then F ≥ 0 on the strip.  (Perturb F by
    ε (s - s₁)² around an almost-minimising point; the minimum on a compact parallelogram is
    interior, where F_s = -2ε(s - s₁) and F_zz ≥ 0.)
  * `strip_pos`: a solution of U_s = U_zz + U - U² with 0 ≤ U ≤ 1 and U ≥ b₀ on both lines is
    ≥ b₀ e^{a-b} on the strip (compare with b₀ e^{z-2s-b}).
  * `order_of_tail`: two such solutions U₁, U₂ with U₁ → 1 behind, tail domination
    θ U₂ ≤ U₁ far ahead for every θ < 1, and positivity on strips satisfy U₂ ≤ U₁
    (sliding in the multiplicative parameter λ: λ* = sup{λ ≤ 1 : λ U₂ ≤ U₁}; the difference
    U₁ - λ U₂ carries the positive source λ(1-λ)U₂²).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.MovingMP

open Real Set Filter Topology

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatLiou

/-- Classical entire solution data of U_s = U_zz + U - U² (explicit derivative fields). -/
structure KSol (U : ℝ → ℝ → ℝ) where
  Us : ℝ → ℝ → ℝ
  Uz : ℝ → ℝ → ℝ
  Uzz : ℝ → ℝ → ℝ
  cont : Continuous (fun p : ℝ × ℝ => U p.1 p.2)
  hs : ∀ s z, HasDerivAt (fun τ => U τ z) (Us s z) s
  hz : ∀ s z, HasDerivAt (fun x => U s x) (Uz s z) z
  hzz : ∀ s z, HasDerivAt (fun x => Uz s x) (Uzz s z) z
  pde : ∀ s z, Us s z = Uzz s z + U s z - U s z ^ 2

/-- **Perturbed-minimum principle on a moving strip.** -/
theorem strip_min {a b c : ℝ} (hc : 0 < c) {F Fs Fz Fzz : ℝ → ℝ → ℝ}
    (hcont : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hs : ∀ s z, HasDerivAt (fun τ => F τ z) (Fs s z) s)
    (hz : ∀ s z, HasDerivAt (fun x => F s x) (Fz s z) z)
    (hzz : ∀ s z, HasDerivAt (fun x => Fz s x) (Fzz s z) z)
    (hbdd : ∃ m, ∀ s z, a ≤ z - 2 * s → z - 2 * s ≤ b → m ≤ F s z)
    (hedge : ∀ s z, (z - 2 * s = a ∨ z - 2 * s = b) → 0 ≤ F s z)
    (hineq : ∀ s z, a < z - 2 * s → z - 2 * s < b → F s z < 0 → c ≤ Fs s z - Fzz s z) :
    ∀ s z, a ≤ z - 2 * s → z - 2 * s ≤ b → 0 ≤ F s z := by
  by_contra hcon
  push Not at hcon
  obtain ⟨s0, z0, ha0, hb0, hneg⟩ := hcon
  obtain ⟨mb, hmb⟩ := hbdd
  set Str : Set (ℝ × ℝ) := {p | a ≤ p.2 - 2 * p.1 ∧ p.2 - 2 * p.1 ≤ b} with hStr
  set Val : Set ℝ := (fun p : ℝ × ℝ => F p.1 p.2) '' Str with hVal
  have hVne : Val.Nonempty := ⟨_, ⟨(s0, z0), ⟨ha0, hb0⟩, rfl⟩⟩
  have hVbdd : BddBelow Val := ⟨mb, by rintro _ ⟨p, hp, rfl⟩; exact hmb _ _ hp.1 hp.2⟩
  set m := sInf Val with hm
  have hmle : ∀ p ∈ Str, m ≤ F p.1 p.2 := fun p hp => csInf_le hVbdd ⟨p, hp, rfl⟩
  have hmneg : m < 0 := lt_of_le_of_lt (hmle (s0, z0) ⟨ha0, hb0⟩) hneg
  set ε := c / 4 with hε
  have hε0 : 0 < ε := by positivity
  set δ := min ε (-m) / 2 with hδ
  have hδ0 : 0 < δ := by
    have : 0 < min ε (-m) := lt_min hε0 (by linarith)
    positivity
  have hδε : δ < ε := by
    have := min_le_left ε (-m); simp only [hδ]; linarith
  have hδm : m + δ < 0 := by
    have := min_le_right ε (-m); simp only [hδ]; linarith
  obtain ⟨_, ⟨p1, hp1, rfl⟩, hp1lt⟩ := exists_lt_of_csInf_lt hVne (show m < m + δ by linarith)
  set s1 := p1.1
  set P : Set (ℝ × ℝ) := {p | |p.1 - s1| ≤ 1 ∧ a ≤ p.2 - 2 * p.1 ∧ p.2 - 2 * p.1 ≤ b} with hP
  have hPc : IsCompact P := by
    have hcl : IsClosed P := by
      refine IsClosed.inter (isClosed_le (f := fun p : ℝ × ℝ => |p.1 - s1|) (by fun_prop)
        continuous_const) ?_
      exact (isClosed_le (g := fun p : ℝ × ℝ => p.2 - 2 * p.1) continuous_const
        (by fun_prop)).inter
        (isClosed_le (f := fun p : ℝ × ℝ => p.2 - 2 * p.1) (by fun_prop) continuous_const)
    refine Metric.isCompact_of_isClosed_isBounded hcl ?_
    refine (Metric.isBounded_Icc ((s1 - 1, a + 2 * s1 - 2)) ((s1 + 1, b + 2 * s1 + 2))).subset ?_
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hp
    rw [abs_le] at h1
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  set G : ℝ × ℝ → ℝ := fun p => F p.1 p.2 + ε * (p.1 - s1) ^ 2 with hG
  have hGc : Continuous G := hcont.add (by fun_prop)
  have hp1P : p1 ∈ P := ⟨by simp [s1], hp1.1, hp1.2⟩
  obtain ⟨q, hqP, hqmin⟩ := hPc.exists_isMinOn ⟨p1, hp1P⟩ hGc.continuousOn
  have hGq : G q < m + δ := by
    have := hqmin hp1P
    have e : G p1 = F p1.1 p1.2 := by simp [hG, s1]
    simp only [Set.mem_ofPred_eq] at this; rw [e] at this
    exact lt_of_le_of_lt this hp1lt
  obtain ⟨hq1, hq2, hq3⟩ := hqP
  have hFq : m ≤ F q.1 q.2 := hmle q ⟨hq2, hq3⟩
  have hsq : 0 ≤ ε * (q.1 - s1) ^ 2 := by positivity
  -- q is interior
  have hqs : |q.1 - s1| < 1 := by
    by_contra h
    push Not at h
    have h1 : 1 ≤ (q.1 - s1) ^ 2 := by
      have := mul_le_mul h h zero_le_one (abs_nonneg _)
      rwa [one_mul, ← sq, sq_abs] at this
    have : ε ≤ ε * (q.1 - s1) ^ 2 := by nlinarith
    simp only [hG] at hGq
    linarith
  have hGge : F q.1 q.2 ≤ G q := by simp only [hG]; linarith
  have hqa : a < q.2 - 2 * q.1 := by
    rcases lt_or_eq_of_le hq2 with h | h
    · exact h
    · have := hedge q.1 q.2 (Or.inl h.symm); linarith
  have hqb : q.2 - 2 * q.1 < b := by
    rcases lt_or_eq_of_le hq3 with h | h
    · exact h
    · have := hedge q.1 q.2 (Or.inr h); linarith
  have hFneg : F q.1 q.2 < 0 := by linarith
  have hkey := hineq q.1 q.2 hqa hqb hFneg
  -- first-order condition in s
  have hlocs : IsLocalMin (fun τ => F τ q.2 + ε * (τ - s1) ^ 2) q.1 := by
    have hc1 : ContinuousAt (fun τ : ℝ => |τ - s1|) q.1 := by fun_prop
    have hc2 : ContinuousAt (fun τ : ℝ => q.2 - 2 * τ) q.1 := by fun_prop
    filter_upwards [hc1.eventually (gt_mem_nhds hqs), hc2.eventually (lt_mem_nhds hqa),
      hc2.eventually (gt_mem_nhds hqb)] with τ h1 h2 h3
    exact hqmin (show (τ, q.2) ∈ P from ⟨h1.le, h2.le, h3.le⟩)
  have hdS : HasDerivAt (fun τ => F τ q.2 + ε * (τ - s1) ^ 2)
      (Fs q.1 q.2 + ε * (2 * (q.1 - s1))) q.1 := by
    have h1 : HasDerivAt (fun τ : ℝ => (τ - s1) ^ 2) (2 * (q.1 - s1)) q.1 := by
      have h := ((hasDerivAt_id' q.1).sub_const s1).mul ((hasDerivAt_id' q.1).sub_const s1)
      have e : (fun τ : ℝ => (τ - s1) ^ 2) = fun τ => (τ - s1) * (τ - s1) := by
        funext τ; ring
      rw [e]; exact h.congr_deriv (by ring)
    exact (hs q.1 q.2).add (h1.const_mul ε)
  have hfo := hlocs.hasDerivAt_eq_zero hdS
  -- second-order condition in z
  have hlocz : IsLocalMax (fun x => -F q.1 x) q.2 := by
    have hc2 : ContinuousAt (fun x : ℝ => x - 2 * q.1) q.2 := by fun_prop
    filter_upwards [hc2.eventually (lt_mem_nhds hqa), hc2.eventually (gt_mem_nhds hqb)]
      with x h2 h3
    have := hqmin (show (q.1, x) ∈ P from ⟨hq1, h2.le, h3.le⟩)
    simp only [Set.mem_ofPred_eq, hG] at this
    linarith
  have hso := GrowingHost.MovingMP.second_deriv_nonpos_of_localMax (f' := fun x => -Fz q.1 x)
    hlocz (Eventually.of_forall fun x => (hz q.1 x).neg) (hzz q.1 q.2).neg
  have habs : -(q.1 - s1) ≤ 1 := by have := (abs_lt.1 hqs).1; linarith
  nlinarith

/-- **Positivity on strips.** -/
theorem strip_pos {U : ℝ → ℝ → ℝ} (S : KSol U) (h01 : ∀ s z, 0 ≤ U s z ∧ U s z ≤ 1)
    {a b b0 : ℝ} (hab : a ≤ b) (hb0 : 0 < b0)
    (ha : ∀ s, b0 ≤ U s (2 * s + a)) (hb : ∀ s, b0 ≤ U s (2 * s + b)) :
    ∀ s z, a ≤ z - 2 * s → z - 2 * s ≤ b → b0 * Real.exp (a - b) ≤ U s z := by
  set E : ℝ → ℝ → ℝ := fun s z => Real.exp (z - 2 * s - b) with hE
  have hmain := strip_min (a := a) (b := b) (c := 3 * b0 * Real.exp (a - b)) (by positivity)
    (F := fun s z => U s z - b0 * E s z)
    (Fs := fun s z => S.Us s z + 2 * b0 * E s z)
    (Fz := fun s z => S.Uz s z - b0 * E s z)
    (Fzz := fun s z => S.Uzz s z - b0 * E s z) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s z h1 h2
    have := hmain s z h1 h2
    have hle : Real.exp (a - b) ≤ E s z := Real.exp_le_exp.2 (by linarith)
    nlinarith
  · simp only [hE]; exact S.cont.sub (continuous_const.mul (by fun_prop))
  · intro s z
    have h : HasDerivAt (fun τ => Real.exp (z - 2 * τ - b)) (Real.exp (z - 2 * s - b) * (-(2 * 1)))
        s := ((((hasDerivAt_id s).const_mul 2).const_sub z).sub_const b).exp
    refine (S.hs s z).sub (h.const_mul b0) |>.congr_deriv ?_
    simp only [hE]; ring
  · intro s z
    have h : HasDerivAt (fun x => Real.exp (x - 2 * s - b)) (Real.exp (z - 2 * s - b) * 1) z :=
      (((hasDerivAt_id z).sub_const _).sub_const b).exp
    refine (S.hz s z).sub (h.const_mul b0) |>.congr_deriv ?_
    simp only [hE]; ring
  · intro s z
    have h : HasDerivAt (fun x => Real.exp (x - 2 * s - b)) (Real.exp (z - 2 * s - b) * 1) z :=
      (((hasDerivAt_id z).sub_const _).sub_const b).exp
    refine (S.hzz s z).sub (h.const_mul b0) |>.congr_deriv ?_
    simp only [hE]; ring
  · refine ⟨-b0, fun s z h1 h2 => ?_⟩
    have : E s z ≤ 1 := by
      simp only [hE]; rw [Real.exp_le_one_iff]; linarith
    have := (h01 s z).1
    nlinarith
  · intro s z h
    rcases h with h | h
    · have e : z = 2 * s + a := by linarith
      have hle : E s z ≤ 1 := by
        simp only [hE]; rw [Real.exp_le_one_iff]; linarith
      rw [e] at hle ⊢; have := ha s; nlinarith
    · have e : z = 2 * s + b := by linarith
      have hE1 : E s z = 1 := by simp only [hE]; rw [e]; simp
      rw [hE1, e]; have := hb s; linarith
  · intro s z h1 h2 _
    have hle : Real.exp (a - b) ≤ E s z := Real.exp_le_exp.2 (by linarith)
    have hp := S.pde s z
    have h0 := h01 s z
    nlinarith

/-- **Order from tail domination** (multiplicative sliding). -/
theorem order_of_tail {U1 U2 : ℝ → ℝ → ℝ} (S1 : KSol U1) (S2 : KSol U2)
    (h1 : ∀ s z, 0 ≤ U1 s z ∧ U1 s z ≤ 1) (h2 : ∀ s z, 0 ≤ U2 s z ∧ U2 s z ≤ 1)
    (hbeh : ∀ ε > 0, ∃ K, ∀ s z, z - 2 * s ≤ -K → 1 - ε ≤ U1 s z)
    (hdom : ∀ θ < 1, ∃ Y, ∀ s z, Y ≤ z - 2 * s → θ * U2 s z ≤ U1 s z)
    (hpos1 : ∀ a b : ℝ, ∃ δ > 0, ∀ s z, a ≤ z - 2 * s → z - 2 * s ≤ b → δ ≤ U1 s z)
    (hpos2 : ∀ a b : ℝ, ∃ δ > 0, ∀ s z, a ≤ z - 2 * s → z - 2 * s ≤ b → δ ≤ U2 s z) :
    ∀ s z, U2 s z ≤ U1 s z := by
  set Λ : Set ℝ := {l | 0 ≤ l ∧ l ≤ 1 ∧ ∀ s z, l * U2 s z ≤ U1 s z} with hΛ
  have hΛne : Λ.Nonempty := ⟨0, le_rfl, zero_le_one, fun s z => by simp [(h1 s z).1]⟩
  have hΛbdd : BddAbove Λ := ⟨1, fun l hl => hl.2.1⟩
  set ls := sSup Λ with hls
  have hls1 : ls ≤ 1 := csSup_le hΛne fun l hl => hl.2.1
  have hlsU : ∀ s z, ls * U2 s z ≤ U1 s z := by
    intro s z
    by_contra h
    push Not at h
    have hU2 : 0 < U2 s z := by
      rcases lt_or_eq_of_le (h2 s z).1 with h' | h'
      · exact h'
      · rw [← h'] at h; simp at h; linarith [(h1 s z).1]
    have : U1 s z / U2 s z < ls := by rwa [div_lt_iff₀ hU2]
    obtain ⟨l, hl, hlt⟩ := exists_lt_of_lt_csSup hΛne this
    have := hl.2.2 s z
    rw [div_lt_iff₀ hU2] at hlt
    linarith
  -- ls > 0
  have hls0 : 0 < ls := by
    obtain ⟨K1, hK1⟩ := hbeh (1 / 2) (by norm_num)
    obtain ⟨Y1, hY1⟩ := hdom (1 / 2) (by norm_num)
    obtain ⟨δ1, hδ1, hδ1U⟩ := hpos1 (-K1) (max Y1 (-K1))
    set l0 := min (1 / 2) δ1
    have hl0 : 0 < l0 := lt_min (by norm_num) hδ1
    have hmem : l0 ∈ Λ := by
      refine ⟨hl0.le, (min_le_left _ _).trans (by norm_num), fun s z => ?_⟩
      have hU2 := h2 s z
      by_cases hA : z - 2 * s ≤ -K1
      · have := hK1 s z hA
        nlinarith [min_le_left (1 / 2 : ℝ) δ1]
      by_cases hB : Y1 ≤ z - 2 * s
      · have := hY1 s z hB
        nlinarith [min_le_left (1 / 2 : ℝ) δ1]
      push Not at hA hB
      have := hδ1U s z hA.le (hB.le.trans (le_max_left _ _))
      nlinarith [min_le_right (1 / 2 : ℝ) δ1]
    exact lt_of_lt_of_le hl0 (le_csSup hΛbdd hmem)
  intro s z
  by_cases hl1 : 1 ≤ ls
  · have := hlsU s z
    have := (h2 s z).1
    nlinarith
  push Not at hl1
  exfalso
  set ε0 := (1 - ls) / 4 with hε0
  have hε0p : 0 < ε0 := by simp only [hε0]; linarith
  obtain ⟨K, hK⟩ := hbeh ε0 hε0p
  obtain ⟨Y, hY⟩ := hdom ((1 + ls) / 2) (by linarith)
  set a := -K
  set b := max Y (-K)
  obtain ⟨δ2, hδ2, hδ2U⟩ := hpos2 a b
  set q := ls * (1 - ls) * δ2 ^ 2 with hq
  have hq0 : 0 < q := by
    have : 0 < 1 - ls := by linarith
    positivity
  set θ0 := min (min ε0 ((1 - ls) * δ2 / 4)) (q / 2) with hθ0
  have hθ0p : 0 < θ0 := lt_min (lt_min hε0p (by nlinarith)) (by linarith)
  have hθa : θ0 ≤ ε0 := (min_le_left _ _).trans (min_le_left _ _)
  have hθb : θ0 ≤ (1 - ls) * δ2 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hθq : θ0 ≤ q / 2 := min_le_right _ _
  have hmain := strip_min (a := a) (b := b) (c := q / 2) (by linarith)
    (F := fun s z => U1 s z - ls * U2 s z - θ0)
    (Fs := fun s z => S1.Us s z - ls * S2.Us s z)
    (Fz := fun s z => S1.Uz s z - ls * S2.Uz s z)
    (Fzz := fun s z => S1.Uzz s z - ls * S2.Uzz s z)
    ((S1.cont.sub (continuous_const.mul S2.cont)).sub continuous_const)
    (fun s z => ((S1.hs s z).sub ((S2.hs s z).const_mul ls)).sub_const θ0)
    (fun s z => ((S1.hz s z).sub ((S2.hz s z).const_mul ls)).sub_const θ0)
    (fun s z => (S1.hzz s z).sub ((S2.hzz s z).const_mul ls))
    ⟨-ls - θ0, fun s z _ _ => by
      have := (h1 s z).1; have := (h2 s z).2; nlinarith⟩ ?_ ?_
  rotate_left
  · intro s z h
    rcases h with h | h
    · have := hK s z (by simp only [a] at h; linarith)
      have := (h2 s z).2
      nlinarith
    · have hYz : Y ≤ z - 2 * s := by rw [h]; exact le_max_left _ _
      have := hY s z hYz
      have := hδ2U s z (by rw [h]; simp only [a, b]; exact le_max_right _ _) (by rw [h])
      nlinarith
  · intro s z ha hb hF
    have hp1 := S1.pde s z
    have hp2 := S2.pde s z
    have hE := hlsU s z
    have hU1 := h1 s z
    have hU2 := h2 s z
    have hd := hδ2U s z ha.le hb.le
    have hsrc : q ≤ ls * (1 - ls) * U2 s z ^ 2 := by
      have : δ2 ^ 2 ≤ U2 s z ^ 2 := pow_le_pow_left₀ hδ2.le hd 2
      have : 0 ≤ ls * (1 - ls) := mul_nonneg hls0.le (by linarith)
      simp only [hq]; nlinarith
    have hid : S1.Us s z - ls * S2.Us s z - (S1.Uzz s z - ls * S2.Uzz s z) =
        (U1 s z - ls * U2 s z) * (1 - U1 s z - ls * U2 s z) + ls * (1 - ls) * U2 s z ^ 2 := by
      rw [hp1, hp2]; ring
    rw [hid]
    have hE0 : 0 ≤ U1 s z - ls * U2 s z := by linarith
    have hEs : U1 s z - ls * U2 s z < θ0 := by linarith
    have hfac : -1 ≤ 1 - U1 s z - ls * U2 s z := by nlinarith
    nlinarith
  -- improve ls
  set η := min θ0 ((1 - ls) / 2) with hη
  have hη0 : 0 < η := lt_min hθ0p (by linarith)
  have hmem : ls + η ∈ Λ := by
    refine ⟨by linarith, by linarith [min_le_right θ0 ((1 - ls) / 2)], fun s z => ?_⟩
    have hU2 := h2 s z
    have hU1 := h1 s z
    by_cases hA : z - 2 * s ≤ a
    · have := hK s z (by simp only [a] at hA; linarith)
      nlinarith [min_le_left θ0 ((1 - ls) / 2)]
    by_cases hB : b ≤ z - 2 * s
    · have := hY s z ((le_max_left Y (-K)).trans hB)
      nlinarith [min_le_right θ0 ((1 - ls) / 2)]
    push Not at hA hB
    have := hmain s z hA.le hB.le
    nlinarith [min_le_left θ0 ((1 - ls) / 2)]
  have := le_csSup hΛbdd hmem
  linarith

end GrowingHost.SatLiou

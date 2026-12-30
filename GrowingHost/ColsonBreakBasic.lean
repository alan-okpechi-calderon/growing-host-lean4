/-
  GrowingHost/ColsonBreakBasic.lean

  Elementary facts for the Colson Case M1 log-energy breakthrough (rev4 Theorem (colson-break)):
  * `M_le_mb`: 0 ≤ M̂₀ ≤ m̄ and ∂_t M̂ = -κ M̂ N̂ ≤ 0 give M̂ ≤ m̄ for all t ≥ 0;
  * `gamma_bdd`: γ is bounded on compact time intervals;
  * `seed`: a positive lower bound for N̂(·, t₀) on an interval [y_a - ℓ, y_a + ℓ] ⊂ (0, ∞) at some
    t₀ > 0, obtained from the L¹_loc initial trace and continuity (no quantitative heat-kernel
    information is used).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.Spreading
import GrowingHost.MovingMP

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.ColsonBreak

variable {L : GrowthLaw} {d : ℕ} {κ : ℝ}

/-- M̂ is non-increasing in time, hence bounded by its initial bound. -/
lemma M_le_mb (sol : ColsonSol L d κ .M1) (hκ : 0 ≤ κ) {mb : ℝ}
    (hM0 : ∀ y ≥ 0, sol.MHat y 0 ≤ mb) : ∀ y ≥ 0, ∀ t ≥ 0, sol.MHat y t ≤ mb := by
  intro y hy t ht
  have hc : ContinuousOn (fun τ => sol.MHat y τ) (Ici 0) := by
    intro τ hτ
    rcases (Set.mem_Ici.mp hτ).eq_or_lt with h0 | hpos
    · subst h0
      exact continuousWithinAt_Ioi_iff_Ici.mp (sol.M_trace y hy)
    · exact (sol.hasDeriv_Mt y hy τ hpos).continuousAt.continuousWithinAt
  have hanti : AntitoneOn (fun τ => sol.MHat y τ) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hc
    · intro τ hτ
      rw [interior_Ici] at hτ
      exact (sol.hasDeriv_Mt y hy τ hτ).differentiableAt.differentiableWithinAt
    · intro τ hτ
      rw [interior_Ici] at hτ
      rw [(sol.hasDeriv_Mt y hy τ hτ).deriv]
      have hode : sol.MHat_t y τ = -κ * sol.MHat y τ * sol.NHat y τ := sol.matrix_ode y hy τ hτ
      rw [hode]
      have h1 := sol.M_nonneg y hy τ hτ.le
      have h2 := sol.N_nonneg y hy τ hτ.le
      have : 0 ≤ κ * sol.MHat y τ * sol.NHat y τ := by positivity
      linarith
  exact (hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht).trans (hM0 y hy)

/-- γ is bounded on [0, T]. -/
lemma gamma_bdd (L : GrowthLaw) (T : ℝ) : ∃ Γ ≥ 0, ∀ t ∈ Icc 0 T, L.gamma t ≤ Γ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    ((BernoulliComp.gamma_contOn L).mono Icc_subset_Ici_self)
  refine ⟨max C 0, le_max_right _ _, fun t ht => ?_⟩
  have := hC t ht
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans (this.trans (le_max_left _ _))

/-- **Seed positivity.**  At some t₀ > 0, N̂(·, t₀) ≥ η₁ > 0 on an interval [y_a - ℓ, y_a + ℓ] with
0 < ℓ ≤ y_a / 2. -/
lemma seed (sol : ColsonSol L d κ .M1) (init : CompactInitData (fun y => sol.NHat y 0)) :
    ∃ t0 > 0, ∃ ya > 0, ∃ l > 0, ∃ η1 > 0, l ≤ ya / 2 ∧
      ∀ y ∈ Icc (ya - l) (ya + l), η1 ≤ sol.NHat y t0 := by
  set ys := init.yStar
  have hys : 0 < ys := init.hyStar
  obtain ⟨hint0, htr⟩ := sol.N_trace ys hys
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), ∫ y in Icc (0:ℝ) ys, |sol.NHat y t - sol.NHat y 0| <
      init.η0 * ys := htr.eventually (gt_mem_nhds (mul_pos init.hη0 hys))
  obtain ⟨t0, ht0, ht0pos⟩ := (hev.and self_mem_nhdsWithin).exists
  have ht0pos : (0:ℝ) < t0 := ht0pos
  -- some point of [0, ys] where N(·, t0) > 0
  have hex : ∃ y' ∈ Icc (0:ℝ) ys, 0 < sol.NHat y' t0 := by
    by_contra hcon
    push Not at hcon
    have hcontN : ContinuousOn (fun y => sol.NHat y t0) (Icc 0 ys) :=
      (MaxPrinciple.slice sol.N_cont ht0pos).mono Icc_subset_Ici_self
    have hiN : IntegrableOn (fun y => sol.NHat y t0) (Icc 0 ys) :=
      hcontN.integrableOn_compact isCompact_Icc
    have hiabs : IntegrableOn (fun y => |sol.NHat y t0 - sol.NHat y 0|) (Icc 0 ys) :=
      (hiN.sub hint0).abs
    have hge : ∫ y in Icc (0:ℝ) ys, init.η0 ≤
        ∫ y in Icc (0:ℝ) ys, |sol.NHat y t0 - sol.NHat y 0| := by
      refine setIntegral_mono_on (continuousOn_const.integrableOn_compact isCompact_Icc) hiabs
        measurableSet_Icc (fun y hy => ?_)
      have h1 := hcon y hy
      have h2 := sol.N_nonneg y hy.1 t0 ht0pos.le
      have h3 := init.lower y hy.1 hy.2
      have h4 : sol.NHat y t0 = 0 := le_antisymm h1 h2
      rw [h4, zero_sub, abs_neg]
      exact h3.trans (le_abs_self _)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hys.le, sub_zero] at hge
    linarith [mul_comm init.η0 ys]
  obtain ⟨y', hy', hpos⟩ := hex
  have hcw := MaxPrinciple.slice sol.N_cont ht0pos y' hy'.1
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcw (sol.NHat y' t0 / 2)
    (by linarith)
  set ya := y' + δ / 2
  have hya : 0 < ya := by simp only [ya]; linarith [hy'.1]
  set l := min (δ / 4) (ya / 2)
  have hl : 0 < l := lt_min (by linarith) (by linarith)
  refine ⟨t0, ht0pos, ya, hya, l, hl, sol.NHat y' t0 / 2, by linarith, min_le_right _ _, ?_⟩
  intro y hy
  have hl1 : l ≤ δ / 4 := min_le_left _ _
  have hl2 : l ≤ ya / 2 := min_le_right _ _
  have hy0 : y ∈ Ici (0:ℝ) := by
    show 0 ≤ y
    linarith [hy.1]
  have hyad : ya = y' + δ / 2 := rfl
  have hd : dist y y' < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  have h := hball hy0 hd
  rw [Real.dist_eq, abs_lt] at h
  linarith [h.1]

end GrowingHost.ColsonBreak

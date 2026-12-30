/-
  GrowingHost/SatLiouRep.lean

  Liouville lemma, part B4: the representation inequality
    |ω(s,y) - ∫₀^∞ K(T,y,x) ω(s-T,x) dx| ≤ 3π C √y      (y > 0, T > 0)
  (Green's identity on [0,R], R → ∞, then δ → 0 with the approximate identity).

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatLiouGreen
import GrowingHost.SatLiouApprox

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatLiou

namespace GreenData

/-- The kernel integral I(τ) = ∫₀^∞ K(s-τ,y,x) ω(τ,x) dx. -/
def Ifull {ω : ℝ → ℝ → ℝ} (s y τ : ℝ) : ℝ := ∫ x in Ioi 0, K (s - τ) y x * ω τ x

variable {ω : ℝ → ℝ → ℝ} (D : GreenData ω)
include D

lemma contOn_slice (τ : ℝ) : ContinuousOn (fun x => ω τ x) (Ici 0) :=
  (D.cont.comp (f := fun x : ℝ => (τ, x)) (by fun_prop)).continuousOn

lemma integrableOn_Kω {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) (τ : ℝ) :
    IntegrableOn (fun x => K t y x * ω τ x) (Ioi 0) :=
  integrableOn_K_mul ht hy (D.contOn_slice τ) (D.grow τ)

lemma IR_tendsto {s y τ : ℝ} (hy : 0 ≤ y) (hτ : τ < s) :
    Tendsto (fun R => IR (ω := ω) s y R τ) atTop (𝓝 (Ifull (ω := ω) s y τ)) :=
  intervalIntegral_tendsto_integral_Ioi 0 (D.integrableOn_Kω (sub_pos.2 hτ) hy τ) tendsto_id

lemma Ifull_diff_le {s y δ T : ℝ} (hy : 0 < y) (hδ : 0 < δ) (hδT : δ ≤ T) :
    |Ifull (ω := ω) s y (s - δ) - Ifull (ω := ω) s y (s - T)| ≤ 3 * π * D.C * Real.sqrt y := by
  have hT : 0 < T := lt_of_lt_of_le hδ hδT
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  set ε' := ε / (2 * T) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨R0, hR0⟩ := D.bd_small (s := s) hy hδ hδT ε' hε'0
  have hlim := ((D.IR_tendsto (s := s) hy.le (show s - δ < s by linarith)).sub
    (D.IR_tendsto (s := s) hy.le (show s - T < s by linarith))).abs
  have hev : ∀ᶠ R in atTop, |IR (ω := ω) s y R (s - δ) - IR (ω := ω) s y R (s - T)| ≤
      3 * π * D.C * Real.sqrt y + ε' * T := by
    filter_upwards [eventually_ge_atTop (max R0 1)] with R hR
    exact D.IR_diff_le hy (lt_of_lt_of_le one_pos ((le_max_right _ _).trans hR)) hδ hδT
      hε'0.le (hR0 R ((le_max_left _ _).trans hR))
  have := le_of_tendsto hlim hev
  have e : ε' * T = ε / 2 := by simp only [hε']; field_simp
  rw [e] at this
  linarith

/-- **Representation inequality.** -/
theorem rep {s y T : ℝ} (hy : 0 < y) (hT : 0 < T) :
    |ω s y - ∫ x in Ioi 0, K T y x * ω (s - T) x| ≤ 3 * π * D.C * Real.sqrt y := by
  have happ := approx_identity D.cont D.grow (s := s) hy
  have hI : Tendsto (fun δ => Ifull (ω := ω) s y (s - δ)) (𝓝[>] 0) (𝓝 (ω s y)) := by
    refine happ.congr fun δ => ?_
    simp only [Ifull, sub_sub_cancel]
  have hlim := (hI.sub (tendsto_const_nhds (x := Ifull (ω := ω) s y (s - T)))).abs
  have hev : ∀ᶠ δ in 𝓝[>] (0:ℝ), |Ifull (ω := ω) s y (s - δ) - Ifull (ω := ω) s y (s - T)| ≤
      3 * π * D.C * Real.sqrt y := by
    filter_upwards [Ioo_mem_nhdsGT hT] with δ hδ
    exact D.Ifull_diff_le hy hδ.1 hδ.2.le
  have := le_of_tendsto hlim hev
  simpa [Ifull, sub_sub_cancel] using this

end GreenData

end GrowingHost.SatLiou

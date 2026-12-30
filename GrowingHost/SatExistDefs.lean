/-
  GrowingHost/SatExistDefs.lean

  Definitions for the construction of the static radial Fisher–KPP solution (piece M1 of
  `hstat`): the reaction g(u) = 2u - u² of the weighted mild formulation
      U(t) = e^{-t} P_t U₀ + ∫₀ᵗ e^{-(t-s)} P_{t-s} g(U(s)) ds,
  (which is the Duhamel form of U_t = ΔU - U + g(U) = ΔU + U - U²), the mild-solution
  structure, and the regular-solution structure produced by the regularity theory.

  Zero `sorry`, zero `axiom`.
-/
import GrowingHost.SatExistKernel

open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace

noncomputable section
set_option linter.unusedSectionVars false

namespace GrowingHost.SatExist

variable {d : ℕ}

/-- Reaction of the weighted formulation: g(u) = 2u - u² (so that -u + g(u) = u - u²). -/
def gR (u : ℝ) : ℝ := 2 * u - u ^ 2

/-- The weighted Duhamel map. -/
def Phi (U0 : Sp d → ℝ) (U : Sp d → ℝ → ℝ) (x : Sp d) (t : ℝ) : ℝ :=
  Real.exp (-t) * KI (phi d) U0 x (Real.sqrt t) +
    ∫ s in (0:ℝ)..t, Real.exp (-(t - s)) * KI (phi d) (fun y => gR (U y s)) x (Real.sqrt (t - s))

/-- A bounded continuous radial mild solution with values in [0, 1]. -/
structure MildSol (d : ℕ) (U0 : Sp d → ℝ) where
  U : Sp d → ℝ → ℝ
  cont : ContinuousOn (fun p : Sp d × ℝ => U p.1 p.2) (univ ×ˢ Ici 0)
  nonneg : ∀ x, ∀ t ≥ 0, 0 ≤ U x t
  le_one : ∀ x, ∀ t ≥ 0, U x t ≤ 1
  mild : ∀ x, ∀ t ≥ 0, U x t = Phi U0 U x t
  radial : ∀ (Q : Sp d ≃ₗᵢ[ℝ] Sp d) (x : Sp d), ∀ t ≥ 0, U (Q x) t = U x t

/-- A mild solution with the classical regularity: first and second derivatives along every
direction v, jointly continuous for t > 0, and the PDE U_t = Σᵢ ∂ᵢᵢU + U - U² for t > 0. -/
structure RegSol (d : ℕ) (U0 : Sp d → ℝ) extends MildSol d U0 where
  V : Sp d → Sp d → ℝ → ℝ
  H : Sp d → Sp d → ℝ → ℝ
  hasDeriv_V : ∀ (v x : Sp d), ∀ t > 0, HasDerivAt (fun η : ℝ => U (x + η • v) t) (V v x t) 0
  hasDeriv_H : ∀ (v x : Sp d), ∀ t > 0, HasDerivAt (fun η : ℝ => V v (x + η • v) t) (H v x t) 0
  cont_V : ∀ v : Sp d, ContinuousOn (fun p : Sp d × ℝ => V v p.1 p.2) (univ ×ˢ Ioi 0)
  cont_H : ∀ v : Sp d, ContinuousOn (fun p : Sp d × ℝ => H v p.1 p.2) (univ ×ˢ Ioi 0)
  hasDeriv_t : ∀ (x : Sp d), ∀ t > 0,
    HasDerivAt (fun τ => U x τ) (∑ i : Fin d, H (ev i) x t + U x t - U x t ^ 2) t

end GrowingHost.SatExist

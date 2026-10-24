import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Connected.Clopen
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.LevelInvariance

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Topology

namespace DifferentialGeometry.Topology.Ehresmann

theorem face_invariant_on_Icc_of_neighborhood_derivatives
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : ℝ → F) (R : ℝ → ℝ) (hH : Continuous H) (hR : Continuous R)
    (a : F) (c : ℝ) {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (htrace : ∀ t ∈ Icc (0 : ℝ) 1, H t = a → R t ≤ c → t ∈ U)
    (hboundary : ∀ t ∈ Icc (0 : ℝ) 1, H t = a → R t = c → t ∈ V)
    (hDH : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ U → HasFDerivAt H (0 : ℝ →L[ℝ] F) t)
    (hDR : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ V → HasDerivAt R 0 t)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (H s = a ∧ R s ≤ c → ∀ t ∈ Icc (0 : ℝ) 1, H t = a ∧ R t ≤ c) ∧
    (H s = a ∧ R s = c → ∀ t ∈ Icc (0 : ℝ) 1, H t = a ∧ R t = c) :=
  DifferentialGeometry.Analysis.sublevel_level_invariant_on_Icc_of_neighborhood_derivatives
    H R hH hR a c hU hV htrace hboundary hDH hDR hs

end DifferentialGeometry.Topology.Ehresmann

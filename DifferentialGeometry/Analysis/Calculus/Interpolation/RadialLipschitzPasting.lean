module

public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.Lipschitz
public import DifferentialGeometry.Analysis.Calculus.Interpolation.LevelLipschitzPasting

@[expose] public section

noncomputable section

open Set Metric
open scoped Convex NNReal ENNReal

namespace DifferentialGeometry.Analysis

variable {V Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoEMetricSpace Q]

theorem exists_sphere_point_on_segment {x y : V} {r : ℝ}
    (hx : ‖x‖ ≤ r) (hy : r ≤ ‖y‖) :
    ∃ z ∈ segment ℝ x y, ‖z‖ = r := by
  let f : ℝ → ℝ := fun t => ‖AffineMap.lineMap x y t‖
  have hf : Continuous f := AffineMap.lineMap_continuous.norm
  have hr : r ∈ Icc (f 0) (f 1) := by simpa [f] using And.intro hx hy
  obtain ⟨t, ht, htr⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hf.continuousOn hr
  exact ⟨AffineMap.lineMap x y t, lineMap_mem_segment ℝ x y ht, htr⟩

theorem edist_add_edist_of_mem_segment {x y z : V} (h : z ∈ segment ℝ x y) :
    edist x z + edist z y = edist x y := by
  rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add (dist_nonneg) (dist_nonneg),
    dist_add_dist_of_mem_segment h]

theorem lipschitzOnWith_of_radial_pieces {f : V → Q} {S : Set V} {r : ℝ} {K : ℝ≥0}
    (hS : Convex ℝ S)
    (hin : LipschitzOnWith K f (S ∩ {z | ‖z‖ ≤ r}))
    (hout : LipschitzOnWith K f (S ∩ {z | r ≤ ‖z‖})) : LipschitzOnWith K f S := by
  classical
  have h := lipschitzOnWith_piecewise_of_eqOn_levelSet
    (f := f) (g := f) (S := S) (a := fun z : V => ‖z‖) (r := r) (K := K) (L := K)
    hS continuous_norm hin hout (fun _ _ => rfl)
  have hfun : (({z : V | ‖z‖ ≤ r}).piecewise f f) = f := by
    funext z
    by_cases hz : ‖z‖ ≤ r <;> simp [hz]
  simpa [hfun, max_self] using h

end DifferentialGeometry.Analysis

module

public import DifferentialGeometry.Geometry.Metric.Distance.Boundary
public import DifferentialGeometry.Geometry.Metric.Distance.SublevelMinimizer
import all DifferentialGeometry.Geometry.Metric.Distance.SublevelMinimizer

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Set Filter Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [RegularSpace M]

open DifferentialGeometry.Geometry (exists_closest_level_in_complete_extension nearest_level_edist_le)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_first_level_closedBall_or_largeBall
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (hf : Continuous f)
    (hK : IsCompact {y : M | f y ≤ 1}) (x : M) {A r : ℝ}
    (hA : 0 < A) (hr : 0 < r) (hx : f x < 1)
    (hnear : ∀ y ∈ riemannianClosedBallOf g x r, f y ≤ 1 / 4) :
    (∀ y ∈ riemannianBallOf g x ((A + 1) * r), f y ≤ 1) ∨
      ∃ (D : ℝ) (w : M), r ≤ D ∧ D < (A + 1) * r ∧
        riemannianEDistOf g x w = ENNReal.ofReal D ∧ f w = 1 ∧
        ∀ y ∈ riemannianClosedBallOf g x D, f y ≤ 1 := by
  classical
  by_cases hlarge : ∀ y ∈ riemannianBallOf g x ((A + 1) * r), f y ≤ 1
  · exact Or.inl hlarge
  push Not at hlarge
  obtain ⟨z, hz, hfz⟩ := hlarge
  have hR : 0 < (A + 1) * r := by positivity
  have hfinite : riemannianEDistOf g x z ≠ ⊤ := ne_top_of_lt hz
  obtain ⟨g', U, w, _hcomplete, _hU, hKU, heq, _hmono, hw, hfw, hdist, hnearz,
    hnearest⟩ := exists_closest_level_in_complete_extension g f hf
      hK x z hx hfz.le hfinite
  have hfinitew : riemannianEDistOf g x w ≠ ⊤ := by rw [hdist]; exact hfw
  let D := (riemannianEDistOf g x w).toReal
  have hD : riemannianEDistOf g x w = ENNReal.ofReal D :=
    (ENNReal.ofReal_toReal hfinitew).symm
  have hrD : r ≤ D := by
    by_contra hnot
    have hmem : w ∈ riemannianClosedBallOf g x r := by
      change riemannianEDistOf g x w ≤ ENNReal.ofReal r
      rw [hD]
      exact ENNReal.ofReal_le_ofReal (le_of_lt (lt_of_not_ge hnot))
    have hh := hnear w hmem
    rw [hw] at hh
    norm_num at hh
  have hDR : D < (A + 1) * r := by
    have hh : ENNReal.ofReal D < ENNReal.ofReal ((A + 1) * r) := by
      rw [← hD]
      exact hnearz.trans_lt hz
    exact (ENNReal.ofReal_lt_ofReal_iff hR).mp hh
  have hfront : ∀ v ∈ frontier {y | f y ≤ 1},
      ENNReal.ofReal D ≤ riemannianEDistOf g x v := by
    intro v hv
    have hlevel : f v = 1 := frontier_le_subset_eq hf continuous_const hv
    rw [← hD, hdist]
    exact nearest_level_edist_le g g' f hf hx hlevel.ge
      (fun y hy => heq y (hKU hy)) hnearest
  have hxint : x ∈ interior {y | f y ≤ 1} := by
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset ((isOpen_lt hf continuous_const).mem_nhds hx)
      (fun y hy => le_of_lt (show f y < 1 from hy))
  have hball := Geometry.Metric.riemannianEDistOf_closedBall_subset_of_le_frontier_distance
    g (isClosed_le hf continuous_const) hxint ENNReal.ofReal_ne_top hfront
  exact Or.inr ⟨D, w, hrD, hDR, hD, hw, fun y hy => hball hy⟩

end DifferentialGeometry.Geometry

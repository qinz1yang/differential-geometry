module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Topology.VectorBundle.Basic
public import DifferentialGeometry.Geometry.Metric.SmoothTangentScaling

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter
open scoped Topology Manifold

namespace DifferentialGeometry.Geometry

variable {X E : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

theorem continuous_tangent_smul {a : X → ℝ} {v : X → TangentBundle I M}
    (ha : Continuous a) (hv : Continuous v) :
    Continuous (fun x => (TotalSpace.mk' E (v x).proj (a x • (v x).2) : TangentBundle I M)) := by
  have h := (contMDiff_tangent_scaling (I := I) (M := M) (n := 0)).continuous.comp
    (ha.prodMk hv)
  change Continuous (fun x => (fun p : ℝ × TangentBundle I M =>
    (TotalSpace.mk' E p.2.proj (p.1 • p.2.2) : TangentBundle I M)) (a x, v x))
  exact h

end DifferentialGeometry.Geometry

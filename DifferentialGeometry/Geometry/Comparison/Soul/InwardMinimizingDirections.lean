module

public import DifferentialGeometry.Geometry.Comparison.Soul.SoulAngles

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

def inwardMinimizingDirections (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (n q : M) : Set (TangentSpace I q) :=
  {v | g.inner q v v = 1 ∧ intrinsicGeodesic (I := I) g hEnorm q v (dist n q) = n}

theorem mem_inwardMinimizingDirections {g : SmoothRiemannianMetric I M}
    {hEnorm : IsMetricNorm (I := I) (M := M) g} {n q : M} {v : TangentSpace I q} :
    v ∈ inwardMinimizingDirections (I := I) g hEnorm n q ↔
      g.inner q v v = 1 ∧ intrinsicGeodesic (I := I) g hEnorm q v (dist n q) = n :=
  Iff.rfl

theorem inwardMinimizingDirections_nonempty (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) {n q : M} (hnq : n ≠ q) :
    (inwardMinimizingDirections (I := I) g hEnorm n q).Nonempty := by
  have hd : 0 < dist q n := dist_pos.mpr hnq.symm
  obtain ⟨u, hu, hun⟩ :=
    DifferentialGeometry.Geometry.Topology.soul_unit_minimizing_initial
      (I := I) g hEnorm q n hd
  refine ⟨u, hu, ?_⟩
  rw [dist_comm n q]
  exact hun

end DifferentialGeometry.Geometry.Collapse

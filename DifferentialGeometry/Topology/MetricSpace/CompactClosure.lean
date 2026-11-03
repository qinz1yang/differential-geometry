module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Maps
public import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
public import Mathlib.Order.CompletePartialOrder

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Topology

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian

universe u uE uH

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [NeZero (Module.finrank ℝ E)]

omit [CompleteSpace E] in
theorem isCompact_closure_source_of_subset_closedBall
    {X : PointedRiemannianSeq.{u, uE, uH} I} {P : PointedRiemannianManifold.{u, uE, uH} I}
    {f : ℕ → ℕ} (F : PointedRiemannianConvergenceMaps (I := I) X P f)
    (hcomplete : MetricComplete P)
    (hbounded : ∀ i, ∃ R : ℝ,
      (F.partialDiffeomorph i).source ⊆
        riemannianClosedBallOf (I := I) P.metric P.basepoint R) :
    ∀ i, IsCompact (closure (F.partialDiffeomorph i).source) := by
  have hrs : RiemannianMetricComplete (I := I) P.metric :=
    ⟨MetricComplete.complete P hcomplete⟩
  intro i
  obtain ⟨R, hR⟩ := hbounded i
  have hK := RiemannianMetricComplete.closedEBall_isCompact hrs P.basepoint R
  exact IsCompact.of_isClosed_subset hK isClosed_closure
    ((closure_mono hR).trans (le_of_eq hK.isClosed.closure_eq))

end DifferentialGeometry.Topology

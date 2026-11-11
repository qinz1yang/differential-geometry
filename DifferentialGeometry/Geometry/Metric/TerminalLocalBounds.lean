module

public import DifferentialGeometry.Geometry.Metric.Comparison.BallCapture
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Composition
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [CompleteSpace E] [I.Boundaryless] in
theorem closedBall_isCompact_subset_of_local_metric_lower
    (h g : SmoothRiemannianMetric I M) (p : M) {R L r : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hr : r < R / L)
    (hcpt : IsCompact (riemannianClosedBallOf (I := I) h p R))
    (hlower : ∀ y ∈ riemannianClosedBallOf (I := I) h p R,
      ∀ v : TangentSpace I y, h.inner y v v ≤ L ^ 2 * g.inner y v v) :
    IsCompact (riemannianClosedBallOf (I := I) g p r) ∧
      riemannianClosedBallOf (I := I) g p r ⊆ riemannianClosedBallOf (I := I) h p R := by
  let F := PartialDiffeomorph.refl (I := I) M
  have hsub := DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.closedBall_subset_image_of_metric_lower h g F p hR hL hr hcpt
    (Set.subset_univ _) (fun y hy v => by
      change h.inner y v v ≤ L ^ 2 * g.inner y
        (mfderiv I I (id : M → M) y v) (mfderiv I I (id : M → M) y v)
      simpa only [mfderiv_id, ContinuousLinearMap.id_apply] using hlower y hy v)
  have hsub' : riemannianClosedBallOf (I := I) g p r ⊆
      riemannianClosedBallOf (I := I) h p R := by
    change riemannianClosedBallOf (I := I) g p r ⊆
      (id : M → M) '' riemannianClosedBallOf (I := I) h p R at hsub
    simpa only [Set.image_id] using hsub
  refine ⟨hcpt.of_isClosed_subset ?_ hsub', hsub'⟩
  exact isClosed_le (continuous_riemannianEDist g p) continuous_const

end DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [CompleteSpace E] [I.Boundaryless] in
theorem fixed_inner_ball_subset_of_local_metric_bounds
    (h g : SmoothRiemannianMetric I M) (p : M) {R L : ℝ}
    (hR : 0 < R) (hL : 0 < L)
    (hcpt : IsCompact (riemannianClosedBallOf (I := I) h p R))
    (hlower : ∀ y ∈ riemannianClosedBallOf (I := I) h p R,
      ∀ v : TangentSpace I y, h.inner y v v ≤ L ^ 2 * g.inner y v v)
    (hupper : ∀ y ∈ riemannianClosedBallOf (I := I) h p R,
      ∀ v : TangentSpace I y, g.inner y v v ≤ L ^ 2 * h.inner y v v) :
    IsCompact (riemannianClosedBallOf (I := I) g p (R / (2 * L))) ∧
      riemannianClosedBallOf (I := I) g p (R / (2 * L)) ⊆
        riemannianClosedBallOf (I := I) h p R ∧
      riemannianClosedBallOf (I := I) h p (R / (8 * L ^ 2)) ⊆
        riemannianClosedBallOf (I := I) g p (R / (4 * L)) := by
  have hhalf : R / (2 * L) < R / L := by
    apply div_lt_div_of_pos_left hR hL
    linarith
  have hquarter : R / (4 * L) < R / L := by
    apply div_lt_div_of_pos_left hR hL
    linarith
  obtain ⟨hfull, hfullsub⟩ := DifferentialGeometry.Geometry.Metric.closedBall_isCompact_subset_of_local_metric_lower
    h g p hR hL hhalf hcpt hlower
  obtain ⟨hsmall, hsmallsub⟩ := DifferentialGeometry.Geometry.Metric.closedBall_isCompact_subset_of_local_metric_lower
    h g p hR hL hquarter hcpt hlower
  have hinner : R / (8 * L ^ 2) < (R / (4 * L)) / L := by
    rw [div_div]
    apply div_lt_div_of_pos_left hR (by positivity)
    nlinarith [sq_pos_of_pos hL]
  exact ⟨hfull, hfullsub,
    (DifferentialGeometry.Geometry.Metric.closedBall_isCompact_subset_of_local_metric_lower g h p (by positivity) hL hinner
      hsmall (fun y hy v => hupper y (hsmallsub hy) v)).2⟩

section Flow

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]

end Flow

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

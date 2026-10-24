import Mathlib.Topology.Order.Compact
import Mathlib
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.JetGluing.ProductMatching
import DifferentialGeometry.Analysis.Estimates.GeometricTail
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.Weak
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Composition.PartialDiffeomorph
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Existence
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates.BoundedGeometry
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Cage
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Composition
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.HatBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Framed
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.EndpointInverse
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Polar
import DifferentialGeometry.Geometry.Comparison.Volume.Intrinsic.Ratio
import DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.DifferentiatedBasisIdentityOffCenter
import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.CorrectionAtBasepoint
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Functional
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricVariation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Solution.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.FirstDerivativeNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Frame.Invariant
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Curvature.ScalarBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.HeatEquation
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.ConjugatingFlow.Properties
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Coordinates
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Analysis.Multilinear.Norm.HilbertSchmidt
import DifferentialGeometry.Topology.Equicontinuity
import DifferentialGeometry.Topology.LocallyLipschitzOperations
import DifferentialGeometry.Topology.Manifold.OpenEmbedding
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.Evolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.FirstTermBound
import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
import DifferentialGeometry.Topology.ProperMap.Decay

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Bundle _root_.Manifold Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Exponential
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem scalarDecay_edist_ne_top [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (p x : M) :
    riemannianEDistOf (I := I) g p x ≠ ⊤ := by
  let _ : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
  exact riemannianEDist_ne_top (I := I) p x

variable [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance scalarDecayIsManifoldOne : IsManifold I 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

theorem exists_compact_exceptional_ball_of_scalar_decay
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g) (p : M)
    (hdecay : ∀ eps : ℝ, 0 < eps → ∃ D : ℝ, 0 < D ∧
      ∀ x : M, D ≤ (riemannianEDistOf (I := I) g p x).toReal →
        metricScalarAt (I := I) g x ≤ eps)
    {eps : ℝ} (heps : 0 < eps) :
    ∃ D : ℝ, 0 < D ∧ IsCompact (riemannianClosedBallOf (I := I) g p D) ∧
      ∀ x : M, x ∉ riemannianClosedBallOf (I := I) g p D →
        metricScalarAt (I := I) g x ≤ eps := by
  let _ : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (by decide)
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : MetricSpace M := inducedMetricSpace (I := I) g
  have hproper : ProperSpace M := by
    apply ProperSpace.of_isCompact_closedBall_of_le 0
    intro x r hr
    rw [inducedMetricSpace_closedBall g x hr]
    exact hcomplete.closedEBall_isCompact x r
  have hdecay' : ∀ eps : ℝ, 0 < eps → ∃ D : ℝ, 0 < D ∧
      ∀ x : M, D ≤ dist p x → metricScalarAt (I := I) g x ≤ eps := by
    intro eps heps
    obtain ⟨D, hD, hfar⟩ := hdecay eps heps
    refine ⟨D, hD, fun x hx => hfar x ?_⟩
    have hdist := inducedMetricSpace_dist (I := I) g p x
    rw [hdist] at hx
    exact hx
  obtain ⟨D, hD, hcompact, houtside⟩ :=
    DifferentialGeometry.Topology.exists_compact_exceptional_ball_of_decay
      (f := fun x : M => metricScalarAt (I := I) g x) p hdecay' heps
  have hball : Metric.closedBall p D = riemannianClosedBallOf (I := I) g p D := by
    rw [inducedMetricSpace_closedBall g p hD.le]
  refine ⟨D, hD, ?_, ?_⟩
  · simpa [hball] using hcompact
  · intro x hx
    exact houtside x (by
      intro hxb
      exact hx (by simpa [hball] using hxb))

theorem exists_scalar_decay_compact_and_global_bound
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g) (p : M)
    (hdecay : ∀ eps : ℝ, 0 < eps → ∃ D : ℝ, 0 < D ∧
      ∀ x : M, D ≤ (riemannianEDistOf (I := I) g p x).toReal →
        metricScalarAt (I := I) g x ≤ eps) :
    ∃ D : ℝ, 0 < D ∧ ∃ B : ℝ,
      IsCompact (riemannianClosedBallOf (I := I) g p D) ∧
      (∀ x : M, x ∈ riemannianClosedBallOf (I := I) g p D →
        metricScalarAt (I := I) g x ≤ B) ∧
      (∀ x : M, x ∉ riemannianClosedBallOf (I := I) g p D →
        metricScalarAt (I := I) g x ≤ 1) ∧
      (∀ x : M, metricScalarAt (I := I) g x ≤ max 1 B) := by
  classical
  obtain ⟨D, hD, hcompact, houtside⟩ :=
    exists_compact_exceptional_ball_of_scalar_decay g hcomplete p hdecay (eps := 1) one_pos
  have hcontinuous : Continuous (fun x : M => metricScalarAt (I := I) g x) :=
    (metricScalar_smooth (I := I) g).continuous
  obtain ⟨B, hB⟩ := hcompact.bddAbove_image hcontinuous.continuousOn
  have hinside (x : M) (hx : x ∈ riemannianClosedBallOf (I := I) g p D) :
      metricScalarAt (I := I) g x ≤ B := hB ⟨x, hx, rfl⟩
  refine ⟨D, hD, B, hcompact, hinside, houtside, ?_⟩
  intro x
  by_cases hx : x ∈ riemannianClosedBallOf (I := I) g p D
  · exact (hinside x hx).trans (le_max_right 1 B)
  · exact (houtside x hx).trans (le_max_left 1 B)

theorem metricScalar_bddAbove_of_decay
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g) (p : M)
    (hdecay : ∀ eps : ℝ, 0 < eps → ∃ D : ℝ, 0 < D ∧
      ∀ x : M, D ≤ (riemannianEDistOf (I := I) g p x).toReal →
        metricScalarAt (I := I) g x ≤ eps) :
    BddAbove (Set.range (fun x : M => metricScalarAt (I := I) g x)) := by
  obtain ⟨_D, _hD, B, _hcompact, _hinside, _houtside, hglobal⟩ :=
    exists_scalar_decay_compact_and_global_bound g hcomplete p hdecay
  refine ⟨max 1 B, ?_⟩
  rintro y ⟨x, rfl⟩
  exact hglobal x

theorem metricScalar_sSup_bounds_of_decay
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g) (p : M)
    (hscalar : ∀ x : M, 0 ≤ metricScalarAt (I := I) g x)
    (hdecay : ∀ eps : ℝ, 0 < eps → ∃ D : ℝ, 0 < D ∧
      ∀ x : M, D ≤ (riemannianEDistOf (I := I) g p x).toReal →
        metricScalarAt (I := I) g x ≤ eps) :
    0 ≤ sSup (Set.range (fun x : M => metricScalarAt (I := I) g x)) ∧
      ∀ x : M, metricScalarAt (I := I) g x ≤
        sSup (Set.range (fun y : M => metricScalarAt (I := I) g y)) := by
  have hbounded := metricScalar_bddAbove_of_decay g hcomplete p hdecay
  have hupper (x : M) : metricScalarAt (I := I) g x ≤
      sSup (Set.range (fun y : M => metricScalarAt (I := I) g y)) :=
    le_csSup hbounded ⟨x, rfl⟩
  exact ⟨(hscalar p).trans (hupper p), hupper⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

import Mathlib
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.OperatorField.Composition
import DifferentialGeometry.Analysis.Estimates.GeometricTail
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.Weak
import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation.ConnectionDifference
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Regularity.PointwiseDerivative
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.Coefficient.L2JetBound
import DifferentialGeometry.Analysis.Spectral.Intrinsic.ConnectionLaplacianMaximalRegularity
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.CenteredDecomposition
import DifferentialGeometry.Geometry.Collapse.CurvatureRadiusScaling
import DifferentialGeometry.Geometry.Collapse.DistanceSmoothing.LipschitzSmoothing
import DifferentialGeometry.Geometry.Collapse.EdgeTangentialPinning
import DifferentialGeometry.Geometry.Collapse.FiniteSurface.VerticalDirectionLimit
import DifferentialGeometry.Geometry.Collapse.RadialAdaptedCoordinates
import DifferentialGeometry.Geometry.Collapse.RankOneAdaptedCoordinates
import DifferentialGeometry.Geometry.Collapse.RankOneValueCoordinates
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Composition.PartialDiffeomorph
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Existence
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates.BoundedGeometry
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Cage
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Composition
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.HatBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Framed
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.EndpointInverse
import DifferentialGeometry.Geometry.Comparison.AmbientBufferComparison
import DifferentialGeometry.Geometry.Comparison.Distance.Hessian
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLowerBound
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Local
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Polar
import DifferentialGeometry.Geometry.Comparison.Volume.Intrinsic.Ratio
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.PartialDiffeomorph
import DifferentialGeometry.Geometry.Fibration.ManifoldBlockDerivative
import DifferentialGeometry.Geometry.Fibration.ManifoldBlockDerivativeApplications
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Functional
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricVariation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.AllBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Solution.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.FirstDerivativeNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Frame.Invariant
import Mathlib.Topology.Order.IsLUB
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.CovariantDerivative.Estimate
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Limit.Smooth
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Compactness
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.RicciFromJets
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Restart.SolutionBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Curvature.ScalarBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Parabolic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.HeatEquation
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.DeTurck.Existence
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.DeTurck.Regularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.DeTurck.VectorFieldFamily
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.GaugeRecovery.FlatInteriorRicciFlowPde
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.FirstOrderPairing
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Background.Time.FirstOrderAffineRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Galerkin.CoordinateSolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Pairing.TopOrderPermutationH4Bounds
import DifferentialGeometry.Geometry.Metric.Approximation.Transport
import DifferentialGeometry.Geometry.Metric.Family.Uhlenbeck
import DifferentialGeometry.Geometry.Metric.Sphere.Polar.Bijection
import DifferentialGeometry.Tensor.Alternating.Bundle.Defs
import DifferentialGeometry.Topology.Manifold.CountableAtlas
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
import DifferentialGeometry.Topology.Manifold.Paths
import DifferentialGeometry.Topology.MetricSpace.CalibratedSignedPrefix
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.Evolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.FirstTermBound

set_option autoImplicit false

noncomputable section

open Set Filter Function Bundle
open scoped Topology Manifold ContDiff
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Chain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem mvfderiv_comp_hasFDerivAt {f : M → F} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, F) f x)
    {φ : F → G} {φ' : F →L[ℝ] G} (hφ : HasFDerivAt φ φ' (f x)) (v : TangentSpace I x) :
    mvfderiv I (fun y => φ (f y)) x v = φ' (mvfderiv I f x v) := by
  have h := hφ.hasMFDerivAt.comp x hf.hasMFDerivAt
  rw [mvfderiv_apply_LC, mvfderiv_apply_LC]
  change mfderiv I 𝓘(ℝ, G) (φ ∘ f) x v = _
  rw [h.mfderiv]
  rfl

theorem mvfderiv_clm_comp {f : M → F} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, F) f x)
    (A : F →L[ℝ] G) (v : TangentSpace I x) :
    mvfderiv I (fun y => A (f y)) x v = A (mvfderiv I f x v) :=
  mvfderiv_comp_hasFDerivAt hf A.hasFDerivAt v

theorem mvfderiv_comp_hasDerivAt {f : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    {φ : ℝ → ℝ} {φ' : ℝ} (hφ : HasDerivAt φ φ' (f x)) (v : TangentSpace I x) :
    mvfderiv I (fun y => φ (f y)) x v = φ' * mvfderiv I f x v := by
  rw [mvfderiv_comp_hasFDerivAt hf hφ.hasFDerivAt v]
  simp [mul_comm]

end Chain

section Lipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompleteSpace M]
  [SigmaCompactSpace M]

theorem abs_mvfderiv_le_of_lipschitzOn_riem (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b : M, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) {f : M → ℝ}
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    {L : ℝ} (hlip : ∀ y ∈ U, ∀ z ∈ U, |f y - f z| ≤ L * dist y z) (v : TangentSpace I x) :
    |mvfderiv I f x v| ≤ L * Real.sqrt (g.inner x v v) := by
  let hRB : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  have hRM : IsRiemannianManifold I M := ⟨fun a b => by
    change edist a b = riemannianEDistOf g a b
    rw [edist_dist, hmetric]⟩
  have hcont : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have hEnorm : IsMetricNorm (I := I) g := isMetricNorm_of_riemannianBundle g
  have hunit : ∀ w : TangentSpace I x, g.inner x w w = 1 → |mvfderiv (I := I) f x w| ≤ L :=
    fun w hw => DifferentialGeometry.Geometry.Comparison.abs_mvfderiv_le_of_lipschitzOn g hEnorm
      hU hx hf hlip w hw
  exact abs_mvfderiv_le_mul_sqrt_of_unit g hEnorm hunit v

theorem norm_mvfderiv_le_of_lipschitzOn_riem {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b : M, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) {f : M → W}
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) (hf : MDifferentiableAt I 𝓘(ℝ, W) f x)
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ y ∈ U, ∀ z ∈ U, ‖f y - f z‖ ≤ L * dist y z)
    (v : TangentSpace I x) :
    ‖mvfderiv I f x v‖ ≤ L * Real.sqrt (g.inner x v v) := by
  set w : W := mvfderiv I f x v with hw
  rcases eq_or_ne w 0 with h0 | h0
  · rw [h0, norm_zero]
    positivity
  set u : W := ‖w‖⁻¹ • w with hu
  have hnu : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  let A : W →L[ℝ] ℝ := innerSL ℝ u
  have hA : mvfderiv I (fun y => A (f y)) x v = A w := mvfderiv_clm_comp hf A v
  have hAw : A w = ‖w‖ := by
    change inner ℝ u w = ‖w‖
    rw [hu, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp [norm_ne_zero_iff.mpr h0]
  have hlipA : ∀ y ∈ U, ∀ z ∈ U, |A (f y) - A (f z)| ≤ L * dist y z := by
    intro y hy z hz
    rw [← map_sub]
    calc |A (f y - f z)| = |inner ℝ u (f y - f z)| := rfl
      _ ≤ ‖u‖ * ‖f y - f z‖ := abs_real_inner_le_norm _ _
      _ = ‖f y - f z‖ := by rw [hnu, one_mul]
      _ ≤ L * dist y z := hlip y hy z hz
  have hfA : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => A (f y)) x :=
    A.hasFDerivAt.differentiableAt.comp_mdifferentiableAt hf
  have h := abs_mvfderiv_le_of_lipschitzOn_riem g hmetric hU hx hfA hlipA v
  rw [hA, hAw, abs_norm] at h
  exact h

end Lipschitz

end DifferentialGeometry.Geometry.Collapse

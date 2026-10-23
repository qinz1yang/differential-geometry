import Mathlib
import DifferentialGeometry.Analysis.Calculus.AbsolutelyContinuous
import DifferentialGeometry.Analysis.Calculus.AnalyticTransfer
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.LocalSecondDerivativeFormula
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.OperatorField.Application
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.OperatorField.Composition
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.L2Operator.MixedTensor
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.L2Operator.UnboundedOperator
import DifferentialGeometry.Analysis.Elliptic.Operator.DirichletForm
import DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.UniformDiffQuotBoundFromDomain.Cutoff
import DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.BilinearH1ComplFromDomainPow2
import DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.BilinearH1ComplResidualChain
import DifferentialGeometry.Analysis.Elliptic.Regularity.FChartResidual.MemW1pResidual
import DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.Laplacian.IntegralForm
import DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart.H2
import DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication.Smooth
import DifferentialGeometry.Analysis.Elliptic.Regularity.ManifoldH2.NonSmooth
import DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothFChartResidual.BilinearBoundChartInvGramPartialCoeff
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv.SmoothExtensionExpansion
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovariantDerivativeBounds.SlotCorrection.ChartComponentFormula
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.DirichletForm.FinsetSumSwap
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.InteriorRegularity.NirenbergH2
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.InteriorRegularity.TensorAllOrdersRegularity
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.SecondCovDerivExpansion.LocalSecondCovariantDerivativeProjection
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.SecondCovDerivExpansion.SmoothExtensionComponent
import DifferentialGeometry.Analysis.Estimates.GeometricTail
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Family
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.CoefficientPullback
import DifferentialGeometry.Analysis.Integration.Measure.Family.VolumeVariation
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.CompactVolumeEquivalence
import DifferentialGeometry.Analysis.ODE.Flow.Complete
import DifferentialGeometry.Analysis.ODE.Flow.HigherRegularity.Variational.FirstOrderExistence
import DifferentialGeometry.Analysis.ODE.Flow.HigherRegularity.Variational.LinearMapSmoothness
import DifferentialGeometry.Analysis.ODE.InvariantSet.Nagumo
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.Bijective.ChartCoverBijective
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothInSpace.VariationalODE.EuclideanVariationalODE
import DifferentialGeometry.Analysis.Parabolic.DeTurckLinearization.Operator
import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.LieDerivative.Pairing
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.Weak
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.Semigroup.MildSolutionExistence
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nemytskii.LocallyLipschitzModulus
import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.LinearizedChristoffel
import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation.ConnectionDifference
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Regularity.PointwiseDerivative
import DifferentialGeometry.Analysis.Sobolev.Chart.BanachCompleteness.BanachManifold
import DifferentialGeometry.Analysis.Sobolev.Chart.CrossChartBounds.CrossChartBound
import DifferentialGeometry.Analysis.Sobolev.Chart.CrossChartBounds.CrossChartIdentity
import DifferentialGeometry.Analysis.Sobolev.Chart.SmoothDensity.SmoothMulQuant
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Morrey.Basic
import DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.ProductTwoTerm
import DifferentialGeometry.Analysis.Sobolev.HebeyBlock.ChartParallelTransportOpNorm.ChristoffelCkBound
import DifferentialGeometry.Analysis.Sobolev.HebeyBlock.ChristoffelCorrectionL2.ChristoffelCorrectionAtomL2Bound
import DifferentialGeometry.Analysis.Sobolev.HebeyBlock.ChristoffelCorrectionL2.FiberNormGradientDecomp
import DifferentialGeometry.Analysis.Sobolev.HebeyBlock.ChristoffelCorrectionL2.IntrinsicCovAtomL2Fiber
import DifferentialGeometry.Analysis.Sobolev.HebeyBlock.ChristoffelCorrectionL2.IntrinsicSlotOpNormRiem
import DifferentialGeometry.Analysis.Sobolev.HebeyBlock.FiberNorm.ChartFrameNorm
import DifferentialGeometry.Analysis.Sobolev.Nirenberg.ChartBilinearDischarge.SubstitutionChartBilinear
import DifferentialGeometry.Analysis.Sobolev.Nirenberg.SubstitutionIdentity.ChartBilinearTrivialCases
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert.Density
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert.L2BanachIsomorphism
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.Coefficient.L2JetBound
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.SlotInsertSelfAdjointPairing
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Coefficient.PerOrderJetTower
import DifferentialGeometry.Analysis.Sobolev.Tools.DifferenceQuotient.WeakLimit
import DifferentialGeometry.Analysis.Spectral.Intrinsic.ConnectionLaplacianMaximalRegularity
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.CenteredDecomposition
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.RicciRHSRealizeJet
import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricPerturbation.Difference.JetNorm
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartLeviCivitaParallelCLMOpNorm
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry.GoodSetMeasure
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry.IntrinsicL2Bridge
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry.JinvContinuity
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Curvature.DifferentialOperatorProportionalBounds
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SelfAdjointDerivative
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.OrderZero
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.Tensor
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.CurvatureCoefficientField
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Component.QuantitativeH2Estimate
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.Basic
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.CarrierBounds
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.Sobolev.EnergyBound
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Energy.UniformBound
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Lp.NumeratorBound
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Lp.UniformBound
import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent.ComponentSobolevBoundPerSection
import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChristoffelCorrection.ChristoffelL2BoundFromH1
import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.WeakPartial.PartialL2BoundFromH1
import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.WeakPartial.PartialL2Transfer
import DifferentialGeometry.Analysis.Spectral.Tensor.NormEstimates.TensorComponent.GradientL2Atoms.CovariantRiemannian
import DifferentialGeometry.Analysis.Spectral.Tensor.NormEstimates.TensorComponent.GradientL2Atoms.Measurability
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Equivalence.SecondOrderSpectralIterate
import DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.Tensor.ChartTwistBound
import DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.Tensor.SlotBound
import DifferentialGeometry.Bundle.HomNorm
import DifferentialGeometry.External.DeGiorgi.SobolevPoincare
import DifferentialGeometry.Geometry.Collapse.CurvatureRadiusScaling
import DifferentialGeometry.Geometry.Collapse.DistanceSmoothing.LipschitzSmoothing
import DifferentialGeometry.Geometry.Collapse.SublevelCore.JointWitnessConeRadial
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
import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSSecondCovariantDerivative
import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.CanonicalConnection
import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.CorrectionAtBasepoint
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Commutation.ParallelNaturality
import DifferentialGeometry.Geometry.Connection.Realization.Basic
import DifferentialGeometry.Geometry.Connection.Realization.TensorNabla
import DifferentialGeometry.Geometry.Connection.RicciIdentity.MixedComponents
import DifferentialGeometry.Geometry.Connection.TensorNabla.Regularity.TensorRS
import DifferentialGeometry.Geometry.Coordinates.NablaComponents.TensorRS.RankOneTwo
import DifferentialGeometry.Geometry.Curvature.Components.RicciIdentity
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Bounds.CovariantTwoTensor.FiberNorm
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Bounds.Tensor.Pointwise
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Bounds.Uniform.SmoothTensor
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.TensorIdentification
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.Commutator.SlotZeroFrameTrace
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.Estimates.RankRaisingBilinearGrid
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.MovingFrame.BracketContraction
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.MovingFrame.ContractionTerms
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.MovingFrame.CurvatureTracePairing
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.MovingFrame.RemainderDivergenceForm
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.Weitzenbock.IntegratedSecondOrder
import DifferentialGeometry.Geometry.Curvature.SecondOrderDefect.FrameComponentBound
import DifferentialGeometry.Geometry.Curvature.SecondOrderDefect.MetricTraceIntertwining
import DifferentialGeometry.Geometry.Exponential.LocalAddition.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.DeTurck.PullbackFlat
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Functional
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricVariation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.AllBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Solution.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.FirstDerivativeNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Frame.Invariant
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.EvolutionEquation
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
import DifferentialGeometry.Geometry.Geodesic.Maximal.Homogeneity
import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottConvergence
import DifferentialGeometry.Geometry.Metric.Approximation.RealSplitting
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Coordinates
import DifferentialGeometry.Geometry.Metric.DeTurck.PullbackEvaluation
import DifferentialGeometry.Geometry.Metric.Family.Uhlenbeck
import DifferentialGeometry.Geometry.Metric.LieDerivative.Naturality
import DifferentialGeometry.Geometry.Metric.Pullback.Evaluation.ChainRule
import DifferentialGeometry.Geometry.Metric.Scaling
import DifferentialGeometry.Geometry.Metric.Scaling.Rescale
import DifferentialGeometry.Geometry.Metric.Scaling.RescaleGeometry
import DifferentialGeometry.Geometry.Metric.Sphere.Polar.Bijection
import DifferentialGeometry.Geometry.Operator.Gradient.Basic
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Tensor.Alternating.Bundle.Defs
import DifferentialGeometry.Tensor.Multilinear.Curry.Basic
import DifferentialGeometry.Tensor.Multilinear.Smoothness.LinearIsometry
import DifferentialGeometry.Tensor.Product.Basis
import DifferentialGeometry.Topology.Equicontinuity
import DifferentialGeometry.Topology.FiberBundle.Separation
import DifferentialGeometry.Topology.LocallyLipschitzOperations
import DifferentialGeometry.Topology.Manifold.CountableAtlas
import DifferentialGeometry.Topology.Manifold.OpenEmbedding
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
import DifferentialGeometry.Topology.Manifold.Paths
import DifferentialGeometry.Topology.MetricSpace.CalibratedSignedPrefix
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.Evolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.FirstTermBound

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Metric
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

theorem core_clauses_of_radial_clauses_at_scale {X : Type*} [m : MetricSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] (g : SmoothRiemannianMetric I X) {R : ℝ} (hR : 0 < R)
    (p : X) {ε : ℝ≥0} (hε1 : (ε : ℝ) < 1) {e : ℝ} (he1 : e < 1 / 40) {F : X → ℝ}
    (h : letI := m.rescale R⁻¹ (inv_pos.mpr hR)
      let gR := scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
      (∃ O : Set X, IsOpen O ∧ {x : X | 1 / 10 ≤ dist x p ∧ dist x p ≤ 10} ⊆ O ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O) ∧
      (∀ x, |F x - Metric.infDist x {p}| < e) ∧
      (∀ x y, |(F x - Metric.infDist x {p}) - (F y - Metric.infDist y {p})| ≤
        (ε : ℝ) * dist x y) ∧
      ∀ q ∈ {x : X | 1 / 10 ≤ dist x p ∧ dist x p ≤ 10},
        1 - (ε : ℝ) ≤ Real.sqrt (gR.inner q (gradFun gR F q) (gradFun gR F q))) :
    letI := m.rescale R⁻¹ (inv_pos.mpr hR)
    let gR : SmoothRiemannianMetric I X := scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
    e < 1 / 40 ∧ (∀ x, |F x - dist p x| < e) ∧ LipschitzWith ε (fun x => F x - dist p x) ∧
      ∃ W : Set X, IsOpen W ∧ (∀ x, 1 / 10 ≤ dist p x → dist p x ≤ 10 → x ∈ W) ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F W ∧
        ∀ x, 1 / 10 ≤ dist p x → dist p x ≤ 10 →
          (1 - (ε : ℝ)) ^ 2 ≤ gR.inner x (gradientFun (I := I) gR F x)
            (gradientFun (I := I) gR F x) := by
  let := m.rescale R⁻¹ (inv_pos.mpr hR)
  obtain ⟨⟨O, hO, hshell, hFO⟩, hclose, hdiff, hgrad⟩ := h
  refine ⟨he1, fun x => ?_, ?_, O, hO, fun x h1 h2 => hshell ⟨?_, ?_⟩, hFO, fun x h1 h2 => ?_⟩
  · have hx := hclose x
    rwa [Metric.infDist_singleton, dist_comm] at hx
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have hxy := hdiff x y
    rw [Metric.infDist_singleton, Metric.infDist_singleton, dist_comm x p, dist_comm y p] at hxy
    rw [Real.dist_eq]
    exact hxy
  · rw [dist_comm]; exact h1
  · rw [dist_comm]; exact h2
  · have hq := hgrad x ⟨by rw [dist_comm]; exact h1, by rw [dist_comm]; exact h2⟩
    have h0 : 0 ≤ 1 - (ε : ℝ) := by linarith
    have hnn : 0 ≤ (scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).inner x
        (gradFun (scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g) F x)
        (gradFun (scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g) F x) :=
      metric_inner_self_nonneg _ _ _
    have hsq := pow_le_pow_left₀ h0 hq 2
    rw [Real.sq_sqrt hnn] at hsq
    exact hsq

end DifferentialGeometry.Geometry.Collapse

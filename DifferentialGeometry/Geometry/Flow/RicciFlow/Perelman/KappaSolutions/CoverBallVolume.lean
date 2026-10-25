import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.JetGluing.ProductMatching
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.ChartComponentFrameTrace
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.LocalSecondDerivativeFormula
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Weitzenbock.IntegratedCovariantTensor
import DifferentialGeometry.Analysis.Elliptic.Regularity.FChartResidual.MemW1pResidual
import DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothFChartResidual.BilinearBoundChartInvGramPartialCoeff
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv.SmoothExtensionExpansion
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.InteriorRegularity.NirenbergH2
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.InteriorRegularity.TensorAllOrdersRegularity
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.SecondCovDerivExpansion.LocalSecondCovariantDerivativeProjection
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.SecondCovDerivExpansion.SmoothExtensionComponent
import DifferentialGeometry.Analysis.Estimates.GeometricTail
import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.Regularity.PushforwardSmooth
import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.LieDerivative.Pairing
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.Weak
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.Semigroup.MildSolutionExistence
import DifferentialGeometry.Analysis.Sobolev.HebeyBlock.ChristoffelCorrectionL2.FiberNormGradientDecomp
import DifferentialGeometry.Analysis.Sobolev.HebeyBlock.ChristoffelCorrectionL2.IntrinsicCovAtomL2Fiber
import DifferentialGeometry.Analysis.Sobolev.HebeyBlock.ChristoffelCorrectionL2.IntrinsicSlotOpNormRiem
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.InverseMetricDifferenceCoefficient
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Curvature.DifferentialOperatorProportionalBounds
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.Bilinear
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.Tensor
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ConnectionBicontraction
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.DeTurckLieBicontraction
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Component.QuantitativeH2Estimate
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.Basic
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.CarrierBounds
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.Sobolev.EnergyBound
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Energy.UniformBound
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Lp.NumeratorBound
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Lp.UniformBound
import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent.ComponentSobolevBoundPerSection
import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.WeakPartial.PartialL2Transfer
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Composition.PartialDiffeomorph
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Existence
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates.BoundedGeometry
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Cage
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Composition
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.HatBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Framed
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.EndpointInverse
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Polar
import DifferentialGeometry.Geometry.Comparison.Volume.Intrinsic.Ratio
import DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.DifferentiatedBasisIdentityOffCenter
import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSSecondCovariantDerivative
import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.CorrectionAtBasepoint
import DifferentialGeometry.Geometry.Connection.ParsevalFrameField
import DifferentialGeometry.Geometry.Connection.TensorNabla.Curvature.TensorRS
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Weitzenbock
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Bounds.CovariantTwoTensor.FiberNorm
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Bounds.Tensor.Pointwise
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Bounds.Uniform.SmoothTensor
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.ParsevalTrace
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.RicciEndomorphism
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.Commutator.SlotZeroFrameTrace
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.ConnectionDifference.CovariantDerivative
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.CurvatureOperator.CovariantDerivativeGrid
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.CurvatureOperator.DifferentiatedCurvature
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.Weitzenbock.IntegratedSecondOrder
import DifferentialGeometry.Geometry.Curvature.SecondOrderDefect.FrameComponentBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Functional
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricVariation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Solution.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.FirstDerivativeNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Frame.Invariant
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.EvolutionEquation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Curvature.ScalarBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.HeatEquation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.ScalarLowerBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.ConjugatingFlow.Properties
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.GaugeRecovery.RicciFlowPdeAtZero
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Coordinates
import DifferentialGeometry.Geometry.Metric.DeTurck.PullbackEvaluation
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.ManifoldSmoothness
import DifferentialGeometry.Geometry.Metric.LieDerivative.Naturality
import DifferentialGeometry.Geometry.Metric.Pullback.Evaluation.ChainRule
import DifferentialGeometry.Geometry.Metric.UniversalCover.Completeness
import DifferentialGeometry.Geometry.Metric.UniversalCover.Metric
import DifferentialGeometry.Analysis.Multilinear.Norm.HilbertSchmidt
import DifferentialGeometry.Topology.Covering.Smooth.LocalDiffeomorph
import DifferentialGeometry.Topology.Covering.SmoothLift
import DifferentialGeometry.Topology.Equicontinuity
import DifferentialGeometry.Topology.LocallyLipschitzOperations
import DifferentialGeometry.Topology.Manifold.InjectiveLocalDiffeomorph
import DifferentialGeometry.Topology.Manifold.OpenEmbedding
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.Evolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.FirstTermBound

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open MeasureTheory Set Bundle _root_.Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.Integral.Measure
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [ConnectedSpace M] in
theorem universalCover_image_ball_liftedMetric
    (g : SmoothRiemannianMetric I M) (x : UniversalCover M)
    (r : ℝ) (hr : 0 < r) :
    (UniversalCover.proj : UniversalCover M → M) ''
        riemannianBallOf (I := I) (UniversalCover.liftedMetric (I := I) g) x r =
      riemannianBallOf (I := I) g (UniversalCover.proj x) r := by
  have _hr : 0 < r := hr
  let gL := UniversalCover.liftedMetric (I := I) g
  let _ : RiemannianBundle (fun z : M => TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun z : UniversalCover M => TangentSpace I z) :=
    ⟨gL.toRiemannianMetric⟩
  let _ : ∀ z : M, InnerProductSpace ℝ (TangentSpace I z) :=
    fun z => Bundle.instInnerProductSpaceReal (E := fun z : M => TangentSpace I z) z
  let _ : ∀ z : UniversalCover M, InnerProductSpace ℝ (TangentSpace I z) :=
    fun z => Bundle.instInnerProductSpaceReal (E := fun z : UniversalCover M => TangentSpace I z) z
  let _ : ∀ z : M, NormedSpace ℝ (TangentSpace I z) := fun z => inferInstance
  let _ : ∀ z : UniversalCover M, NormedSpace ℝ (TangentSpace I z) := fun z => inferInstance
  have hcrb : IsContinuousRiemannianBundle E (fun z : M => TangentSpace I z) :=
    ⟨⟨fun z => g.inner z, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have hcrbL : IsContinuousRiemannianBundle E (fun z : UniversalCover M => TangentSpace I z) :=
    ⟨⟨fun z => gL.inner z, gL.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have _hlcm : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let _ : RegularSpace M := inferInstance
  let _ : RegularSpace (UniversalCover M) := UniversalCover.uc_regularSpace (M := M) I
  let _ : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  let _ : PseudoEMetricSpace (UniversalCover M) :=
    UniversalCover.ucPseudoEMetricSpace (I := I) (M := M) gL
  have hnorm : ∀ (z : M) (v : TangentSpace I z),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner z v v)) := by
    intro z v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    congr 1
  have hnormL : ∀ (z : UniversalCover M) (v : TangentSpace I z),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (gL.inner z v v)) := by
    intro z v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    congr 1
  ext y
  constructor
  · rintro ⟨x', hx', rfl⟩
    have hlip := UniversalCover.proj_lipschitzWith_one (I := I) (M := M) g hnorm hnormL
    have h := hlip x x'
    rw [ENNReal.coe_one, one_mul] at h
    rw [IsRiemannianManifold.out (I := I) (M := UniversalCover M) x x',
      IsRiemannianManifold.out (I := I) (M := M) (UniversalCover.proj x)
        (UniversalCover.proj x')] at h
    exact lt_of_le_of_lt h hx'
  · intro hy
    obtain ⟨γ, hγ0, hγ1, hγsmooth, hγlen⟩ :=
      Manifold.exists_lt_of_riemannianEDist_lt (I := I) (M := M) hy
    let γc : C(unitInterval, M) :=
      ⟨fun t => γ (t : ℝ),
        hγsmooth.continuousOn.comp_continuous continuous_subtype_val (fun t => t.2)⟩
    have hγc0 : γc 0 = UniversalCover.proj x := by
      change γ (0 : ℝ) = UniversalCover.proj x
      rw [hγ0]
    let Γ : C(unitInterval, UniversalCover M) :=
      (UniversalCover.proj_isCoveringMap).liftPath γc x hγc0
    have hΓ_lifts : UniversalCover.proj ∘ Γ = γc :=
      IsCoveringMap.liftPath_lifts (UniversalCover.proj_isCoveringMap) γc x hγc0
    have hΓ0 : Γ 0 = x :=
      IsCoveringMap.liftPath_zero (UniversalCover.proj_isCoveringMap) γc x hγc0
    have hΓproj : ∀ t, UniversalCover.proj (Γ t) = γc t := fun t => congr_fun hΓ_lifts t
    have hγcsmooth : ContMDiff (𝓡∂ 1) I 1 γc := by
      rw [← contMDiffOn_comp_projIcc_iff (x := (0 : ℝ)) (y := 1)]
      refine hγsmooth.congr (fun t ht => ?_)
      change γ ↑(Set.projIcc 0 1 zero_le_one t) = γ t
      rw [Set.projIcc_of_mem zero_le_one ht]
    have hΓsmooth : ContMDiff (𝓡∂ 1) I 1 Γ :=
      DifferentialGeometry.Topology.contMDiff_one_of_lift_through_localDiffeomorph
        (p := (UniversalCover.proj : UniversalCover M → M))
        UniversalCover.proj_localDiffeo hγcsmooth Γ hΓproj
    let Γℝ : ℝ → UniversalCover M := fun t => Γ (Set.projIcc 0 1 zero_le_one t)
    have hΓℝsmooth : ContMDiffOn 𝓘(ℝ, ℝ) I 1 Γℝ (Set.Icc (0 : ℝ) 1) :=
      contMDiffOn_comp_projIcc_iff.mpr hΓsmooth
    have hΓℝ0 : Γℝ 0 = x := by
      change Γ (Set.projIcc 0 1 zero_le_one 0) = x
      simpa using hΓ0
    have hproj_Γℝ : ∀ t ∈ Set.Icc (0 : ℝ) 1, UniversalCover.proj (Γℝ t) = γ t := by
      intro t ht
      change UniversalCover.proj (Γ (Set.projIcc 0 1 zero_le_one t)) = γ t
      rw [hΓproj, Set.projIcc_of_mem zero_le_one ht]
      rfl
    have hlen_eq : pathELength I (fun t => UniversalCover.proj (Γℝ t)) 0 1 =
        pathELength I γ 0 1 :=
      pathELength_congr (fun t ht => hproj_Γℝ t ht)
    have hlen_proj : pathELength I (fun t => UniversalCover.proj (Γℝ t)) 0 1 =
        pathELength I Γℝ 0 1 :=
      UniversalCover.proj_pathELength_eq (I := I) (M := M) g hnorm hnormL hΓℝsmooth
    have hed : riemannianEDistOf (I := I) gL x (Γℝ 1) ≤ pathELength I Γℝ 0 1 :=
      Manifold.riemannianEDist_le_pathELength (I := I) (M := UniversalCover M) hΓℝsmooth
        hΓℝ0 rfl zero_le_one
    refine ⟨Γℝ 1, ?_, ?_⟩
    · calc riemannianEDistOf (I := I) gL x (Γℝ 1) ≤ pathELength I Γℝ 0 1 := hed
        _ = pathELength I (fun t => UniversalCover.proj (Γℝ t)) 0 1 := hlen_proj.symm
        _ = pathELength I γ 0 1 := hlen_eq
        _ < ENNReal.ofReal r := hγlen
    · rw [hproj_Γℝ 1 (by norm_num)]
      exact hγ1

variable [SecondCountableTopology M]

private local instance upstreamCoverVolumeMeasurable : MeasurableSpace M := borel M
private local instance upstreamCoverVolumeBorel : BorelSpace M := ⟨rfl⟩
private local instance upstreamCoverVolumeLiftMeasurable :
    MeasurableSpace (UniversalCover M) := borel (UniversalCover M)
private local instance upstreamCoverVolumeLiftBorel :
    BorelSpace (UniversalCover M) := ⟨rfl⟩
private local instance upstreamCoverVolumeC1 : IsManifold I 1 M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance upstreamCoverVolumeLiftC1 :
    IsManifold I 1 (UniversalCover M) := IsManifold.of_le (n := ∞) (by decide)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

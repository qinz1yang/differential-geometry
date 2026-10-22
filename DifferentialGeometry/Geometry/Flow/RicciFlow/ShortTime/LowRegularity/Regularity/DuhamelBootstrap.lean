import DifferentialGeometry.Analysis.Calculus.Compactness.DiagonalSubsequence
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.JetGluing.ProductMatching
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.OperatorField.Application
import DifferentialGeometry.Analysis.Elliptic.Regularity.FChartResidual.MemW1pResidual
import DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothFChartResidual.BilinearBoundChartInvGramPartialCoeff
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.InteriorRegularity.NirenbergH2
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.InteriorRegularity.TensorAllOrdersRegularity
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.CompactVolumeEquivalence
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.DiffeomorphismFamily.ManifoldIntegralFlow
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.Regularity.PushforwardSmooth
import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.LieDerivative.Pairing
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.CrossScaleParabolicTraceEnergy
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.Semigroup.MildSolutionExistence
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.FixedPoint.PartialForcing
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nemytskii.LocallyLipschitzModulus
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.FieldIdentification
import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.LinearizedChristoffel
import DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.ProductTwoTerm
import DifferentialGeometry.Analysis.Sobolev.HebeyBlock.ChartParallelTransportOpNorm.ChristoffelCkBound
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.RadiusFree
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert.Density
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert.L2BanachIsomorphism
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.SlotInsertSelfAdjointPairing
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Coefficient.PerOrderJetTower
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.RicciRHSRealizeJet
import DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.Duhamel.Smoothing
import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricPerturbation.Difference.JetNorm
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Curvature.DifferentialOperatorProportionalBounds
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SelfAdjointDerivative
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Permutation.Jets
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.Tensor
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.CurvatureCoefficientField
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Component.QuantitativeH2Estimate
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.Basic
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.CarrierBounds
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.Sobolev.EnergyBound
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Energy.UniformBound
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Lp.NumeratorBound
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Lp.UniformBound
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCompactSupportDense
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Equivalence.SecondOrderSpectralIterate
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Bounds.Uniform.SmoothTensor
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.TensorIdentification
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.Commutator.SlotZeroFrameTrace
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.Estimates.RankRaisingBilinearGrid
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.MovingFrame.BracketContraction
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.MovingFrame.ContractionTerms
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.MovingFrame.CurvatureTracePairing
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.MovingFrame.RemainderDivergenceForm
import DifferentialGeometry.Geometry.Curvature.SecondOrderDefect.MetricTraceIntertwining
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Convergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceEstimates
import DifferentialGeometry.Geometry.Flow.RicciFlow.DeTurck.Pullback
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.Higher
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Forcing.SmoothIdentification
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Solution.MetricSmallness
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Coordinates
import DifferentialGeometry.Geometry.Metric.DeTurck.PullbackEvaluation
import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.ManifoldSmoothness
import DifferentialGeometry.Geometry.Metric.LieDerivative.Naturality
import DifferentialGeometry.Geometry.Metric.Pullback.Evaluation.DerivativeDecomposition
import DifferentialGeometry.Geometry.Metric.QuadraticBounds.FiniteArrayNorm
import DifferentialGeometry.Topology.Equicontinuity
import DifferentialGeometry.Topology.Manifold.OpenEmbedding

open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Parabolic
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {a T : ℝ}

def duhamelCross (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    {T : ℝ} (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    CrossScaleField (I := I) (M := M) g r s a T where
  highRegularity := maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ f
  lowRegularity := maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ f
  link := solutionField_toFun_ae (I := I) (M := M) hT
    (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) u₀ f

omit [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M] in
theorem crossRepr_toFun
    (u : CrossScaleField (I := I) (M := M) g r s a T)
    (hT : 0 < T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a ≤ a + 1 by linarith) (u.repr t) = u.lowRegularity.toFun t := by
  refine TensorHs.ext ?_
  funext i
  rw [tensorHsInclusion_coeff_apply, u.repr_coeff hT ht]
  rfl

omit [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M] in
theorem crossRepr_hi_ae
    (u : CrossScaleField (I := I) (M := M) g r s a T)
    (hT : 0 < T) :
    (fun t => u.repr t) =ᵐ[timeMeasure T]
      fun t => tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a + 1 ≤ a + 2 by linarith) (u.highRegularity t) := by
  filter_upwards [u.ae_coeffFun_eq_hiL2,
    ae_restrict_mem (μ := volume) measurableSet_Icc] with t hcoeff ht
  refine TensorHs.ext ?_
  funext i
  rw [u.repr_coeff hT ht, tensorHsInclusion_coeff_apply]
  exact hcoeff i

omit [BoundarylessManifold I M] in
theorem duhamelRepr_toFun
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    {T : ℝ} (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a ≤ a + 1 by linarith)
        ((duhamelCross (I := I) (M := M) g r s a hT u₀ f).repr t) =
      (maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ f).toFun t := by
  simpa only [duhamelCross] using
    crossRepr_toFun (I := I) (M := M)
      (duhamelCross (I := I) (M := M) g r s a hT u₀ f) hT ht

omit [BoundarylessManifold I M] in
theorem duhamelRepr_field_ae
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    {T : ℝ} (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    (fun t => (duhamelCross (I := I) (M := M) g r s a hT u₀ f).repr t)
      =ᵐ[timeMeasure T]
        fun t => tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (show a + 1 ≤ a + 2 by linarith)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ f t) := by
  simpa only [duhamelCross] using
    crossRepr_hi_ae (I := I) (M := M)
      (duhamelCross (I := I) (M := M) g r s a hT u₀ f) hT

omit [BoundarylessManifold I M] in
theorem duhamelRepr_meas
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    {T : ℝ} (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    AEStronglyMeasurable
      (fun t => (duhamelCross (I := I) (M := M)
        g r s a hT u₀ f).repr t)
      (timeMeasure T) := by
  have hfield : AEStronglyMeasurable
      (fun t => tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show a + 1 ≤ a + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          a hT u₀ f t))
      (timeMeasure T) :=
    (tensorHsInclusion (I := I) (M := M)
      (g := g) (r := r) (s := s)
      (show a + 1 ≤ a + 2 by linarith)).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable
          (maximalRegularityDuhamelSolutionField (I := I) (M := M)
            a hT u₀ f))
  exact hfield.congr
    (duhamelRepr_field_ae (I := I) (M := M)
      g r s a hT u₀ f).symm

omit [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M] in
theorem crossRepr_ball
    (u : CrossScaleField (I := I) (M := M) g r s a T)
    (hT : 0 < T) {R : ℝ} (hR : 0 ≤ R)
    (hball : ∀ᵐ t ∂(timeMeasure T),
      ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a + 1 ≤ a + 2 by linarith) (u.highRegularity t)‖ ≤ R) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ‖u.repr t‖ ≤ R := by
  have hrepr := crossRepr_hi_ae (I := I) (M := M) u hT
  have hzero :
      (fun t => max (‖u.repr t‖ ^ 2 - R ^ 2) 0) =ᵐ[timeMeasure T]
        (fun _ => (0 : ℝ)) := by
    filter_upwards [hrepr, hball] with t htrepr htball
    rw [htrepr]
    have hsq :
        ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
            (show a + 1 ≤ a + 2 by linarith) (u.highRegularity t)‖ ^ 2 ≤ R ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hR).2 htball
    exact max_eq_right (sub_nonpos.mpr hsq)
  have hcont : ContinuousOn (fun t => max (‖u.repr t‖ ^ 2 - R ^ 2) 0)
      (Set.Icc (0 : ℝ) T) :=
    ((u.continuousOn_normSq_repr hT).sub continuousOn_const).sup continuousOn_const
  have hregular : Set.Icc (0 : ℝ) T ⊆
      closure (interior (Set.Icc (0 : ℝ) T)) := by
    rw [interior_Icc, closure_Ioo (ne_of_lt hT)]
  have heqOn : Set.EqOn (fun t => max (‖u.repr t‖ ^ 2 - R ^ 2) 0)
      (fun _ => (0 : ℝ)) (Set.Icc (0 : ℝ) T) :=
    MeasureTheory.Measure.eqOn_of_ae_eq hzero hcont continuousOn_const hregular
  intro t ht
  have hmax := heqOn ht
  have hsub : ‖u.repr t‖ ^ 2 - R ^ 2 ≤ 0 := by
    have hle := le_max_left (‖u.repr t‖ ^ 2 - R ^ 2) 0
    exact hle.trans_eq hmax
  exact (sq_le_sq₀ (norm_nonneg _) hR).1 (sub_nonpos.mp hsub)

omit [BoundarylessManifold I M] in
theorem duhamelRepr_ball
    (g₀ : SmoothRiemannianMetric I M) {T R : ℝ}
    (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2
      ((1 : ℕ) : ℝ)) T)
    (hR : 0 ≤ R)
    (hstate : ∀ᵐ t ∂(timeMeasure T),
      maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
          (0 : TensorHs (I := I) (M := M) g₀ 0 2
            (((1 : ℕ) : ℝ) + 2)) f t ∈
        lowerState (I := I) (M := M) g₀ 1 R) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖(duhamelCross (I := I) (M := M) g₀ 0 2
        ((1 : ℕ) : ℝ) hT 0 f).repr t‖ ≤ R := by
  apply crossRepr_ball (I := I) (M := M)
    (duhamelCross (I := I) (M := M) g₀ 0 2
      ((1 : ℕ) : ℝ) hT 0 f) hT hR
  filter_upwards [hstate] with t ht
  exact ht

omit [BoundarylessManifold I M] in
theorem duhamelRepr_memLp
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    {T : ℝ} (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    {R : ℝ} (hR : 0 ≤ R)
    (hball : ∀ᵐ t ∂(timeMeasure T),
      ‖tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show a + 1 ≤ a + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          a hT u₀ f t)‖ ≤ R) :
    MemLp
      (fun t => (duhamelCross (I := I) (M := M)
        g r s a hT u₀ f).repr t)
      2 (timeMeasure T) := by
  refine MemLp.of_bound
    (duhamelRepr_meas (I := I) (M := M)
      g r s a hT u₀ f) R ?_
  have hrepr := crossRepr_ball (I := I) (M := M)
    (duhamelCross (I := I) (M := M)
      g r s a hT u₀ f) hT hR hball
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
  exact hrepr t ht

def duhamelReprL2
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    {T : ℝ} (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    {R : ℝ} (hR : 0 ≤ R)
    (hball : ∀ᵐ t ∂(timeMeasure T),
      ‖tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show a + 1 ≤ a + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          a hT u₀ f t)‖ ≤ R) :
    timeL2 (TensorHs (I := I) (M := M) g r s (a + 1)) T :=
  (duhamelRepr_memLp (I := I) (M := M)
    g r s a hT u₀ f hR hball).toLp
      (fun t => (duhamelCross (I := I) (M := M)
        g r s a hT u₀ f).repr t)

omit [BoundarylessManifold I M] in
theorem duhamelReprL2_ae
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    {T : ℝ} (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    {R : ℝ} (hR : 0 ≤ R)
    (hball : ∀ᵐ t ∂(timeMeasure T),
      ‖tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show a + 1 ≤ a + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          a hT u₀ f t)‖ ≤ R) :
    duhamelReprL2 (I := I) (M := M)
        g r s a hT u₀ f hR hball =ᵐ[timeMeasure T]
      fun t => (duhamelCross (I := I) (M := M)
        g r s a hT u₀ f).repr t :=
  (duhamelRepr_memLp (I := I) (M := M)
    g r s a hT u₀ f hR hball).coeFn_toLp

omit [BoundarylessManifold I M] in
theorem duhamelReprL2_ae_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    {T : ℝ} (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    {R : ℝ} (hR : 0 ≤ R)
    (hball : ∀ᵐ t ∂(timeMeasure T),
      ‖tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show a + 1 ≤ a + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          a hT u₀ f t)‖ ≤ R) :
    ∀ᵐ t ∂(timeMeasure T),
      ‖duhamelReprL2 (I := I) (M := M)
        g r s a hT u₀ f hR hball t‖ ≤ R := by
  filter_upwards [
    duhamelReprL2_ae (I := I) (M := M)
      g r s a hT u₀ f hR hball,
    duhamelRepr_field_ae (I := I) (M := M)
      g r s a hT u₀ f,
    hball] with t hcoe hrepr ht
  rw [hcoe, hrepr]
  exact ht

end DifferentialGeometry.RicciFlow.IntrinsicSpectral

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {a T : ℝ}

def duhamelCross (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    {T : ℝ} (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    CrossScaleField (I := I) (M := M) g r s a T :=
  IntrinsicSpectral.duhamelCross (I := I) (M := M)
    g r s a hT u₀ f

omit [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M] in
theorem crossRepr_toFun
    (u : CrossScaleField (I := I) (M := M) g r s a T)
    (hT : 0 < T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a ≤ a + 1 by linarith) (u.repr t) = u.lowRegularity.toFun t :=
  IntrinsicSpectral.crossRepr_toFun (I := I) (M := M) u hT ht

omit [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M] in
theorem crossRepr_hi_ae
    (u : CrossScaleField (I := I) (M := M) g r s a T)
    (hT : 0 < T) :
    (fun t => u.repr t) =ᵐ[timeMeasure T]
      fun t => tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a + 1 ≤ a + 2 by linarith) (u.highRegularity t) :=
  IntrinsicSpectral.crossRepr_hi_ae (I := I) (M := M) u hT

omit [BoundarylessManifold I M] in
theorem duhamelRepr_toFun
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    {T : ℝ} (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a ≤ a + 1 by linarith)
        ((duhamelCross (I := I) (M := M) g r s a hT u₀ f).repr t) =
      (maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ f).toFun t := by
  simpa only [duhamelCross] using
    IntrinsicSpectral.duhamelRepr_toFun (I := I) (M := M)
      g r s a hT u₀ f ht

omit [BoundarylessManifold I M] in
theorem duhamelRepr_field_ae
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    {T : ℝ} (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    (fun t => (duhamelCross (I := I) (M := M)
        g r s a hT u₀ f).repr t) =ᵐ[timeMeasure T]
      fun t => tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a + 1 ≤ a + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ f t) := by
  simpa only [duhamelCross] using
    IntrinsicSpectral.duhamelRepr_field_ae (I := I) (M := M)
      g r s a hT u₀ f

omit [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M] in
theorem crossRepr_ball
    (u : CrossScaleField (I := I) (M := M) g r s a T)
    (hT : 0 < T) {R : ℝ} (hR : 0 ≤ R)
    (hball : ∀ᵐ t ∂(timeMeasure T),
      ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a + 1 ≤ a + 2 by linarith) (u.highRegularity t)‖ ≤ R) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ‖u.repr t‖ ≤ R :=
  IntrinsicSpectral.crossRepr_ball (I := I) (M := M) u hT hR hball

omit [BoundarylessManifold I M] in
theorem duhamelRepr_ball
    (g₀ : SmoothRiemannianMetric I M) {T R : ℝ}
    (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2
      ((1 : ℕ) : ℝ)) T)
    (hR : 0 ≤ R)
    (hstate : ∀ᵐ t ∂(timeMeasure T),
      maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
          (0 : TensorHs (I := I) (M := M) g₀ 0 2
            (((1 : ℕ) : ℝ) + 2)) f t ∈
        lowerState (I := I) (M := M) g₀ 1 R) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖(duhamelCross (I := I) (M := M) g₀ 0 2
        ((1 : ℕ) : ℝ) hT 0 f).repr t‖ ≤ R := by
  simpa only [duhamelCross] using
    IntrinsicSpectral.duhamelRepr_ball (I := I) (M := M)
      g₀ hT f hR hstate

end DifferentialGeometry.RicciFlow

end

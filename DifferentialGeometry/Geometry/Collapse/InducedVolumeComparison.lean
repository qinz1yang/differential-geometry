module

public import DifferentialGeometry.Geometry.Collapse.CurvatureScaleBalls
public import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovSectionalThree
public import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianHausdorffVolume
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Adapter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

theorem riemannianMetricComplete_iff_inducedEMetricSpace
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I M} :
    RiemannianMetricComplete (I := I) g ↔
      letI := inducedEMetricSpace g
      CompleteSpace M :=
  ⟨fun h => h.complete, fun h => ⟨h⟩⟩

theorem riemannianMetricComplete_iff_inducedMetricSpace
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T3Space M] [SigmaCompactSpace M] [ConnectedSpace M] {g : SmoothRiemannianMetric I M} :
    RiemannianMetricComplete (I := I) g ↔
      letI := inducedMetricSpace g
      CompleteSpace M :=
  ⟨fun h => h.complete, fun h => ⟨h⟩⟩

theorem riemannianMetricComplete_iff_completeSpace_of_edist
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I M}
    (hedist : ∀ a b : M, edist a b = riemannianEDistOf (I := I) g a b) :
    RiemannianMetricComplete (I := I) g ↔ CompleteSpace M := by
  have heq : (inducedEMetricSpace g).toPseudoEMetricSpace =
      (‹EMetricSpace M›).toPseudoEMetricSpace := by
    apply PseudoEMetricSpace.ext
    ext a b
    exact (hedist a b).symm
  rw [riemannianMetricComplete_iff_inducedEMetricSpace]
  exact (congrArg (@CompleteSpace M)
    (congrArg (fun m : PseudoEMetricSpace M => m.toUniformSpace) heq)).to_iff

theorem riemannianMetricComplete_iff_completeSpace
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I M}
    (hmetric : ∀ a b : M, riemannianEDistOf (I := I) g a b = ENNReal.ofReal (dist a b)) :
    RiemannianMetricComplete (I := I) g ↔ CompleteSpace M :=
  riemannianMetricComplete_iff_completeSpace_of_edist fun a b => by
    rw [hmetric, edist_dist]

end Adapter

section Consequences

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem isCompact_riemannianClosedBallOf {g : SmoothRiemannianMetric I M}
    (hg : RiemannianMetricComplete (I := I) g) (p : M) (r : ℝ) :
    IsCompact (riemannianClosedBallOf g p r) :=
  hg.closedEBall_isCompact p r

theorem inducedMetricSpace_properSpace_of_riemannianMetricComplete [T3Space M] [ConnectedSpace M]
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete (I := I) g) :
    letI := inducedMetricSpace g
    ProperSpace M := by
  let := inducedMetricSpace g
  refine ProperSpace.of_isCompact_closedBall_of_le 0 fun p r hr => ?_
  rw [inducedMetricSpace_closedBall g p hr]
  exact isCompact_riemannianClosedBallOf hg p r

theorem riemannianVolumeMeasure_riemannianClosedBallOf_lt_top {g : SmoothRiemannianMetric I M}
    (hg : RiemannianMetricComplete (I := I) g) (p : M) (r : ℝ) :
    Integral.Measure.riemannianVolumeMeasure I M g (riemannianClosedBallOf g p r) < ⊤ := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have := Integral.Measure.riemannianVolumeMeasure_isLocallyFiniteMeasure (I := I) g
  exact (isCompact_riemannianClosedBallOf hg p r).measure_lt_top

theorem ballVolume_lt_top_of_riemannianMetricComplete {g : SmoothRiemannianMetric I M}
    (hg : RiemannianMetricComplete (I := I) g) (p : M) (r : ℝ) :
    Geometry.Collapse.ballVolume g p r < ⊤ := by
  let : MeasurableSpace M := borel M
  have hsub : riemannianBallOf g p r ⊆ riemannianClosedBallOf g p r := fun q hq => by
    change riemannianEDistOf (I := I) g p q < ENNReal.ofReal r at hq
    exact hq.le
  exact (measure_mono hsub).trans_lt
    (riemannianVolumeMeasure_riemannianClosedBallOf_lt_top hg p r)

theorem ballVolume_lt_top_of_completeSpace
    {M' : Type*} [MetricSpace M'] [CompleteSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
    [SigmaCompactSpace M'] (g : SmoothRiemannianMetric I M')
    (hmetric : ∀ a b : M', riemannianEDistOf (I := I) g a b = ENNReal.ofReal (dist a b))
    (p : M') (r : ℝ) :
    Geometry.Collapse.ballVolume g p r < ⊤ :=
  ballVolume_lt_top_of_riemannianMetricComplete
    ((riemannianMetricComplete_iff_completeSpace hmetric).mpr ‹_›) p r

end Consequences

namespace Geometry.Collapse

open Geometry.Riemannian
open Geometry.Riemannian.VolumeComparison (modelVolume collapseBallVolume_eq_comparison
  localBishopGromov_cross_sectional_three localBishopGromov_cross_endpoint_sectional_three
  localBishopGromov_upper_sectional_three localBishopGromov_relative_ratios_sectional_three
  sectionalThree_volume_upper_at_modified_scale sectionalThree_volume_lower_at_modified_scale
  sectionalThree_scaled_volume_upper_at_modified_scale)

section CurvatureScale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem sectionalBoundedBelowAt_of_ofReal_le_curvatureRadius (g : SmoothRiemannianMetric I M)
    {p : M} {r : ℝ} (hr : 0 < r) (hR : ENNReal.ofReal r ≤ curvatureRadius g p) :
    ∀ q ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g q (-(r ^ 2)⁻¹) := by
  rcases hR.lt_or_eq with hlt | heq
  · exact fun q hq => sectionalBoundedBelowAt_of_lt_curvatureRadius g hlt hq
  · have hfin : curvatureRadius g p ≠ ⊤ := heq ▸ ENNReal.ofReal_ne_top
    have hreal : (curvatureRadius g p).toReal = r := by
      rw [← heq, ENNReal.toReal_ofReal hr.le]
    simpa only [hreal] using sectionalBoundedBelowAt_of_curvatureRadius_ne_top g hfin

end CurvatureScale

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

omit [I.Boundaryless] [ConnectedSpace M] in
private theorem inducedPackage_elim (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g) (hdim : Module.finrank ℝ E = 3) {P : Prop}
    (h : ∀ [NeZero (Module.finrank ℝ E)] [PseudoEMetricSpace M]
      [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
      [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [CompleteSpace M],
      IsMetricNorm (I := I) g → P) : P := by
  have : T3Space M := by
    let := Manifold.metrizableSpace I M
    infer_instance
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  let := inducedEMetricSpace g
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : IsRiemannianManifold I M := inducedEMetricSpace_isRiemannianManifold g
  have : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle (g.toContinuousRiemannianMetric)
  have : CompleteSpace M := riemannianMetricComplete_iff_inducedEMetricSpace.mp hg
  exact h (isMetricNorm_of_smoothRiemannianMetric g)

theorem ballVolume_cross_of_sectional_three (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g) (hdim : Module.finrank ℝ E = 3) (p : M)
    {κ s R R₀ : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hsR : s ≤ R) (hRR₀ : R < R₀)
    (hsec : ∀ q ∈ riemannianBallOf g p R₀, SectionalBoundedBelowAt g q (-κ)) :
    ballVolume g p R * ENNReal.ofReal (modelVolume (-κ) 3 s) ≤
      ENNReal.ofReal (modelVolume (-κ) 3 R) * ballVolume g p s := by
  refine inducedPackage_elim g hg hdim fun hEnorm => ?_
  rw [collapseBallVolume_eq_comparison g hEnorm, collapseBallVolume_eq_comparison g hEnorm]
  exact localBishopGromov_cross_sectional_three g hEnorm hdim p hκ hs hsR hRR₀ hsec

theorem ballVolume_cross_endpoint_of_sectional_three (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g) (hdim : Module.finrank ℝ E = 3) (p : M)
    {κ s R : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hsR : s ≤ R)
    (hsec : ∀ q ∈ riemannianBallOf g p R, SectionalBoundedBelowAt g q (-κ)) :
    ballVolume g p R * ENNReal.ofReal (modelVolume (-κ) 3 s) ≤
      ENNReal.ofReal (modelVolume (-κ) 3 R) * ballVolume g p s := by
  refine inducedPackage_elim g hg hdim fun hEnorm => ?_
  rw [collapseBallVolume_eq_comparison g hEnorm, collapseBallVolume_eq_comparison g hEnorm]
  exact localBishopGromov_cross_endpoint_sectional_three g hEnorm hdim p hκ hs hsR hsec

theorem ballVolume_le_modelVolume_of_sectional_three (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g) (hdim : Module.finrank ℝ E = 3) (p : M)
    {κ R : ℝ} (hκ : 0 ≤ κ) (hR : 0 < R)
    (hsec : ∀ q ∈ riemannianBallOf g p R, SectionalBoundedBelowAt g q (-κ)) :
    ballVolume g p R ≤ ENNReal.ofReal (modelVolume (-κ) 3 R) := by
  refine inducedPackage_elim g hg hdim fun hEnorm => ?_
  rw [collapseBallVolume_eq_comparison g hEnorm]
  exact localBishopGromov_upper_sectional_three g hEnorm hdim p hκ hR hsec

theorem ballVolume_relative_ratios_of_sectional_three (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g) (hdim : Module.finrank ℝ E = 3) (p : M)
    {κ s R : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hsR : s ≤ R)
    (hsec : ∀ q ∈ riemannianBallOf g p R, SectionalBoundedBelowAt g q (-κ)) :
    0 < (ballVolume g p s).toReal ∧ 0 < (ballVolume g p R).toReal ∧
      ballVolume g p s < ⊤ ∧ ballVolume g p R < ⊤ ∧
      (ballVolume g p R).toReal / (ballVolume g p s).toReal ≤
        modelVolume (-κ) 3 R / modelVolume (-κ) 3 s ∧
      modelVolume (-κ) 3 s / modelVolume (-κ) 3 R ≤
        (ballVolume g p s).toReal / (ballVolume g p R).toReal := by
  refine inducedPackage_elim g hg hdim fun hEnorm => ?_
  rw [collapseBallVolume_eq_comparison g hEnorm, collapseBallVolume_eq_comparison g hEnorm]
  exact localBishopGromov_relative_ratios_sectional_three g hEnorm hdim p hκ hs hsR hsec

theorem ballVolume_twice_scale_le_of_attained (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g) (hdim : Module.finrank ℝ E = 3) (p : M)
    {w r ρ : ℝ} (hw : 0 < w) (hr : 0 < r) (hρ : 0 < ρ) (hrρ : r ≤ 2 * ρ)
    (hvol : ballVolume g p r = ENNReal.ofReal (w * r ^ 3))
    (hsec : ∀ q ∈ riemannianBallOf g p (2 * ρ),
      SectionalBoundedBelowAt g q (-((2 * ρ) ^ 2)⁻¹)) :
    (ballVolume g p (2 * ρ)).toReal / (2 * ρ) ^ 3 ≤
      (3 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) * w :=
  inducedPackage_elim g hg hdim fun hEnorm =>
    sectionalThree_volume_upper_at_modified_scale g hEnorm hdim p hw hr hρ hrρ hvol hsec

theorem ballVolume_rescaled_two_le_of_attained (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g) (hdim : Module.finrank ℝ E = 3) (p : M)
    {w r ρ : ℝ} (hw : 0 < w) (hr : 0 < r) (hρ : 0 < ρ) (hrρ : r ≤ 2 * ρ)
    (hvol : ballVolume g p r = ENNReal.ofReal (w * r ^ 3))
    (hsec : ∀ q ∈ riemannianBallOf g p (2 * ρ),
      SectionalBoundedBelowAt g q (-((2 * ρ) ^ 2)⁻¹)) :
    (ballVolume (scaleMetric (ρ ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos hρ)) g) p 2).toReal ≤
      8 * (3 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) * w :=
  inducedPackage_elim g hg hdim fun hEnorm =>
    sectionalThree_scaled_volume_upper_at_modified_scale g hEnorm hdim p hw hr hρ hrρ hvol hsec

theorem ballVolume_scale_lower_of_attained (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g) (hdim : Module.finrank ℝ E = 3) (p : M)
    {w u ρ : ℝ} (hw : 0 < w) (hu : 0 < u) (hρ : 0 < ρ) (hρu : ρ ≤ 2 * u)
    (hvol : ballVolume g p u = ENNReal.ofReal (w * u ^ 3))
    (hsec : ∀ q ∈ riemannianBallOf g p u, SectionalBoundedBelowAt g q (-(u ^ 2)⁻¹)) :
    0 < w / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ∧
      w / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤ (ballVolume g p ρ).toReal / ρ ^ 3 :=
  inducedPackage_elim g hg hdim fun hEnorm =>
    sectionalThree_volume_lower_at_modified_scale g hEnorm hdim p hw hu hρ hρu hvol hsec

theorem ballVolume_div_cube_le_of_le_curvatureRadius (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g) (hdim : Module.finrank ℝ E = 3) (p : M)
    {R : ℝ} (hR : 0 < R) (hRp : ENNReal.ofReal R ≤ curvatureRadius g p) :
    (ballVolume g p R).toReal / R ^ 3 ≤ 4 * Real.pi * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2 := by
  have hupper := ballVolume_le_modelVolume_of_sectional_three g hg hdim p
    (inv_nonneg.mpr (sq_nonneg R)) hR
    (sectionalBoundedBelowAt_of_ofReal_le_curvatureRadius g hR hRp)
  rw [VolumeComparison.sectionalThree_model_at_inverse_radius hR,
    VolumeComparison.sectionalThree_model_hyperbolic_integral, euclideanUnitBallVolume_three_eq]
    at hupper
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hupper
  rw [ENNReal.toReal_ofReal (by
    have := VolumeComparison.sectionalThree_hyperbolic_integral_pos
    positivity)] at hreal
  rw [div_le_iff₀ (pow_pos hR 3)]
  linarith only [hreal]

theorem ballVolume_twice_scale_le_of_le_curvatureRadius (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g) (hdim : Module.finrank ℝ E = 3) (p : M)
    {w r ρ : ℝ} (hw : 0 < w) (hr : 0 < r) (hρ : 0 < ρ) (hrρ : r ≤ 2 * ρ)
    (hvol : ballVolume g p r = ENNReal.ofReal (w * r ^ 3))
    (hRp : ENNReal.ofReal (2 * ρ) ≤ curvatureRadius g p) :
    (ballVolume g p (2 * ρ)).toReal / (2 * ρ) ^ 3 ≤
      (3 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) * w :=
  ballVolume_twice_scale_le_of_attained g hg hdim p hw hr hρ hrρ hvol
    (sectionalBoundedBelowAt_of_ofReal_le_curvatureRadius g (by positivity) hRp)

theorem ballVolume_scale_lower_of_le_curvatureRadius (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g) (hdim : Module.finrank ℝ E = 3) (p : M)
    {w u ρ : ℝ} (hw : 0 < w) (hu : 0 < u) (hρ : 0 < ρ) (hρu : ρ ≤ 2 * u)
    (hvol : ballVolume g p u = ENNReal.ofReal (w * u ^ 3))
    (hRp : ENNReal.ofReal u ≤ curvatureRadius g p) :
    0 < w / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ∧
      w / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤ (ballVolume g p ρ).toReal / ρ ^ 3 :=
  ballVolume_scale_lower_of_attained g hg hdim p hw hu hρ hρu hvol
    (sectionalBoundedBelowAt_of_ofReal_le_curvatureRadius g hu hRp)

end Comparison

section Hausdorff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T3Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem normalizedHausdorffMeasure_ball_eq_ballVolume (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 3) (p : M) (r : ℝ) :
    letI := inducedMetricSpace g
    letI : MeasurableSpace M := borel M
    haveI : BorelSpace M := ⟨rfl⟩
    normalizedHausdorffMeasure 3 (Metric.ball p r) = ballVolume g p r := by
  let := inducedMetricSpace g
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  rw [inducedMetricSpace_ball g p r]
  exact congrArg (fun μ : Measure M => μ (riemannianBallOf g p r))
    (Metric.lengthMetric_normalizedHausdorffMeasure_three_eq_riemannianVolumeMeasure g hdim)

theorem firstVolumeScale_eq_firstPositiveCrossing_normalizedHausdorffMeasure
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3) (p : M) (w : ℝ) :
    letI := inducedMetricSpace g
    letI : MeasurableSpace M := borel M
    haveI : BorelSpace M := ⟨rfl⟩
    firstVolumeScale g p w = Real.firstPositiveCrossing
      (fun r => (normalizedHausdorffMeasure 3 (Metric.ball p r)).toReal) (fun r => w * r ^ 3) := by
  let := inducedMetricSpace g
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  simp only [normalizedHausdorffMeasure_ball_eq_ballVolume g hdim p]
  rfl

theorem firstVolumeScale_spec_normalizedHausdorffMeasure [I.Boundaryless] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3) (p : M) {w : ℝ}
    (hw : 0 < w) (hwc : w < 4 * Real.pi / 3) :
    letI := inducedMetricSpace g
    letI : MeasurableSpace M := borel M
    haveI : BorelSpace M := ⟨rfl⟩
    0 < firstVolumeScale g p w ∧
      normalizedHausdorffMeasure 3 (Metric.ball p (firstVolumeScale g p w)) =
        ENNReal.ofReal (w * firstVolumeScale g p w ^ 3) ∧
      ∀ r : ℝ, 0 < r → r < firstVolumeScale g p w →
        ENNReal.ofReal (w * r ^ 3) < normalizedHausdorffMeasure 3 (Metric.ball p r) := by
  let := inducedMetricSpace g
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨hpos, -, hbefore⟩ := firstVolumeScale_spec g hdim p hw hwc
  simp only [normalizedHausdorffMeasure_ball_eq_ballVolume g hdim p]
  refine ⟨hpos, ballVolume_firstVolumeScale g hdim p hw hwc, fun r hr hrr => ?_⟩
  rw [ENNReal.ofReal_lt_iff_lt_toReal (mul_pos hw (pow_pos hr 3)).le (ballVolume_ne_top g p r)]
  exact hbefore r hr hrr

end Hausdorff

end Geometry.Collapse

end DifferentialGeometry

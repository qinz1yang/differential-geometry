module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Covering
public import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovSectionalThree
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Balls
public import DifferentialGeometry.Geometry.Metric.LocalAllOrdersScaled
public import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization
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
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

section Instances

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

open DifferentialGeometry.Geometry.Curvature.CurvatureRadius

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
      DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g → P) : P := by
  have : T3Space M := by
    let := Manifold.metrizableSpace I M
    infer_instance
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  let := inducedEMetricSpace g
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : IsRiemannianManifold I M := inferInstance
  have : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle (g.toContinuousRiemannianMetric)
  have : CompleteSpace M := riemannianMetricComplete_iff_inducedEMetricSpace.mp hg
  exact h (isMetricNorm_of_smoothRiemannianMetric g)

theorem ballVolume_cross_endpoint_of_sectional_three (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g) (hdim : Module.finrank ℝ E = 3) (p : M)
    {κ s R : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hsR : s ≤ R)
    (hsec : ∀ q ∈ riemannianBallOf g p R, SectionalBoundedBelowAt g q (-κ)) :
    DifferentialGeometry.Geometry.Measure.ballVolume g p R * ENNReal.ofReal (Volume.Model.modelVolume (-κ) 3 s) ≤
      ENNReal.ofReal (Volume.Model.modelVolume (-κ) 3 R) * DifferentialGeometry.Geometry.Measure.ballVolume g p s := by
  refine inducedPackage_elim g hg hdim fun hEnorm => ?_
  rw [collapseBallVolume_eq_comparison g hEnorm, collapseBallVolume_eq_comparison g hEnorm]
  exact localBishopGromov_cross_endpoint_sectional_three g hEnorm hdim p hκ hs hsR hsec

theorem ballVolume_div_cube_le_of_le_curvatureRadius (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g) (hdim : Module.finrank ℝ E = 3) (p : M)
    {R : ℝ} (hR : 0 < R) (hRp : ENNReal.ofReal R ≤ curvatureRadius g p) :
    (DifferentialGeometry.Geometry.Measure.ballVolume g p R).toReal / R ^ 3 ≤ 4 * Real.pi * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2 := by
  have hupper : DifferentialGeometry.Geometry.Measure.ballVolume g p R ≤ ENNReal.ofReal (Volume.Model.modelVolume (-(R ^ 2)⁻¹) 3 R) := by
    refine inducedPackage_elim g hg hdim fun hEnorm => ?_
    rw [collapseBallVolume_eq_comparison g hEnorm]
    exact localBishopGromov_upper_sectional_three g hEnorm hdim p
      (inv_nonneg.mpr (sq_nonneg R)) hR
      (sectionalBoundedBelowAt_of_ofReal_le_curvatureRadius g hR hRp)
  have hvol : Volume.Model.euclideanUnitBallVolume 3 = 4 * Real.pi / 3 := by
    rw [← Volume.Model.euclidean_volume_unitBall 3 (by norm_num), EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [sectionalThree_model_at_inverse_radius hR,
    sectionalThree_model_hyperbolic_integral, hvol] at hupper
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hupper
  rw [ENNReal.toReal_ofReal (by
    have := sectionalThree_hyperbolic_integral_pos
    positivity)] at hreal
  rw [div_le_iff₀ (pow_pos hR 3)]
  linarith only [hreal]

theorem ballVolume_rescaled_two_le_of_attained (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g) (hdim : Module.finrank ℝ E = 3) (p : M)
    {w r ρ : ℝ} (hw : 0 < w) (hr : 0 < r) (hρ : 0 < ρ) (hrρ : r ≤ 2 * ρ)
    (hvol : DifferentialGeometry.Geometry.Measure.ballVolume g p r = ENNReal.ofReal (w * r ^ 3))
    (hsec : ∀ q ∈ riemannianBallOf g p (2 * ρ),
      SectionalBoundedBelowAt g q (-((2 * ρ) ^ 2)⁻¹)) :
    (DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric (ρ ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos hρ)) g) p 2).toReal ≤
      8 * (3 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) * w :=
  inducedPackage_elim g hg hdim fun hEnorm =>
    sectionalThree_scaled_volume_upper_at_modified_scale g hEnorm hdim p hw hr hρ hrρ hvol hsec

end Instances

end DifferentialGeometry.Geometry.Comparison.Volume

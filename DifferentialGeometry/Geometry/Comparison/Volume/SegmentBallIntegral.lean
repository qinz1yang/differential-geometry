module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Exponential
public import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.Basic
import all Mathlib.Analysis.Normed.Group.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Bundle Manifold MeasureTheory

namespace DifferentialGeometry.Geometry.Comparison.Volume

open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

local instance instMeasurableSpaceSegmentBallIntegral : MeasurableSpace E := borel E
local instance instBorelSpaceSegmentBallIntegral : BorelSpace E := ⟨rfl⟩
local instance instMeasurableSpaceSegmentBallIntegral2 : MeasurableSpace M := borel M
local instance instBorelSpaceSegmentBallIntegral2 : BorelSpace M := ⟨rfl⟩

omit [T2Space (TangentBundle I M)] in
private theorem segmentBall_image_sub
    [ConnectedSpace M] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x : M) {R : ℝ} (hR : 0 < R) :
    (fun v : E => expMapIntrinsic (I := I) g hEnorm x
      (show TangentSpace I x from v)) ''
        (Segment.Domain.SegmentInt (I := I) g hEnorm x ∩ Segment.Domain.gBall (I := I) g x R) ⊆
      {y : M | riemannianEDist I x y < ENNReal.ofReal R} := by
  intro y hy
  rcases hy with ⟨v, hv, rfl⟩
  have hvD : v ∈ Segment.Domain.SegmentDom (I := I) g hEnorm x :=
    Segment.Domain.segmentInt_subset (I := I) g hEnorm x hv.1
  have hfin : riemannianEDist I x
      (expMapIntrinsic (I := I) g hEnorm x
        (show TangentSpace I x from v)) ≠ ⊤ :=
    Exponential.riemannianEDist_ne_top (I := I) x _
  change riemannianEDist I x
      (expMapIntrinsic (I := I) g hEnorm x
        (show TangentSpace I x from v)) < ENNReal.ofReal R
  rw [← ENNReal.ofReal_toReal hfin, ← (Segment.Domain.mem_segmentDom (I := I)).mp hvD]
  exact (ENNReal.ofReal_lt_ofReal_iff hR).2 hv.2

private theorem segmentBall_int_eq
    [ConnectedSpace M] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x : M) {R : ℝ} (hR : 0 < R) (f : M → ℝ) :
    (∫ y in {z : M | riemannianEDist I x z < ENNReal.ofReal R},
        f y ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫ y in
        (fun v : E => expMapIntrinsic (I := I) g hEnorm x
          (show TangentSpace I x from v)) ''
            (Segment.Domain.SegmentInt (I := I) g hEnorm x ∩ Segment.Domain.gBall (I := I) g x R),
        f y ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  apply setIntegral_congr_set
  refine ae_eq_set.2 ⟨Segment.Polar.segmentBall_complement_volume_zero (I := I) g hEnorm x hR, ?_⟩
  rw [sdiff_eq_empty.mpr (segmentBall_image_sub (I := I) g hEnorm x hR),
    measure_empty]

theorem integral_eq_segmentBall_image
    [ConnectedSpace M] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x : M) {R : ℝ} (hR : 0 < R) (f : M → ℝ)
    (hf : Function.support f ⊆
      {y : M | riemannianEDist I x y < ENNReal.ofReal R}) :
    (∫ y, f y ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫ y in
        (fun v : E => expMapIntrinsic (I := I) g hEnorm x
          (show TangentSpace I x from v)) ''
            (Segment.Domain.SegmentInt (I := I) g hEnorm x ∩ Segment.Domain.gBall (I := I) g x R),
        f y ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  rw [← setIntegral_univ]
  calc
    _ = ∫ y in {z : M | riemannianEDist I x z < ENNReal.ofReal R},
        f y ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
        (subset_univ _) fun y hy => by
          by_contra hfy
          exact hy.2 (hf (Function.mem_support.mpr hfy))
    _ = _ := segmentBall_int_eq (I := I) g hEnorm x hR f

theorem ball_integral_eq_segment_polar
    [ConnectedSpace M] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x : M) {R : ℝ} (hR : 0 < R) (f : M → ℝ)
    (hf : IntegrableOn f
      {y : M | riemannianEDist I x y < ENNReal.ofReal R}
      (riemannianVolumeMeasure (I := I) (M := M) g)) :
    (∫ y in {z : M | riemannianEDist I x z < ENNReal.ofReal R},
        f y ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫ u : Metric.sphere (0 : E) 1,
        ∫ r : Ioi (0 : ℝ),
          (Segment.Domain.SegmentInt (I := I) g hEnorm x ∩ Segment.Domain.gBall (I := I) g x R).indicator
            (fun v : E => Segment.Polar.expJacobianDensity (I := I) g hEnorm x v *
              f (expMapIntrinsic (I := I) g hEnorm x
                (show TangentSpace I x from v)))
            (r.1 • u.1)
          ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1))
        ∂(Analysis.Integration.Measure.Chart.modelHaar (E := E)).toSphere := by
  rw [segmentBall_int_eq (I := I) g hEnorm x hR f]
  simpa only [smul_eq_mul] using
    integral_image_segmentInt_inter_gBall_eq_polar (I := I) g hEnorm x R f
      (hf.mono_set (segmentBall_image_sub (I := I) g hEnorm x hR))

end DifferentialGeometry.Geometry.Comparison.Volume

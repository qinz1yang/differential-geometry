module

public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Integration
public import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.Interior
public import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.Area

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Bundle Manifold MeasureTheory
open scoped Topology Manifold ENNReal

namespace DifferentialGeometry.Analysis.Integration.Measure.Riemannian

open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Analysis.Integration.Measure.Chart

private local instance {E : Type*} [NormedAddCommGroup E] :
    MeasurableSpace E := borel E

private local instance {E : Type*} [NormedAddCommGroup E] :
    BorelSpace E := ⟨rfl⟩

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M]
  [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M]
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

local instance Exponential.instMeasurableSpace_differentialGeometry_1 : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space (TangentBundle I M)] in
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem map_expMapIntrinsic_withDensity_expJacobianDensity
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x : M) {K : Set E} (hK : MeasurableSet K)
    (hinj : Set.InjOn
      (fun v : E => expMapIntrinsic (I := I) g hEnorm x
        (show TangentSpace I x from v)) K) :
    Measure.map
        (fun v : E => expMapIntrinsic (I := I) g hEnorm x
          (show TangentSpace I x from v))
        ((modelHaar (E := E)).restrict K |>.withDensity
          (fun v => ENNReal.ofReal
            (DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.expJacobianDensity (I := I) g hEnorm x v))) =
      (riemannianVolumeMeasure (I := I) (M := M) g).restrict
        ((fun v : E => expMapIntrinsic (I := I) g hEnorm x
          (show TangentSpace I x from v)) '' K) := by
  simpa only [← DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.expJacobianDensity_eq_paramDensity g hEnorm x] using
    Analysis.Measure.Parametric.map_withDensity_paramDensity (I := I) g isOpen_univ hK (subset_univ _)
      ((DifferentialGeometry.Geometry.Exponential.Intrinsic.intrinsicFiber_smooth (I := I) g hEnorm x).of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).contMDiffOn hinj

omit [T2Space (TangentBundle I M)] in
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem lintegral_image_expMapIntrinsic
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x : M) {K : Set E} (hK : MeasurableSet K)
    (hinj : Set.InjOn
      (fun v : E => expMapIntrinsic (I := I) g hEnorm x
        (show TangentSpace I x from v)) K)
    (f : M → ℝ≥0∞) (hf : AEMeasurable f
      ((riemannianVolumeMeasure (I := I) (M := M) g).restrict
        ((fun v : E => expMapIntrinsic (I := I) g hEnorm x
          (show TangentSpace I x from v)) '' K))) :
    (∫⁻ y in
        (fun v : E => expMapIntrinsic (I := I) g hEnorm x
          (show TangentSpace I x from v)) '' K,
        f y ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫⁻ v in K,
        f (expMapIntrinsic (I := I) g hEnorm x
          (show TangentSpace I x from v)) *
          ENNReal.ofReal (DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.expJacobianDensity (I := I) g hEnorm x v)
        ∂(modelHaar (E := E)) := by
  simpa only [← DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.expJacobianDensity_eq_paramDensity g hEnorm x, mul_comm] using
    Analysis.Measure.Parametric.lintegral_image_eq_lintegral_paramDensity_mul (I := I) g isOpen_univ hK (subset_univ _)
      ((DifferentialGeometry.Geometry.Exponential.Intrinsic.intrinsicFiber_smooth (I := I) g hEnorm x).of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).contMDiffOn hinj f hf

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [T2Space (TangentBundle I M)] in
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem integrableOn_image_expMapIntrinsic_iff
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x : M) {K : Set E} (hK : MeasurableSet K)
    (hinj : Set.InjOn
      (fun v : E => expMapIntrinsic (I := I) g hEnorm x
        (show TangentSpace I x from v)) K)
    (f : M → F)
    (hf : AEStronglyMeasurable f
      ((riemannianVolumeMeasure (I := I) (M := M) g).restrict
        ((fun v : E => expMapIntrinsic (I := I) g hEnorm x
          (show TangentSpace I x from v)) '' K))) :
    IntegrableOn f
      ((fun v : E => expMapIntrinsic (I := I) g hEnorm x
        (show TangentSpace I x from v)) '' K)
      (riemannianVolumeMeasure (I := I) (M := M) g) ↔
    IntegrableOn
      (fun v : E => DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.expJacobianDensity (I := I) g hEnorm x v •
        f (expMapIntrinsic (I := I) g hEnorm x
          (show TangentSpace I x from v)))
      K (modelHaar (E := E)) := by
  simpa only [← DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.expJacobianDensity_eq_paramDensity g hEnorm x] using
    Analysis.Measure.Parametric.integrableOn_image_iff_paramDensity_smul (I := I) g isOpen_univ hK (subset_univ _)
      ((DifferentialGeometry.Geometry.Exponential.Intrinsic.intrinsicFiber_smooth (I := I) g hEnorm x).of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).contMDiffOn hinj f hf

omit [T2Space (TangentBundle I M)] in
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem integral_image_expMapIntrinsic
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x : M) {K : Set E} (hK : MeasurableSet K)
    (hinj : Set.InjOn
      (fun v : E => expMapIntrinsic (I := I) g hEnorm x
        (show TangentSpace I x from v)) K)
    (f : M → F)
    (hf : AEStronglyMeasurable f
      ((riemannianVolumeMeasure (I := I) (M := M) g).restrict
        ((fun v : E => expMapIntrinsic (I := I) g hEnorm x
          (show TangentSpace I x from v)) '' K))) :
    (∫ y in
        (fun v : E => expMapIntrinsic (I := I) g hEnorm x
          (show TangentSpace I x from v)) '' K,
        f y ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫ v in K,
        DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.expJacobianDensity (I := I) g hEnorm x v •
          f (expMapIntrinsic (I := I) g hEnorm x
            (show TangentSpace I x from v))
        ∂(modelHaar (E := E)) := by
  simpa only [← DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.expJacobianDensity_eq_paramDensity g hEnorm x] using
    Analysis.Measure.Parametric.integral_image_eq_integral_paramDensity_smul (I := I) g isOpen_univ hK (subset_univ _)
      ((DifferentialGeometry.Geometry.Exponential.Intrinsic.intrinsicFiber_smooth (I := I) g hEnorm x).of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).contMDiffOn hinj f hf

omit [T2Space (TangentBundle I M)] in
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
private theorem integrableOn_expJacobianDensity_smul
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x : M) {K : Set E} (hK : MeasurableSet K)
    (hinj : Set.InjOn
      (fun v : E => expMapIntrinsic (I := I) g hEnorm x
        (show TangentSpace I x from v)) K)
    (f : M → F)
    (hf : IntegrableOn f
      ((fun v : E => expMapIntrinsic (I := I) g hEnorm x
        (show TangentSpace I x from v)) '' K)
      (riemannianVolumeMeasure (I := I) (M := M) g)) :
    IntegrableOn
      (fun v : E => DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.expJacobianDensity (I := I) g hEnorm x v •
        f (expMapIntrinsic (I := I) g hEnorm x
          (show TangentSpace I x from v)))
      K (modelHaar (E := E)) :=
  (integrableOn_image_expMapIntrinsic_iff g hEnorm x hK hinj f hf.aestronglyMeasurable).mp hf

end General

section Interior

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

local instance instMeasurableSpaceExponential : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem lintegral_image_segmentInt
    [ConnectedSpace M] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x : M) (f : M → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y in
        (fun v : E => expMapIntrinsic (I := I) g hEnorm x
          (show TangentSpace I x from v)) ''
            (show Set E from DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.SegmentInt (I := I) g (show _ from hEnorm) x),
        f y ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫⁻ v in (show Set E from DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.SegmentInt (I := I) g (show _ from hEnorm) x),
        f (expMapIntrinsic (I := I) g hEnorm x
          (show TangentSpace I x from v)) *
          ENNReal.ofReal (DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.expJacobianDensity (I := I) g hEnorm x v)
        ∂(modelHaar (E := E)) := by
  exact lintegral_image_expMapIntrinsic (I := I) g hEnorm x
    (DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.measurableSet_segmentInt (I := I) g (show _ from hEnorm) x)
    (DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.exp_inj_segmentInt (I := I) g (show _ from hEnorm) x) f hf.aemeasurable

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem integral_image_segmentInt
    [ConnectedSpace M] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x : M) (f : M → F)
    (hf : AEStronglyMeasurable f
      ((riemannianVolumeMeasure (I := I) (M := M) g).restrict
        ((fun v : E => expMapIntrinsic (I := I) g hEnorm x
          (show TangentSpace I x from v)) ''
            (show Set E from DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.SegmentInt (I := I) g (show _ from hEnorm) x)))) :
    (∫ y in
        (fun v : E => expMapIntrinsic (I := I) g hEnorm x
          (show TangentSpace I x from v)) ''
            (show Set E from DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.SegmentInt (I := I) g (show _ from hEnorm) x),
        f y ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫ v in (show Set E from DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.SegmentInt (I := I) g (show _ from hEnorm) x),
        DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.expJacobianDensity (I := I) g hEnorm x v •
          f (expMapIntrinsic (I := I) g hEnorm x
            (show TangentSpace I x from v))
        ∂(modelHaar (E := E)) := by
  exact integral_image_expMapIntrinsic (I := I) g hEnorm x
    (DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.measurableSet_segmentInt (I := I) g (show _ from hEnorm) x)
    (DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.exp_inj_segmentInt (I := I) g (show _ from hEnorm) x) f hf

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem integral_image_segmentInt_eq_polar
    [ConnectedSpace M] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x : M) (f : M → F)
    (hf : IntegrableOn f
      ((fun v : E => expMapIntrinsic (I := I) g hEnorm x
        (show TangentSpace I x from v)) ''
          (show Set E from DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.SegmentInt (I := I) g (show _ from hEnorm) x))
      (riemannianVolumeMeasure (I := I) (M := M) g)) :
    (∫ y in
        (fun v : E => expMapIntrinsic (I := I) g hEnorm x
          (show TangentSpace I x from v)) ''
            (show Set E from DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.SegmentInt (I := I) g (show _ from hEnorm) x),
        f y ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫ u : Metric.sphere (0 : E) 1,
        ∫ r : Ioi (0 : ℝ),
          (show Set E from DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.SegmentInt (I := I) g (show _ from hEnorm) x).indicator
            (fun v : E => DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.expJacobianDensity (I := I) g hEnorm x v •
              f (expMapIntrinsic (I := I) g hEnorm x
                (show TangentSpace I x from v)))
            (r.1 • u.1)
          ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1))
        ∂(modelHaar (E := E)).toSphere := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E)))
  let F : E → M := fun v =>
    expMapIntrinsic (I := I) g hEnorm x
      (show TangentSpace I x from v)
  let D : E → ℝ := fun v => DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.expJacobianDensity (I := I) g hEnorm x v
  let K : Set E := show Set E from DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.SegmentInt (I := I) g (show _ from hEnorm) x
  have hK : MeasurableSet K :=
    DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.measurableSet_segmentInt (I := I) g (show _ from hEnorm) x
  have hsource : IntegrableOn (fun v => D v • f (F v)) K
      (modelHaar (E := E)) := by
    simpa only [D, F, K] using
      integrableOn_expJacobianDensity_smul (I := I) g hEnorm x hK
        (DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.exp_inj_segmentInt (I := I) g (show _ from hEnorm) x) f hf
  rw [integral_image_segmentInt (I := I) g hEnorm x f hf.aestronglyMeasurable]
  change (∫ v in K, D v • f (F v) ∂(modelHaar (E := E))) = _
  exact MeasureTheory.setIntegral_polar (modelHaar (E := E)) K hK
    (fun v => D v • f (F v)) hsource

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem integral_image_segmentInt_inter_gBall_eq_polar
    [ConnectedSpace M] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x : M) (R : ℝ) (f : M → F)
    (hf : IntegrableOn f
      ((fun v : E => expMapIntrinsic (I := I) g hEnorm x
        (show TangentSpace I x from v)) ''
          (DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.SegmentInt (I := I) g (show _ from hEnorm) x ∩ DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.gBall (I := I) g x R))
      (riemannianVolumeMeasure (I := I) (M := M) g)) :
    (∫ y in
        (fun v : E => expMapIntrinsic (I := I) g hEnorm x
          (show TangentSpace I x from v)) ''
            (DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.SegmentInt (I := I) g (show _ from hEnorm) x ∩ DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.gBall (I := I) g x R),
        f y ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫ u : Metric.sphere (0 : E) 1,
        ∫ r : Ioi (0 : ℝ),
          (DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.SegmentInt (I := I) g (show _ from hEnorm) x ∩ DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.gBall (I := I) g x R).indicator
            (fun v : E => DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.expJacobianDensity (I := I) g hEnorm x v •
              f (expMapIntrinsic (I := I) g hEnorm x
                (show TangentSpace I x from v)))
            (r.1 • u.1)
          ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1))
        ∂(modelHaar (E := E)).toSphere := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E)))
  let F : E → M := fun v =>
    expMapIntrinsic (I := I) g hEnorm x
      (show TangentSpace I x from v)
  let D : E → ℝ := fun v => DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.expJacobianDensity (I := I) g hEnorm x v
  let K : Set E :=
    DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.SegmentInt (I := I) g (show _ from hEnorm) x ∩ DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.gBall (I := I) g x R
  have hK : MeasurableSet K :=
    (DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.measurableSet_segmentInt (I := I) g (show _ from hEnorm) x).inter
      (DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.measurableSet_gBall (I := I) g x R)
  have hinj : Set.InjOn F K :=
    (DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.exp_inj_segmentInt (I := I) g (show _ from hEnorm) x).mono inter_subset_left
  have hsource : IntegrableOn (fun v => D v • f (F v)) K
      (modelHaar (E := E)) := by
    simpa only [D, F, K] using
      integrableOn_expJacobianDensity_smul (I := I) g hEnorm x hK hinj f hf
  rw [integral_image_expMapIntrinsic (I := I) g hEnorm x hK hinj f
    hf.aestronglyMeasurable]
  change (∫ v in K, D v • f (F v) ∂(modelHaar (E := E))) = _
  exact MeasureTheory.setIntegral_polar (modelHaar (E := E)) K hK
    (fun v => D v • f (F v)) hsource

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem lintegral_image_segmentInt_eq_polar
    [ConnectedSpace M] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x : M) (f : M → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y in
        (fun v : E => expMapIntrinsic (I := I) g hEnorm x
          (show TangentSpace I x from v)) ''
            (show Set E from DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.SegmentInt (I := I) g (show _ from hEnorm) x),
        f y ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫⁻ u : Metric.sphere (0 : E) 1,
        ∫⁻ r : Ioi (0 : ℝ),
          (show Set E from DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.SegmentInt (I := I) g (show _ from hEnorm) x).indicator
            (fun v : E =>
              f (expMapIntrinsic (I := I) g hEnorm x
                (show TangentSpace I x from v)) *
                ENNReal.ofReal (DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.expJacobianDensity (I := I) g hEnorm x v))
            (r.1 • u.1)
          ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1))
        ∂(modelHaar (E := E)).toSphere := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E)))
  let F : E → M := fun v =>
    expMapIntrinsic (I := I) g hEnorm x
      (show TangentSpace I x from v)
  let J : E → ℝ≥0∞ := fun v =>
    ENNReal.ofReal (DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.expJacobianDensity (I := I) g hEnorm x v)
  let K : Set E := show Set E from DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.SegmentInt (I := I) g (show _ from hEnorm) x
  have hF : Measurable F :=
    (DifferentialGeometry.Geometry.Exponential.Intrinsic.intrinsicFiber_smooth (I := I) g hEnorm x).continuous.measurable
  have hJ : Measurable J :=
    ENNReal.measurable_ofReal.comp
      (DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.expJacobianDensity_continuous (I := I) g hEnorm x).measurable
  have hK : MeasurableSet K :=
    DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.measurableSet_segmentInt (I := I) g (show _ from hEnorm) x
  rw [lintegral_image_segmentInt (I := I) g hEnorm x f hf]
  change (∫⁻ v in K, f (F v) * J v ∂(modelHaar (E := E))) = _
  exact MeasureTheory.setLIntegral_polar (modelHaar (E := E)) K hK
    (fun v => f (F v) * J v) ((hf.comp hF).mul hJ).aemeasurable.restrict

end Interior

end DifferentialGeometry.Analysis.Integration.Measure.Riemannian

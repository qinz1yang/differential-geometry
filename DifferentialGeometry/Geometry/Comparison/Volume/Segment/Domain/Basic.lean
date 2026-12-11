module

public import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
public import DifferentialGeometry.Topology.EMetricSpace.TriangleEquality

@[expose] public section


set_option autoImplicit false

noncomputable section

open Set Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain

open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
variable [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local instance Basic.instMeasTangent (x : M) : MeasurableSpace (TangentSpace I x) :=
  borel _
private local instance instBorelTangent (x : M) : BorelSpace (TangentSpace I x) :=
  ⟨rfl⟩

def gBall (g : SmoothRiemannianMetric I M) (x : M) (R : ℝ) :
    Set (TangentSpace I x) :=
  {v | Real.sqrt (g.inner x v v) < R}

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
def SegmentDom [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x : M) : Set (TangentSpace I x) :=
  {v | Real.sqrt (g.inner x v v)
        = (riemannianEDist I x (expMapIntrinsic (I := I) g hEnorm x v)).toReal}

omit [T2Space (TangentBundle I M)] in
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem mem_segmentDom [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    {g : SmoothRiemannianMetric I M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g}
    {x : M} {v : TangentSpace I x} :
    v ∈ SegmentDom (I := I) g hEnorm x ↔
      Real.sqrt (g.inner x v v)
        = (riemannianEDist I x (expMapIntrinsic (I := I) g hEnorm x v)).toReal :=
  Iff.rfl

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem segmentDom_zero [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x : M) : (0 : TangentSpace I x) ∈ SegmentDom (I := I) g hEnorm x := by
  rw [mem_segmentDom, Exponential.expMapIntrinsic_zero (I := I) g hEnorm x,
    show g.inner x (0 : TangentSpace I x) (0 : TangentSpace I x) = 0 by simp,
    Real.sqrt_zero, Manifold.riemannianEDist_self, ENNReal.toReal_zero]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem segmentDom_smul [ConnectedSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M]
    [CompleteSpace M] [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    {x : M} {v : TangentSpace I x} (hv : v ∈ SegmentDom (I := I) g hEnorm x)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s • v ∈ SegmentDom (I := I) g hEnorm x := by
  set L : ℝ := Real.sqrt (g.inner x v v) with hL
  have hLnn : 0 ≤ L := Real.sqrt_nonneg _
  have h1s : 0 ≤ 1 - s := by linarith
  have hg0 : intrinsicGeodesic (I := I) g hEnorm x v 0 = x :=
    intrinsicGeodesic_zero (I := I) g hEnorm x v
  have hg1 : intrinsicGeodesic (I := I) g hEnorm x v 1
      = expMapIntrinsic (I := I) g hEnorm x v := rfl
  have hgs : intrinsicGeodesic (I := I) g hEnorm x v s
      = expMapIntrinsic (I := I) g hEnorm x (s • v) := by
    rw [expMapIntrinsic_def, intrinsicGeodesic_smul]
  have hvmem : L = (riemannianEDist I x
      (expMapIntrinsic (I := I) g hEnorm x v)).toReal := hv
  have hfin1 : riemannianEDist I x (expMapIntrinsic (I := I) g hEnorm x v) ≠ ⊤ :=
    Exponential.riemannianEDist_ne_top (I := I) x _
  have hedist1 : riemannianEDist I x (expMapIntrinsic (I := I) g hEnorm x v)
      = ENNReal.ofReal L := by
    rw [hvmem, ENNReal.ofReal_toReal hfin1]
  have hup : riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm x v 0)
      (intrinsicGeodesic (I := I) g hEnorm x v s) ≤ ENNReal.ofReal (L * s) := by
    have h := Exponential.intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm x v
      (s := 0) (t := s) hs0
    rw [← hL, sub_zero] at h
    exact h
  have hup2 : riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm x v s)
      (intrinsicGeodesic (I := I) g hEnorm x v 1)
      ≤ ENNReal.ofReal (L * (1 - s)) := by
    have h := Exponential.intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm x v
      (s := s) (t := 1) hs1
    rw [← hL] at h
    exact h
  have hsplit : ENNReal.ofReal L
      = ENNReal.ofReal (L * s) + ENNReal.ofReal (L * (1 - s)) := by
    rw [← ENNReal.ofReal_add (mul_nonneg hLnn hs0) (mul_nonneg hLnn h1s)]
    congr 1; ring
  have heqsum : riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm x v 0)
      (intrinsicGeodesic (I := I) g hEnorm x v 1)
      = riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm x v 0)
          (intrinsicGeodesic (I := I) g hEnorm x v s)
        + riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm x v s)
          (intrinsicGeodesic (I := I) g hEnorm x v 1) := by
    refine le_antisymm riemannianEDist_triangle ?_
    calc riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm x v 0)
          (intrinsicGeodesic (I := I) g hEnorm x v s)
          + riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm x v s)
            (intrinsicGeodesic (I := I) g hEnorm x v 1)
        ≤ ENNReal.ofReal (L * s) + ENNReal.ofReal (L * (1 - s)) := add_le_add hup hup2
      _ = ENNReal.ofReal L := hsplit.symm
      _ = riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm x v 0)
          (intrinsicGeodesic (I := I) g hEnorm x v 1) := by rw [hg1, hg0, hedist1]
  have hfinA : riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm x v 0)
      (intrinsicGeodesic (I := I) g hEnorm x v 1) ≠ ⊤ := by
    rw [hg1, hg0, hedist1]
    exact ENNReal.ofReal_ne_top
  have hxy : ENNReal.ofReal (L * s) + ENNReal.ofReal (L * (1 - s))
      ≤ riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm x v 0)
          (intrinsicGeodesic (I := I) g hEnorm x v 1) := by
    rw [← hsplit, hg1, hg0, hedist1]
  have hmid : riemannianEDist I (intrinsicGeodesic (I := I) g hEnorm x v 0)
      (intrinsicGeodesic (I := I) g hEnorm x v s) = ENNReal.ofReal (L * s) :=
    (DifferentialGeometry.Topology.eq_of_add_eq_of_le_of_add_le hfinA heqsum hup hup2 hxy).1
  have hmid' : riemannianEDist I x (intrinsicGeodesic (I := I) g hEnorm x v s)
      = ENNReal.ofReal (L * s) := by
    simpa only [hg0] using hmid
  rw [mem_segmentDom, Exponential.sqrt_gInner_smul_self (I := I) g x hs0 v, ← hL, ← hgs, hmid',
    ENNReal.toReal_ofReal (mul_nonneg hLnn hs0)]
  ring

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem ball_sub_image_segmentDom [ConnectedSpace M] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x : M) (R : ℝ) :
    {y : M | riemannianEDist I x y < ENNReal.ofReal R} ⊆
      expMapIntrinsic (I := I) g hEnorm x ''
        (SegmentDom (I := I) g hEnorm x ∩ gBall (I := I) g x R) := by
  intro y hy
  obtain ⟨v, hexp, hlen⟩ :=
    Exponential.hopf_rinow_expMapIntrinsic_surjective_minimizing (I := I) g hEnorm x y
  refine ⟨v, ⟨?_, ?_⟩, hexp⟩
  · rw [mem_segmentDom, hexp]; exact hlen
  · change Real.sqrt (g.inner x v v) < R
    rw [hlen]
    exact ENNReal.toReal_lt_of_lt_ofReal hy

omit [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless]
  [T2Space M]
  [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] in
theorem isOpen_gBall (g : SmoothRiemannianMetric I M) (x : M) (R : ℝ) :
    IsOpen (gBall (I := I) g x R) :=
  isOpen_lt (Real.continuous_sqrt.comp (Exponential.continuous_gInner_self (I := I) g x))
    continuous_const

omit [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless]
  [T2Space M]
  [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] in
theorem measurableSet_gBall (g : SmoothRiemannianMetric I M) (x : M) (R : ℝ) :
    MeasurableSet (gBall (I := I) g x R) :=
  (isOpen_gBall (I := I) g x R).measurableSet

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem isClosed_segmentDom [ConnectedSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M]
    [CompleteSpace M] [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x : M) : IsClosed (SegmentDom (I := I) g hEnorm x) := by
  have hf₁ : Continuous fun v : TangentSpace I x => Real.sqrt (g.inner x v v) :=
    Real.continuous_sqrt.comp (Exponential.continuous_gInner_self (I := I) g x)
  have hexp : Continuous fun v : TangentSpace I x =>
      expMapIntrinsic (I := I) g hEnorm x v :=
    expMapIntrinsic_continuous (I := I) g hEnorm x
  have hbase : Continuous fun v : TangentSpace I x =>
      riemannianEDist I (expMapIntrinsic (I := I) g hEnorm x v) x :=
    (Exponential.continuous_riemannianEDist_to (I := I) x).comp hexp
  have hedist : Continuous fun v : TangentSpace I x =>
      riemannianEDist I x (expMapIntrinsic (I := I) g hEnorm x v) :=
    hbase.congr fun v => Manifold.riemannianEDist_comm
  have hf₂ : Continuous fun v : TangentSpace I x =>
      (riemannianEDist I x (expMapIntrinsic (I := I) g hEnorm x v)).toReal :=
    ENNReal.continuousOn_toReal.comp_continuous hedist
      (fun v => Exponential.riemannianEDist_ne_top (I := I) x _)
  exact isClosed_eq hf₁ hf₂

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem measurableSet_segmentDom [ConnectedSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M]
    [CompleteSpace M] [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x : M) : MeasurableSet (SegmentDom (I := I) g hEnorm x) :=
  (isClosed_segmentDom (I := I) g hEnorm x).measurableSet

end DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain

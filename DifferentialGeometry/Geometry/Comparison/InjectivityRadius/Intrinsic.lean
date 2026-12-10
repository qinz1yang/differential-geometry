module

public import Mathlib.Basic.ENNReal.Real
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Agreement
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Restriction
public import DifferentialGeometry.Topology.EMetricSpace.InjectivityRadius

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped ContDiff ENNReal NNReal Bundle

namespace DifferentialGeometry.Geometry.Comparison.InjectivityRadius




universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [CompleteSpace E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [PseudoEMetricSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

def intrinsicInjRadiusSet
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) : Set ℝ≥0∞ :=
  radialInjRadiusSet (Exponential.Intrinsic.Framed.Coordinates.intrinsicFramedExp (I := I) g hEnorm p)

def intrinsicInjRadius
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) : ℝ≥0∞ :=
  radialInjRadius (Exponential.Intrinsic.Framed.Coordinates.intrinsicFramedExp (I := I) g hEnorm p)

omit [CompleteSpace E] [T2Space (TangentBundle I M)] [ConnectedSpace M] in
lemma intrinsicInj_down
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {r r' : ℝ≥0∞} (h : r' ≤ r)
    (hr : r ∈ intrinsicInjRadiusSet (I := I) g hEnorm p) :
    r' ∈ intrinsicInjRadiusSet (I := I) g hEnorm p :=
  radialInjRadiusSet_downward_closed h hr

omit [CompleteSpace E] [T2Space (TangentBundle I M)] [ConnectedSpace M] in
lemma zero_mem_intrInj
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) :
    (0 : ℝ≥0∞) ∈ intrinsicInjRadiusSet (I := I) g hEnorm p :=
  zero_mem_radialInjRadiusSet (Exponential.Intrinsic.Framed.Coordinates.intrinsicFramedExp (I := I) g hEnorm p)

omit [CompleteSpace E] [T2Space (TangentBundle I M)] [ConnectedSpace M] in
lemma le_intrInjRadius
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {r : ℝ≥0∞}
    (hr : r ∈ intrinsicInjRadiusSet (I := I) g hEnorm p) :
    r ≤ intrinsicInjRadius (I := I) g hEnorm p :=
  le_radialInjRadius hr

omit [ConnectedSpace M] in
omit [CompleteSpace E] [T2Space (TangentBundle I M)] in
theorem intrinsicInjOn_eball
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {r : ℝ≥0∞}
    (hr : r < intrinsicInjRadius (I := I) g hEnorm p) :
    InjOn (Exponential.Intrinsic.Framed.Coordinates.intrinsicFramedExp (I := I) g hEnorm p)
      (Metric.eball (0 : E) r) :=
  injOn_eball_of_lt_radialInjRadius hr

omit [ConnectedSpace M] in
omit [CompleteSpace E] [T2Space (TangentBundle I M)] in
theorem intrinsicInjOn_ball
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {r : Real}
    (hr : ENNReal.ofReal r < intrinsicInjRadius (I := I) g hEnorm p) :
    InjOn (Exponential.Intrinsic.Framed.Coordinates.intrinsicFramedExp (I := I) g hEnorm p)
      (Metric.ball (0 : E) r) := by
  have h := intrinsicInjOn_eball (I := I) g hEnorm p hr
  rwa [Metric.eball_ofReal] at h

omit [CompleteSpace E] [T2Space (TangentBundle I M)] [ConnectedSpace M] in
theorem injOn_expMap_ball_of_intrinsicInjRadius
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {r : Real}
    (hr : ENNReal.ofReal r < intrinsicInjRadius (I := I) g hEnorm p) :
    InjOn (fun v : TangentSpace I p =>
      DifferentialGeometry.Geometry.Exponential.expMap (I := I) g p v)
      {v : TangentSpace I p | Real.sqrt (g.inner p v v) < r} := by
  intro u hu w hw huw
  have hinj := intrinsicInjOn_ball (I := I) g hEnorm p hr
  have hmem : ∀ v : TangentSpace I p,
      Real.sqrt (g.inner p v v) < r →
        (Exponential.NormalCoordinates.normalFrame (I := I) g p).symm v ∈ Metric.ball (0 : E) r := by
    intro v hv
    rw [Metric.mem_ball, dist_zero_right,
      ← Exponential.NormalCoordinates.normalFrame_sqrt (I := I) g p ((Exponential.NormalCoordinates.normalFrame (I := I) g p).symm v),
      ContinuousLinearEquiv.apply_symm_apply]
    exact hv
  have hkey : Exponential.Intrinsic.Framed.Coordinates.intrinsicFramedExp (I := I) g hEnorm p ((Exponential.NormalCoordinates.normalFrame (I := I) g p).symm u) =
      Exponential.Intrinsic.Framed.Coordinates.intrinsicFramedExp (I := I) g hEnorm p ((Exponential.NormalCoordinates.normalFrame (I := I) g p).symm w) := by
    simp only [Exponential.Intrinsic.Framed.intrinsicFrame_apply, ContinuousLinearEquiv.apply_symm_apply,
      ← DifferentialGeometry.Geometry.Exponential.Intrinsic.expMap_eq_expMapIntrinsic
        (I := I) g hEnorm p]
    exact huw
  exact (Exponential.NormalCoordinates.normalFrame (I := I) g p).symm.injective (hinj (hmem u hu) (hmem w hw) hkey)

omit [CompleteSpace E] [T2Space (TangentBundle I M)] [ConnectedSpace M] in
theorem intrinsicInjRadiusSet_restrictOpen
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    [RiemannianBundle (fun x : U => TangentSpace I x)]
    [IsRiemannianManifold I U] [CompleteSpace U]
    [IsContinuousRiemannianBundle E (fun x : U => TangentSpace I x)]
    (hUEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (g.restrictOpen U)) (x : U) :
    intrinsicInjRadiusSet (g.restrictOpen U) hUEnorm x =
      intrinsicInjRadiusSet g hEnorm (x : M) := by
  ext r
  change Set.InjOn (Exponential.Intrinsic.Framed.Coordinates.intrinsicFramedExp (g.restrictOpen U) hUEnorm x) (Metric.eball 0 r) ↔
    Set.InjOn (Exponential.Intrinsic.Framed.Coordinates.intrinsicFramedExp g hEnorm (x : M)) (Metric.eball 0 r)
  have heq (v : E) := Exponential.Intrinsic.intrinsicFramedExp_restrictOpen g hEnorm U hUEnorm x v
  constructor
  · intro hu v hv w hw hval
    apply hu hv hw
    apply Subtype.val_injective
    exact (heq v).trans (hval.trans (heq w).symm)
  · intro hm v hv w hw hval
    apply hm hv hw
    exact (heq v).symm.trans ((congrArg Subtype.val hval).trans (heq w))

omit [CompleteSpace E] [T2Space (TangentBundle I M)] [ConnectedSpace M] in
theorem intrinsicInjRadius_restrictOpen
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    [RiemannianBundle (fun x : U => TangentSpace I x)]
    [IsRiemannianManifold I U] [CompleteSpace U]
    [IsContinuousRiemannianBundle E (fun x : U => TangentSpace I x)]
    (hUEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (g.restrictOpen U)) (x : U) :
    intrinsicInjRadius (g.restrictOpen U) hUEnorm x = intrinsicInjRadius g hEnorm (x : M) := by
  change sSup (intrinsicInjRadiusSet (g.restrictOpen U) hUEnorm x) =
    sSup (intrinsicInjRadiusSet g hEnorm (x : M))
  rw [intrinsicInjRadiusSet_restrictOpen g hEnorm U hUEnorm x]




end DifferentialGeometry.Geometry.Comparison.InjectivityRadius

end

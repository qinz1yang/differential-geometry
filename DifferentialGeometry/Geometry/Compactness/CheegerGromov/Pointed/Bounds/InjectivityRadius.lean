module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.Instances
public import DifferentialGeometry.Geometry.Comparison.InjectivityRadius.Intrinsic

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
namespace Bounds

open _root_.Bundle
open scoped _root_.Manifold ContDiff

open DifferentialGeometry.Geometry.Comparison.InjectivityRadius

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
noncomputable def _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.intrinsicInjRadius
    (X : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) X)
    (x : X.M) : ENNReal := by
  let _ : TopologicalSpace X.M := X.topology
  let _ : ChartedSpace H X.M := X.charted
  let _ : IsManifold I ∞ X.M := X.smooth
  let _ : IsManifold I 1 X.M :=
    IsManifold.of_le (I := I) (M := X.M) (n := ∞) (by decide)
  let _ : T2Space X.M := X.t2
  let _ : SigmaCompactSpace X.M := X.sigmaCompact
  let _ : T2Space (TangentBundle I X.M) := X.t2TangentBundle
  let _ : RiemannianBundle (fun y : X.M => TangentSpace I y) :=
    X.riemBundle (I := I)
  let _ : (y : X.M) → InnerProductSpace Real (TangentSpace I y) :=
    X.riemInner (I := I)
  let _ : IsContinuousRiemannianBundle E
      (fun y : X.M => TangentSpace I y) := X.riemBundle_cont (I := I)
  let _ : EMetricSpace X.M := X.emetricSpace (I := I)
  let _ : CompleteSpace X.M := MetricComplete.complete (I := I) X hcomplete
  let hEnorm : ∀ (y : X.M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (X.metric.inner y w w)) := by
    intro y w
    with_unfolding_all
      exact DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := I) X.metric y w
  exact DifferentialGeometry.Geometry.Comparison.InjectivityRadius.intrinsicInjRadius
    (I := I) X.metric hEnorm x

def HasInjRadiusAt
    (X : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : X.M)
    (rho : Real) : Prop :=
  0 < rho ∧ ∀ hcomplete : MetricComplete (I := I) X,
    ENNReal.ofReal rho ≤ X.intrinsicInjRadius (I := I) hcomplete x

omit [CompleteSpace E] in
theorem hasInjRadiusAt_iff
    (X : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : X.M)
    (rho : Real) :
    HasInjRadiusAt (I := I) X x rho ↔
      (0 < rho ∧ ∀ hcomplete : MetricComplete (I := I) X,
        ENNReal.ofReal rho ≤ X.intrinsicInjRadius (I := I) hcomplete x) :=
  Iff.rfl

omit [CompleteSpace E] in
theorem hasInjRadiusAt_of_le
    {X : PointedRiemannianManifold.{u, uE, uH} (I := I)} {x : X.M}
    {rho : Real} (hpos : 0 < rho)
    (h : ∀ hcomplete : MetricComplete (I := I) X,
      ENNReal.ofReal rho ≤ X.intrinsicInjRadius (I := I) hcomplete x) :
    HasInjRadiusAt (I := I) X x rho :=
  ⟨hpos, h⟩

section

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem hasInjRadiusAt_of_expMap_injOn
    (X : PointedRiemannianManifold.{u, uE, uH} (I := I)) (p : X.M)
    {rho : ℝ} (hpos : 0 < rho)
    (hinj : Set.InjOn (fun v : TangentSpace I p =>
      DifferentialGeometry.Geometry.Exponential.expMap (I := I) X.metric p v)
      {v | Real.sqrt (X.metric.inner p v v) < rho}) :
    HasInjRadiusAt X p rho := by
  refine ⟨hpos, fun hcomplete => ?_⟩
  let _ : IsManifold I 1 X.M :=
    IsManifold.of_le (I := I) (M := X.M) (n := ∞) (by decide)
  let _ : Bundle.RiemannianBundle (fun y : X.M => TangentSpace I y) := X.riemBundle
  let _ : (y : X.M) → InnerProductSpace ℝ (TangentSpace I y) := X.riemInner
  let _ : IsContinuousRiemannianBundle E
      (fun y : X.M => TangentSpace I y) := X.riemBundle_cont
  let _ : EMetricSpace X.M := X.emetricSpace
  let _ : CompleteSpace X.M := MetricComplete.complete X hcomplete
  let hEnorm : ∀ (y : X.M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (X.metric.inner y w w)) := by
    intro y w
    with_unfolding_all
      exact DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := I) X.metric y w
  change ENNReal.ofReal rho ≤ intrinsicInjRadius X.metric hEnorm p
  apply le_intrInjRadius
  change Set.InjOn (Exponential.Intrinsic.Framed.Coordinates.intrinsicFramedExp X.metric hEnorm p) (Metric.eball 0 (ENNReal.ofReal rho))
  rw [Metric.eball_ofReal]
  intro v hv w hw heq
  apply (Exponential.NormalCoordinates.normalFrame X.metric p).injective
  apply hinj
  · simp only [Set.mem_ofPred_eq, Exponential.NormalCoordinates.normalFrame_sqrt]
    simpa only [Metric.mem_ball, dist_zero_right] using hv
  · simp only [Set.mem_ofPred_eq, Exponential.NormalCoordinates.normalFrame_sqrt]
    simpa only [Metric.mem_ball, dist_zero_right] using hw
  · simpa only [Exponential.Intrinsic.Framed.intrinsicFrame_apply,
      ← DifferentialGeometry.Geometry.Exponential.Intrinsic.expMap_eq_expMapIntrinsic (I := I) X.metric hEnorm p]
      using heq

end

omit [CompleteSpace E] in
theorem HasInjRadiusAt.le_intr
    {X : PointedRiemannianManifold.{u, uE, uH} (I := I)} {x : X.M}
    {rho : Real} (h : HasInjRadiusAt (I := I) X x rho)
    (hcomplete : MetricComplete (I := I) X) :
    ENNReal.ofReal rho ≤ X.intrinsicInjRadius (I := I) hcomplete x :=
  h.2 hcomplete

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem HasInjRadiusAt.injOn_ball
    {X : PointedRiemannianManifold.{u, uE, uH} (I := I)} {x : X.M}
    {rho r : Real} (h : HasInjRadiusAt (I := I) X x rho)
    (hcomplete : MetricComplete (I := I) X) (hr : r < rho) :
    letI : TopologicalSpace X.M := X.topology
    letI : ChartedSpace H X.M := X.charted
    letI : IsManifold I ∞ X.M := X.smooth
    letI : IsManifold I 1 X.M :=
      IsManifold.of_le (I := I) (M := X.M) (n := ∞) (by decide)
    letI : T2Space X.M := X.t2
    letI : SigmaCompactSpace X.M := X.sigmaCompact
    letI : T2Space (TangentBundle I X.M) := X.t2TangentBundle
    letI : RiemannianBundle (fun y : X.M => TangentSpace I y) :=
      X.riemBundle (I := I)
    letI : (y : X.M) → InnerProductSpace Real (TangentSpace I y) :=
      X.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : X.M => TangentSpace I y) := X.riemBundle_cont (I := I)
    letI : EMetricSpace X.M := X.emetricSpace (I := I)
    letI : CompleteSpace X.M := MetricComplete.complete (I := I) X hcomplete
    let hEnorm : ∀ (y : X.M) (w : TangentSpace I y),
        ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (X.metric.inner y w w)) := by
      intro y w
      with_unfolding_all
        exact DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := I) X.metric y w
    Set.InjOn (Exponential.Intrinsic.Framed.Coordinates.intrinsicFramedExp (I := I) X.metric hEnorm x)
      (Metric.ball (0 : E) r) := by
  let _ : TopologicalSpace X.M := X.topology
  let _ : ChartedSpace H X.M := X.charted
  let _ : IsManifold I ∞ X.M := X.smooth
  let _ : IsManifold I 1 X.M :=
    IsManifold.of_le (I := I) (M := X.M) (n := ∞) (by decide)
  let _ : T2Space X.M := X.t2
  let _ : SigmaCompactSpace X.M := X.sigmaCompact
  let _ : T2Space (TangentBundle I X.M) := X.t2TangentBundle
  let _ : RiemannianBundle (fun y : X.M => TangentSpace I y) :=
    X.riemBundle (I := I)
  let _ : (y : X.M) → InnerProductSpace Real (TangentSpace I y) :=
    X.riemInner (I := I)
  let _ : IsContinuousRiemannianBundle E
      (fun y : X.M => TangentSpace I y) := X.riemBundle_cont (I := I)
  let _ : EMetricSpace X.M := X.emetricSpace (I := I)
  let _ : CompleteSpace X.M := MetricComplete.complete (I := I) X hcomplete
  let hEnorm : ∀ (y : X.M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (X.metric.inner y w w)) := by
    intro y w
    with_unfolding_all
      exact DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := I) X.metric y w
  apply intrinsicInjOn_ball (I := I) X.metric hEnorm x
  exact ((ENNReal.ofReal_lt_ofReal_iff h.1).2 hr).trans_le <| by
    simpa only [PointedRiemannianManifold.intrinsicInjRadius] using
      h.le_intr hcomplete

omit [CompleteSpace E] in
theorem HasInjRadiusAt.mono
    {X : PointedRiemannianManifold.{u, uE, uH} (I := I)} {x : X.M}
    {rho rho' : Real} (h : HasInjRadiusAt (I := I) X x rho)
    (hpos : 0 < rho') (hle : rho' <= rho) :
    HasInjRadiusAt (I := I) X x rho' := by
  rw [hasInjRadiusAt_iff] at h ⊢
  refine ⟨hpos, ?_⟩
  intro hcomplete
  exact (ENNReal.ofReal_le_ofReal hle).trans (h.2 hcomplete)

structure BaseInjBound
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I)) where
  ρ : Real
  pos : 0 < ρ
  bound : forall i : Nat, HasInjRadiusAt (I := I) (X.obj i) (X.obj i).basepoint ρ

namespace BaseInjBound

def subseq {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (h : BaseInjBound (I := I) X) (f : Nat -> Nat) :
    BaseInjBound (I := I) (X.subseq f) where
  ρ := h.ρ
  pos := h.pos
  bound := by
    intro i
    simpa [PointedRiemannianSeq.subseq] using h.bound (f i)

end BaseInjBound

end Bounds
end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

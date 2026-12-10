module

public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalCoordinates.RadiusProfile
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.CenterMap.Indexing
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Source.Cage
public import DifferentialGeometry.Geometry.Comparison.NormalCoordinates.BallBounds

@[expose] public section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov
namespace Gluing.CenterMap.Selection

open Filter Set _root_.Bundle _root_.Manifold
open scoped _root_.Topology _root_.Manifold ContDiff ENNReal
open DifferentialGeometry.Geometry.Exponential.GaussLemma

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}

noncomputable local instance centerMapModelModelDualNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance centerMapModelModelDualNormedSpace :
    NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance centerMapModelModelBilinearNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance centerMapModelModelBilinearNormedSpace :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

theorem normalChart_image_closedBall_subset_expMapC2_ball
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (P : CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) Y) {c : Y.M} {R : Real}
    (hR :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      R < metricCoerciveExpRadius (I := I) Y.metric c) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space Y.M := Y.t2
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : MetricSpace Y.M := P.ms
    (Comparison.NormalCoordinates.normalChartAt (I := I) Y.metric c) '' Metric.closedBall c R ⊆
      Metric.ball (0 : E) (expMapC2Radius (I := I) Y.metric c) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : MetricSpace Y.M := P.ms
  let : RiemannianBundle (fun x : Y.M => TangentSpace I x) :=
    ⟨Y.metric.toRiemannianMetric⟩
  let : (x : Y.M) → InnerProductSpace ℝ (TangentSpace I x) :=
    Y.riemInner (I := I)
  let : IsRiemannianManifold I Y.M := P.isRiemannianManifold Y
  have hreal : ∀ x y : Y.M, dist x y = (riemannianEDist I x y).toReal := by
    intro x y
    rw [← IsRiemannianManifold.out (I := I) x y, edist_dist,
      ENNReal.toReal_ofReal dist_nonneg]
  have hcoerc : 0 < metricCoerciveConst (I := I) Y.metric c :=
    metricCoerciveConst_pos (I := I) Y.metric c
  have hsc : 0 < Real.sqrt (metricCoerciveConst (I := I) Y.metric c) :=
    Real.sqrt_pos.mpr hcoerc
  have hσ : R / Real.sqrt (metricCoerciveConst (I := I) Y.metric c) <
      expMapC2Radius (I := I) Y.metric c := by
    rw [metricCoerciveExpRadius] at hR
    rwa [div_lt_iff₀ hsc, mul_comm]
  exact Comparison.NormalCoordinates.normalChart_image_closedBall_subset_ball (I := I) Y hreal hR hσ

theorem normalChart_image_closedBall_subset_ball_of_coercive_bound
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (P : CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) Y) {c : Y.M} {R σ : Real}
    (hR :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      R < metricCoerciveExpRadius (I := I) Y.metric c)
    (hσ :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      R / Real.sqrt (metricCoerciveConst (I := I) Y.metric c) < σ) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space Y.M := Y.t2
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : MetricSpace Y.M := P.ms
    (Comparison.NormalCoordinates.normalChartAt (I := I) Y.metric c) '' Metric.closedBall c R ⊆
      Metric.ball (0 : E) σ := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : MetricSpace Y.M := P.ms
  let : RiemannianBundle (fun x : Y.M => TangentSpace I x) :=
    ⟨Y.metric.toRiemannianMetric⟩
  let : (x : Y.M) → InnerProductSpace ℝ (TangentSpace I x) :=
    Y.riemInner (I := I)
  let : IsRiemannianManifold I Y.M := P.isRiemannianManifold Y
  have hreal : ∀ x y : Y.M, dist x y = (riemannianEDist I x y).toReal := by
    intro x y
    rw [← IsRiemannianManifold.out (I := I) x y, edist_dist,
      ENNReal.toReal_ofReal dist_nonneg]
  exact Comparison.NormalCoordinates.normalChart_image_closedBall_subset_ball (I := I) Y hreal hR hσ

theorem normalChart_image_hatSourceCage_subset_expMapC2_ball (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : forall k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData (X := X) hd D P)
    (pb : hd.PackingBound D) (r : Real) (n : Nat)
    (center : Fin (pb.A r) -> (X.obj (L.φ n)).M) (gamma : Fin (pb.A r))
    (hcenter : Covering.GoodCovering.Sequence.seqCenter hd D P (L.φ n) (gamma : Nat) = some (center gamma))
    (hR :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      4 * L.lamInf (gamma : Nat) <
        metricCoerciveExpRadius (I := I) (X.obj (L.φ n)).metric (center gamma)) :
    letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
    letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
    letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
    letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
    letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
      (X.obj (L.φ n)).t2TangentBundle
    letI : MetricSpace (X.obj (L.φ n)).M := (P (L.φ n)).ms
    (Comparison.NormalCoordinates.normalChartAt (I := I) (X.obj (L.φ n)).metric (center gamma)) ''
        Covering.GoodCovering.Sequence.NetLimitData.hatSourceCage (I := I) (X := X) hd P L pb r n gamma ⊆
      Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj (L.φ n)).metric (center gamma)) := by
  let : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
  let : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
  let : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
  let : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
  let : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
    (X.obj (L.φ n)).t2TangentBundle
  let : MetricSpace (X.obj (L.φ n)).M := (P (L.φ n)).ms
  refine Set.Subset.trans
    (Set.image_mono
      (Covering.GoodCovering.Sequence.NetLimitData.hatCageInClosed (I := I) (X := X) hd P L pb r n gamma hcenter)) ?_
  exact normalChart_image_closedBall_subset_expMapC2_ball (I := I) (X.obj (L.φ n)) (P (L.φ n))
    (c := center gamma) (R := 4 * L.lamInf (gamma : Nat)) hR

theorem normalChart_image_hatSourceCage_subset_ball_of_coercive_bound (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : forall k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData (X := X) hd D P)
    (pb : hd.PackingBound D) (r : Real) (n : Nat)
    (center : Fin (pb.A r) -> (X.obj (L.φ n)).M) (gamma : Fin (pb.A r))
    (sigma : Fin (pb.A r) -> Real)
    (hcenter : Covering.GoodCovering.Sequence.seqCenter hd D P (L.φ n) (gamma : Nat) = some (center gamma))
    (hR :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      4 * L.lamInf (gamma : Nat) <
        metricCoerciveExpRadius (I := I) (X.obj (L.φ n)).metric (center gamma))
    (hσ :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      4 * L.lamInf (gamma : Nat) /
          Real.sqrt (metricCoerciveConst (I := I) (X.obj (L.φ n)).metric (center gamma)) <
        sigma gamma) :
    letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
    letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
    letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
    letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
    letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
      (X.obj (L.φ n)).t2TangentBundle
    letI : MetricSpace (X.obj (L.φ n)).M := (P (L.φ n)).ms
    (Comparison.NormalCoordinates.normalChartAt (I := I) (X.obj (L.φ n)).metric (center gamma)) ''
        Covering.GoodCovering.Sequence.NetLimitData.hatSourceCage (I := I) (X := X) hd P L pb r n gamma ⊆
      Metric.ball (0 : E) (sigma gamma) := by
  let : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
  let : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
  let : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
  let : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
  let : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
    (X.obj (L.φ n)).t2TangentBundle
  let : MetricSpace (X.obj (L.φ n)).M := (P (L.φ n)).ms
  refine Set.Subset.trans
    (Set.image_mono
      (Covering.GoodCovering.Sequence.NetLimitData.hatCageInClosed (I := I) (X := X) hd P L pb r n gamma hcenter)) ?_
  exact normalChart_image_closedBall_subset_ball_of_coercive_bound (I := I) (X.obj (L.φ n)) (P (L.φ n))
    (c := center gamma) (R := 4 * L.lamInf (gamma : Nat)) (σ := sigma gamma) hR hσ

theorem hUx_of_sigma (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : forall k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData (X := X) hd D P)
    (pb : hd.PackingBound D) (r : Real)
    (x : Fin (pb.A r) -> forall k : Nat, (X.obj (L.φ k)).M) (σ : Fin (pb.A r) -> Real)
    (hσ : forall gamma : Fin (pb.A r), forall k : Nat,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) := (X.obj (L.φ k)).t2TangentBundle
      σ gamma ≤ expMapC2Radius (I := I) (X.obj (L.φ k)).metric (x gamma k)) :
    forall gamma : Fin (pb.A r), forall k : Nat,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) := (X.obj (L.φ k)).t2TangentBundle
      Metric.ball (0 : E) (σ gamma) ⊆
        Metric.ball (0 : E) (expMapC2Radius (I := I) (X.obj (L.φ k)).metric (x gamma k)) := by
  intro gamma k
  exact _root_.Metric.ball_subset_ball (hσ gamma k)

def SigmaScaleAt (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : forall k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData (X := X) hd D P)
    (pb : hd.PackingBound D) (r : Real)
    (x : Fin (pb.A r) -> forall k : Nat, (X.obj (L.φ k)).M)
    (σ : Fin (pb.A r) -> Real) (n : Nat) : Prop :=
  forall gamma : Fin (pb.A r),
    letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
    letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
    letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
    letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
    letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
      (X.obj (L.φ n)).t2TangentBundle
    4 * L.lamInf (gamma : Nat) /
        Real.sqrt (metricCoerciveConst (I := I) (X.obj (L.φ n)).metric (x gamma n)) < σ gamma ∧
      σ gamma ≤ expMapC2Radius (I := I) (X.obj (L.φ n)).metric (x gamma n)

def SigmaScaleTail (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : forall k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData (X := X) hd D P)
    (pb : hd.PackingBound D) (r : Real)
    (x : Fin (pb.A r) -> forall k : Nat, (X.obj (L.φ k)).M)
    (σ : Fin (pb.A r) -> Real) : Prop :=
  ∀ᶠ n in Filter.atTop, SigmaScaleAt (I := I) hd P L pb r x σ n

def SigmaScaleField (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : forall k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData (X := X) hd D P)
    (pb : hd.PackingBound D) (r : Real)
    (x : Fin (pb.A r) -> forall k : Nat, (X.obj (L.φ k)).M) (σ : Fin (pb.A r) -> Real) : Prop :=
  forall gamma : Fin (pb.A r), forall k : Nat,
    letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    letI : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) := (X.obj (L.φ k)).t2TangentBundle
    4 * L.lamInf (gamma : Nat) /
        Real.sqrt (metricCoerciveConst (I := I) (X.obj (L.φ k)).metric (x gamma k)) < σ gamma ∧
      σ gamma ≤ expMapC2Radius (I := I) (X.obj (L.φ k)).metric (x gamma k)

theorem SigmaScaleField.at {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X} {D : Real}
    {P : forall k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k)}
    {L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData (X := X) hd D P}
    {pb : hd.PackingBound D} {r : Real}
    {x : Fin (pb.A r) -> forall k : Nat, (X.obj (L.φ k)).M}
    {σ : Fin (pb.A r) -> Real}
    (hfield : SigmaScaleField (I := I) hd P L pb r x σ) (n : Nat) :
    SigmaScaleAt (I := I) hd P L pb r x σ n := fun gamma => hfield gamma n

theorem SigmaScaleField.to_tail {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X} {D : Real}
    {P : forall k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k)}
    {L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData (X := X) hd D P}
    {pb : hd.PackingBound D} {r : Real}
    {x : Fin (pb.A r) -> forall k : Nat, (X.obj (L.φ k)).M}
    {σ : Fin (pb.A r) -> Real}
    (hfield : SigmaScaleField (I := I) hd P L pb r x σ) :
    SigmaScaleTail (I := I) hd P L pb r x σ :=
  Filter.Eventually.of_forall hfield.at

theorem SigmaScaleTail.subseq {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X} {D : Real}
    {P : forall k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k)}
    (L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData (X := X) hd D P)
    (pb : hd.PackingBound D) (r : Real)
    {x : Fin (pb.A r) -> forall k : Nat, (X.obj (L.φ k)).M}
    {σ : Fin (pb.A r) -> Real}
    (htail : SigmaScaleTail (I := I) hd P L pb r x σ)
    {ψ : Nat → Nat} (hψ : StrictMono ψ) :
    SigmaScaleTail (I := I) hd P (L.subseq hψ) pb r
      (fun gamma k => x gamma (ψ k)) σ := by
  filter_upwards [hψ.tendsto_atTop.eventually htail] with n hn
  intro gamma
  exact hn gamma

theorem SigmaScaleTail.exists_field
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X} {D : Real}
    {P : forall k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k)}
    (L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData (X := X) hd D P)
    (pb : hd.PackingBound D) (r : Real)
    {x : Fin (pb.A r) -> forall k : Nat, (X.obj (L.φ k)).M}
    {σ : Fin (pb.A r) -> Real}
    (htail : SigmaScaleTail (I := I) hd P L pb r x σ) :
    ∃ ψ : Nat → Nat, ∃ hψ : StrictMono ψ,
      SigmaScaleField (I := I) hd P (L.subseq hψ) pb r
        (fun gamma k => x gamma (ψ k)) σ := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp htail
  let ψ : Nat → Nat := fun k => k + N
  have hψ : StrictMono ψ := by
    intro k l hkl
    exact Nat.add_lt_add_right hkl N
  refine ⟨ψ, hψ, ?_⟩
  intro gamma k
  exact hN (ψ k) (by simp only [ψ]; omega) gamma

theorem SigmaScaleField.metricCoerciveExpRadius {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X} {D : Real}
    {P : forall k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k)}
    {L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData (X := X) hd D P}
    {pb : hd.PackingBound D} {r : Real}
    {x : Fin (pb.A r) -> forall k : Nat, (X.obj (L.φ k)).M} {σ : Fin (pb.A r) -> Real}
    (hfield : SigmaScaleField (I := I) hd P L pb r x σ)
    (gamma : Fin (pb.A r)) (k : Nat) :
    letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    letI : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) := (X.obj (L.φ k)).t2TangentBundle
    4 * L.lamInf (gamma : Nat) <
      Exponential.GaussLemma.metricCoerciveExpRadius (I := I) (X.obj (L.φ k)).metric (x gamma k) := by
  let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
  let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
  let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
  let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
  let : T2Space (TangentBundle I (X.obj (L.φ k)).M) := (X.obj (L.φ k)).t2TangentBundle
  obtain ⟨hlo, hhi⟩ := hfield gamma k
  have hsc : 0 < Real.sqrt (metricCoerciveConst (I := I) (X.obj (L.φ k)).metric (x gamma k)) :=
    Real.sqrt_pos.mpr (metricCoerciveConst_pos (I := I) (X.obj (L.φ k)).metric (x gamma k))
  have h1 : 4 * L.lamInf (gamma : Nat) /
      Real.sqrt (metricCoerciveConst (I := I) (X.obj (L.φ k)).metric (x gamma k)) <
      expMapC2Radius (I := I) (X.obj (L.φ k)).metric (x gamma k) := lt_of_lt_of_le hlo hhi
  rw [div_lt_iff₀ hsc] at h1
  exact h1.trans_eq (mul_comm _ _)

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalCoordinates.NormalRadiusProfile.sigmaCenterTail
    {hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X}
    {hb : NormalCoordinates.Metric.NormalCoordMetricBounds (I := I) X}
    (h : BoundedGeometry.NormalCoordinates.NormalRadiusProfile hd hb) {D : Real} (hD : 0 < D)
    (h16 : (16 : Real) < h.ratio * D)
    (P : forall k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (hre : hd.RealizesDistance)
    (L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Sequence.NetLimitData (X := X) hd D P)
    (pb : hd.PackingBound D) (r : Real) :
    SigmaScaleTail (I := I) hd P L pb r
      (fun gamma k => seqCenterD hd P L k (gamma : Nat))
      (fun gamma => 8 * L.lamInf (gamma : Nat)) := by
  have hwin : ∀ᶠ n in Filter.atTop, ∀ gamma ∈ Finset.range (pb.A r),
      L.lamInf gamma / 2 ≤
        hd.lambda D (Covering.GoodCovering.Sequence.seqRadius hd D P (L.φ n) gamma) :=
    (Filter.eventually_all_finset _).mpr fun gamma _ =>
      (L.lambda_window hd hD P gamma).mono fun _ hgamma => by
        simpa only [Covering.GoodCovering.Sequence.NetLimitData.lamInf] using hgamma.1
  filter_upwards [hwin] with n hn
  intro gamma
  let : MetricSpace (X.obj (L.φ n)).M := (P (L.φ n)).ms
  have : ProperSpace (X.obj (L.φ n)).M := (P (L.φ n)).proper
  have hx : hd.dist (L.φ n) (seqCenterD hd P L n (gamma : Nat))
      (X.obj (L.φ n)).basepoint ≤
      Covering.GoodCovering.Sequence.seqRadius hd D P (L.φ n) (gamma : Nat) := by
    rw [← CheegerGromov.Pointed.Metric.ProperMetricOn.dist_eq hd hre P (L.φ n),
      ← seqCenterD_dist_eq hd P L n (gamma : Nat)]
  let : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
  let : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
  let : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
  let : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
  let : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
    (X.obj (L.φ n)).t2TangentBundle
  constructor
  · have hhalf : (1 / 2 : Real) ≤ metricCoerciveConst (I := I)
        (X.obj (L.φ n)).metric (seqCenterD hd P L n (gamma : Nat)) :=
      hb.half_le_metricCoerciveConst (L.φ n) (seqCenterD hd P L n (gamma : Nat))
    have hsqrt_half : (1 / 2 : Real) < Real.sqrt (1 / 2 : Real) := by
      have hs := Real.sq_sqrt (by norm_num : (0 : Real) ≤ 1 / 2)
      have hn := Real.sqrt_nonneg (1 / 2 : Real)
      nlinarith
    have hsqrt : (1 / 2 : Real) < Real.sqrt (metricCoerciveConst (I := I)
        (X.obj (L.φ n)).metric (seqCenterD hd P L n (gamma : Nat))) :=
      hsqrt_half.trans_le (Real.sqrt_le_sqrt hhalf)
    have hsc : 0 < Real.sqrt (metricCoerciveConst (I := I)
        (X.obj (L.φ n)).metric (seqCenterD hd P L n (gamma : Nat))) :=
      Real.sqrt_pos.mpr (metricCoerciveConst_pos (I := I)
        (X.obj (L.φ n)).metric (seqCenterD hd P L n (gamma : Nat)))
    have hlam : 0 < L.lamInf (gamma : Nat) :=
      hd.lambda_pos hD (L.rInf (gamma : Nat))
    apply (div_lt_iff₀ hsc).2
    have hfour : (4 : Real) < 8 * Real.sqrt (metricCoerciveConst (I := I)
        (X.obj (L.φ n)).metric (seqCenterD hd P L n (gamma : Nat))) := by
      nlinarith
    calc
      4 * L.lamInf (gamma : Nat) <
          (8 * Real.sqrt (metricCoerciveConst (I := I)
            (X.obj (L.φ n)).metric
              (seqCenterD hd P L n (gamma : Nat)))) *
            L.lamInf (gamma : Nat) :=
        mul_lt_mul_of_pos_right hfour hlam
      _ = (8 * L.lamInf (gamma : Nat)) *
          Real.sqrt (metricCoerciveConst (I := I) (X.obj (L.φ n)).metric
            (seqCenterD hd P L n (gamma : Nat))) := by ring
  · calc
      8 * L.lamInf (gamma : Nat) =
          16 * (L.lamInf (gamma : Nat) / 2) := by ring
      _ ≤ 16 * hd.lambda D
          (Covering.GoodCovering.Sequence.seqRadius hd D P (L.φ n) (gamma : Nat)) :=
        mul_le_mul_of_nonneg_left
          (hn (gamma : Nat) (Finset.mem_range.mpr gamma.isLt)) (by norm_num)
      _ ≤ expMapC2Radius (I := I) (X.obj (L.φ n)).metric
          (seqCenterD hd P L n (gamma : Nat)) :=
        (h.mul_lambda_lt_exp (D := D) (c := 16)
          (R := Covering.GoodCovering.Sequence.seqRadius hd D P (L.φ n) (gamma : Nat)) hD h16 hx).le

end Gluing.CenterMap.Selection
end DifferentialGeometry.Geometry.Compactness.CheegerGromov

module

public import DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.LocalVolume
public import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovNonpositiveLocal
public import DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.ExponentialDecay
public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciOperatorNorm
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.Exponential

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov
namespace BoundedGeometry.InjectivityRadiusDecay

open _root_.Bundle Set _root_.Manifold MeasureTheory _root_.Metric Filter
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal
open DifferentialGeometry.Geometry.ConjugatePoint
open DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius
open DifferentialGeometry.Geometry.Exponential.NormalCoordinates
open DifferentialGeometry.Geometry.Curvature

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (∞ : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M]
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

local instance localCGMeasurableSpaceE : MeasurableSpace E := borel E

local instance localCGBorelSpaceE : BorelSpace E := ⟨rfl⟩

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.riemannianEDistOf_eq_edist
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : RiemannianBundle (fun y : Y.M => TangentSpace I y) := Y.riemBundle (I := I)
    letI : IsRiemannianManifold I Y.M := ⟨fun _ _ => rfl⟩
    ∀ y z : Y.M, riemannianEDistOf (I := I) Y.metric y z = edist y z := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) := Y.riemBundle (I := I)
  let : IsRiemannianManifold I Y.M := ⟨fun _ _ => rfl⟩
  intro y z
  rw [IsRiemannianManifold.out (I := I)]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem normSq0S_metricRm04At_le_curvDerivNorm
    (g : SmoothRiemannianMetric I M) (x : M) :
    Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 4
        (metricRm04At (I := I) (M := M) g x)) ≤
      CurvatureOperator.Derivatives.curvDerivNorm (I := I) 0 g x := by
  have h0 : CurvatureOperator.Derivatives.curvCovDeriv (I := I) (M := M) g 0 = metricRm04 (I := I) (M := M) g := rfl
  rw [CurvatureOperator.Derivatives.curvDerivNorm, CurvatureOperator.Derivatives.curvDerivNormSq, h0, metricRm04_apply]

theorem exists_pos_injectivity_radius_on_ball
    (X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : CheegerGromov.Pointed.SeqMetricComplete (I := I) X)
    (hconn : ∀ k : Nat,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (base : CheegerGromov.Pointed.Bounds.BaseInjBound (I := I) X)
    (A : ℝ) (hA : 0 < A)
    (K : ℝ) (hK : 0 ≤ K)
    (hrm : ∀ k : Nat,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (X.obj k).M := (X.obj k).t2
      letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
      ∀ y : (X.obj k).M,
        edist (X.obj k).basepoint y ≤ ENNReal.ofReal (2 * A + 3) →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (X.obj k).metric y 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At (I := I)
            (M := (X.obj k).M) (X.obj k).metric y)) ≤ K)
    (hpull : ∀ k : Nat,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
      letI : T2Space (X.obj k).M := (X.obj k).t2
      letI : T2Space (TangentBundle I (X.obj k).M) := (X.obj k).t2TangentBundle
      letI : RiemannianBundle (fun y : (X.obj k).M => TangentSpace I y) :=
        (X.obj k).riemBundle (I := I)
      letI : (y : (X.obj k).M) → InnerProductSpace ℝ (TangentSpace I y) :=
        (X.obj k).riemInner (I := I)
      letI : IsContinuousRiemannianBundle E
          (fun y : (X.obj k).M => TangentSpace I y) :=
        (X.obj k).riemBundle_cont (I := I)
      letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
      letI : CompleteSpace (X.obj k).M :=
        CheegerGromov.Pointed.MetricComplete.complete (I := I) (X.obj k) (hcomplete.complete k)
      letI : IsRiemannianManifold I (X.obj k).M := ⟨fun _ _ => rfl⟩
      ∀ (x : (X.obj k).M)
        (hEnorm : ∀ (y : (X.obj k).M) (w : TangentSpace I y),
          ‖w‖ₑ = ENNReal.ofReal (Real.sqrt ((X.obj k).metric.inner y w w)))
        (q R : ℝ), 0 ≤ q → 0 < R →
        (∀ z, z ∈ Metric.ball (0 : E) R → z ≠ 0 →
          ∀ t, t ∈ Set.Ioo (0 : ℝ) 1 →
            ¬ IsConjVec (I := I) (X.obj k).metric hEnorm x
              ((t • normalFrame (I := I) (X.obj k).metric x z : TangentSpace I x) : E)) →
        Comparison.BonnetMyers.ricciBoundedBelowOn (I := I) (X.obj k).metric
          {y : (X.obj k).M | riemannianEDist I x y < ENNReal.ofReal R}
          (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2)) →
        intrinsicPullVol (I := I) (X.obj k).metric hEnorm x R ≤
          (MeasureTheory.volume : MeasureTheory.Measure E).toSphere Set.univ *
            ENNReal.ofReal (Comparison.Volume.Bishop.hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R)) :
    ∃ rho : ℝ, 0 < rho ∧
      ∀ k : Nat,
        letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
        letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
        ∀ x : (X.obj k).M,
          edist (X.obj k).basepoint x ≤ ENNReal.ofReal A →
            CheegerGromov.Pointed.Bounds.HasInjRadiusAt (I := I) (X.obj k) x rho := by
  obtain ⟨a, C, ha, hC, hdec⟩ :=
    exists_exponential_injectivityRadius_lower_bound (I := I) X hcomplete hconn base A hA K hK hrm hpull
  refine ⟨a * (min base.ρ 1) ^ Module.finrank ℝ E * Real.exp (-C * A), ?_, ?_⟩
  · exact mul_pos (mul_pos ha (pow_pos (lt_min base.pos one_pos) _)) (Real.exp_pos _)
  · intro k
    let : TopologicalSpace (X.obj k).M := (X.obj k).topology
    let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
    intro x hx
    have hDleA : (edist (X.obj k).basepoint x).toReal ≤ A :=
      ENNReal.toReal_le_of_le_ofReal hA.le hx
    refine (hdec k x hx).mono ?_ ?_
    · exact mul_pos (mul_pos ha (pow_pos (lt_min base.pos one_pos) _)) (Real.exp_pos _)
    · have hmono : Real.exp (-C * A) ≤ Real.exp (-C * (edist (X.obj k).basepoint x).toReal) :=
        Real.exp_le_exp.mpr (by nlinarith [hC, hDleA])
      exact mul_le_mul_of_nonneg_left hmono
        (mul_nonneg ha.le (pow_nonneg (lt_min base.pos one_pos).le _))

theorem exists_uniform_injectivity_radius_on_ball_of_local_jets
    (X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : CheegerGromov.Pointed.SeqMetricComplete (I := I) X)
    (hconn : ∀ k : Nat,
      let _ : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (hinj : CheegerGromov.Pointed.Bounds.BaseInjBound (I := I) X)
    (hjets : ∀ A : Real, 0 < A → ∀ p : Nat, ∃ C : Real, 0 ≤ C ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
        let _ : ChartedSpace H (X.obj i).M := (X.obj i).charted
        let _ : IsManifold I ∞ (X.obj i).M := (X.obj i).smooth
        let _ : T2Space (X.obj i).M := (X.obj i).t2
        let _ : SigmaCompactSpace (X.obj i).M := (X.obj i).sigmaCompact
        ∀ x : (X.obj i).M,
          riemannianEDistOf (I := I) (X.obj i).metric (X.obj i).basepoint x ≤
            ENNReal.ofReal A → CurvatureOperator.Derivatives.curvDerivNorm (I := I) p (X.obj i).metric x ≤ C)
    (A : Real) (hA : 0 < A) :
    ∃ ρ : Real, 0 < ρ ∧ ∀ᶠ i in atTop,
      let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
      let _ : EMetricSpace (X.obj i).M := (X.obj i).emetricSpace (I := I)
      ∀ x : (X.obj i).M,
        edist (X.obj i).basepoint x ≤ ENNReal.ofReal A →
          CheegerGromov.Pointed.Bounds.HasInjRadiusAt (I := I) (X.obj i) x ρ := by
  classical
  obtain ⟨C, hC, hbound⟩ := hjets (2 * A + 3) (by linarith) 0
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hbound
  let σ : Nat → Nat := fun k => N + k
  let X' := X.subseq σ
  have hcomplete' : CheegerGromov.Pointed.SeqMetricComplete (I := I) X' := hcomplete.subseq σ
  have hconn' : ∀ k : Nat,
      let _ : TopologicalSpace (X'.obj k).M := (X'.obj k).topology
      ConnectedSpace (X'.obj k).M := CheegerGromov.Pointed.PointedRiemannianSeq.connected_subseq hconn σ
  have hinj' : CheegerGromov.Pointed.Bounds.BaseInjBound (I := I) X' := hinj.subseq σ
  have hrm' : ∀ k : Nat,
      letI : TopologicalSpace (X'.obj k).M := (X'.obj k).topology
      letI : ChartedSpace H (X'.obj k).M := (X'.obj k).charted
      letI : IsManifold I ∞ (X'.obj k).M := (X'.obj k).smooth
      letI : T2Space (X'.obj k).M := (X'.obj k).t2
      letI : EMetricSpace (X'.obj k).M := (X'.obj k).emetricSpace (I := I)
      ∀ y : (X'.obj k).M,
        edist (X'.obj k).basepoint y ≤ ENNReal.ofReal (2 * A + 3) →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (X'.obj k).metric y 4
          (metricRm04At (I := I) (M := (X'.obj k).M) (X'.obj k).metric y)) ≤ C := by
    intro k
    let : TopologicalSpace (X'.obj k).M := (X'.obj k).topology
    let : ChartedSpace H (X'.obj k).M := (X'.obj k).charted
    let : IsManifold I ∞ (X'.obj k).M := (X'.obj k).smooth
    let : T2Space (X'.obj k).M := (X'.obj k).t2
    let : SigmaCompactSpace (X'.obj k).M := (X'.obj k).sigmaCompact
    let : EMetricSpace (X'.obj k).M := (X'.obj k).emetricSpace (I := I)
    intro y hy
    have hy' : riemannianEDistOf (I := I) (X'.obj k).metric
        (X'.obj k).basepoint y ≤ ENNReal.ofReal (2 * A + 3) := by
      rw [CheegerGromov.Pointed.PointedRiemannianManifold.riemannianEDistOf_eq_edist (I := I) (X'.obj k)]
      exact hy
    have hjet := hN (σ k) (Nat.le_add_right N k) y hy'
    exact (normSq0S_metricRm04At_le_curvDerivNorm (I := I)
      (X'.obj k).metric y).trans hjet
  have hpull' : ∀ k : Nat,
      letI : TopologicalSpace (X'.obj k).M := (X'.obj k).topology
      letI : ChartedSpace H (X'.obj k).M := (X'.obj k).charted
      letI : IsManifold I ∞ (X'.obj k).M := (X'.obj k).smooth
      letI : SigmaCompactSpace (X'.obj k).M := (X'.obj k).sigmaCompact
      letI : T2Space (X'.obj k).M := (X'.obj k).t2
      letI : T2Space (TangentBundle I (X'.obj k).M) := (X'.obj k).t2TangentBundle
      letI : RiemannianBundle (fun y : (X'.obj k).M => TangentSpace I y) :=
        (X'.obj k).riemBundle (I := I)
      letI : (y : (X'.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
        (X'.obj k).riemInner (I := I)
      letI : IsContinuousRiemannianBundle E
          (fun y : (X'.obj k).M => TangentSpace I y) := (X'.obj k).riemBundle_cont (I := I)
      letI : EMetricSpace (X'.obj k).M := (X'.obj k).emetricSpace (I := I)
      letI : CompleteSpace (X'.obj k).M :=
        CheegerGromov.Pointed.MetricComplete.complete (I := I) (X'.obj k) (hcomplete'.complete k)
      letI : IsRiemannianManifold I (X'.obj k).M := ⟨fun _ _ => rfl⟩
      ∀ (x : (X'.obj k).M)
        (hEnorm : ∀ (y : (X'.obj k).M) (w : TangentSpace I y),
          ‖w‖ₑ = ENNReal.ofReal (Real.sqrt ((X'.obj k).metric.inner y w w)))
        (q R : Real), 0 ≤ q → 0 < R →
        (∀ z, z ∈ Metric.ball (0 : E) R → z ≠ 0 →
          ∀ t, t ∈ Set.Ioo (0 : Real) 1 →
            ¬ IsConjVec (I := I) (X'.obj k).metric hEnorm x
              ((t • normalFrame (I := I) (X'.obj k).metric x z : TangentSpace I x) : E)) →
        Comparison.BonnetMyers.ricciBoundedBelowOn (I := I) (X'.obj k).metric
          {y : (X'.obj k).M | riemannianEDist I x y < ENNReal.ofReal R}
          (-(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2)) →
        intrinsicPullVol (I := I) (X'.obj k).metric hEnorm x R ≤
          (MeasureTheory.volume : MeasureTheory.Measure E).toSphere Set.univ *
            ENNReal.ofReal (Comparison.Volume.Bishop.hyperbolicRadialVolume q (Module.finrank Real E - 1) R) := by
    intro k
    let : TopologicalSpace (X'.obj k).M := (X'.obj k).topology
    let : ChartedSpace H (X'.obj k).M := (X'.obj k).charted
    let : IsManifold I ∞ (X'.obj k).M := (X'.obj k).smooth
    let : SigmaCompactSpace (X'.obj k).M := (X'.obj k).sigmaCompact
    let : T2Space (X'.obj k).M := (X'.obj k).t2
    let : T2Space (TangentBundle I (X'.obj k).M) := (X'.obj k).t2TangentBundle
    let : RiemannianBundle (fun y : (X'.obj k).M => TangentSpace I y) :=
      (X'.obj k).riemBundle (I := I)
    let : (y : (X'.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
      (X'.obj k).riemInner (I := I)
    let : IsContinuousRiemannianBundle E
        (fun y : (X'.obj k).M => TangentSpace I y) := (X'.obj k).riemBundle_cont (I := I)
    let : EMetricSpace (X'.obj k).M := (X'.obj k).emetricSpace (I := I)
    let : CompleteSpace (X'.obj k).M :=
      CheegerGromov.Pointed.MetricComplete.complete (I := I) (X'.obj k) (hcomplete'.complete k)
    let : IsRiemannianManifold I (X'.obj k).M := ⟨fun _ _ => rfl⟩
    intro x hEnorm q R hq hR hno hRic
    exact intrinsicPullVol_le_hyperbolic_of_ricciBoundedBelowOn
      (I := I) (X'.obj k).metric hEnorm x hq hR hno hRic
  obtain ⟨ρ, hρ, hdec⟩ :=
    exists_pos_injectivity_radius_on_ball (I := I) X' hcomplete' hconn' hinj' A hA C hC hrm' hpull'
  refine ⟨ρ, hρ, ?_⟩
  refine Filter.eventually_atTop.mpr ⟨N, fun i hi => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  exact hdec k

end BoundedGeometry.InjectivityRadiusDecay
end DifferentialGeometry.Geometry.Compactness.CheegerGromov

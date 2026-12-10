module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Defs
public import DifferentialGeometry.Analysis.Integration.Integral.ParametricIntervalContinuity

public section

set_option autoImplicit false

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Filter Function MeasureTheory Set
open scoped ContDiff _root_.Manifold _root_.Topology Interval

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem lRegularizedLagrangian_continuousOn_carrier
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (alpha : ℝ → M)
    (halpha : ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 alpha) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦ lRegularizedLagrangian S q.1 alpha q.2)
      {q : ℝ × ℝ | q.1 - q.2 ^ 2 ∈ D.carrier} := by
  let U : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 - q.2 ^ 2 ∈ D.carrier}
  let P := {q : ℝ × ℝ // q ∈ U}
  let timeLift : P → {t : ℝ // t ∈ D.carrier} := fun q ↦ ⟨q.1.1 - q.1.2 ^ 2, q.2⟩
  let velocityLift : P → TangentBundle I M := fun q ↦
    ⟨alpha q.1.2, DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha q.1.2⟩
  have htime : Continuous timeLift := by
    exact (((continuous_fst.comp continuous_subtype_val).sub
      ((continuous_snd.comp continuous_subtype_val).pow 2)).subtype_mk _)
  have hvel : Continuous velocityLift := by
    exact
      (DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.continuous_tangentMap_unitLift
        (I := I) (M := M) (n := (1 : WithTop ℕ∞)) (by simp) halpha).comp
        (continuous_snd.comp continuous_subtype_val)
  have hbase : Continuous (fun q : P ↦ alpha q.1.2) :=
    halpha.continuous.comp (continuous_snd.comp continuous_subtype_val)
  have hquad :=
    DifferentialGeometry.Geometry.Metric.Family.metricTimeBundleQuad_cont_of_metricFamilySmoothOn
      (I := I) (M := M) S.metric hS.smoothMetric
      (K := D.carrier) (fun _ ht ↦ ht)
  have hkin0 := hquad.comp (htime.prodMk hvel)
  have hkin : Continuous (fun q : P ↦
      (S.metric (q.1.1 - q.1.2 ^ 2)).inner (alpha q.1.2)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha q.1.2)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha q.1.2)) := by
    have heq : (DifferentialGeometry.metricTimeBundleQuad
        (I := I) S.metric D.carrier ∘ fun q : P ↦
          (timeLift q, velocityLift q)) = fun q : P ↦
        (S.metric (q.1.1 - q.1.2 ^ 2)).inner (alpha q.1.2)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha q.1.2)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha q.1.2) := by
      funext q
      rfl
    rw [heq] at hkin0
    exact hkin0
  let hSc : ScalarContinuousOn (I := I) (M := M) S D := ⟨hS.scalarCont⟩
  have hscalar := hSc.continuous_subtype.comp (htime.prodMk hbase)
  have hlag : Continuous (fun q : P ↦
      (1 / 2 : ℝ) *
          (S.metric (q.1.1 - q.1.2 ^ 2)).inner (alpha q.1.2)
            (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha q.1.2)
            (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha q.1.2) +
        2 * q.1.2 ^ 2 * S.scalar (q.1.1 - q.1.2 ^ 2) (alpha q.1.2)) :=
    continuous_const.mul hkin |>.add
      ((continuous_const.mul
        ((continuous_snd.comp continuous_subtype_val).pow 2)).mul hscalar)
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : U.domRestrict (fun q : ℝ × ℝ ↦
      lRegularizedLagrangian S q.1 alpha q.2) = fun q : P ↦
        (1 / 2 : ℝ) *
            (S.metric (q.1.1 - q.1.2 ^ 2)).inner (alpha q.1.2)
              (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha q.1.2)
              (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha q.1.2) +
          2 * q.1.2 ^ 2 * S.scalar (q.1.1 - q.1.2 ^ 2) (alpha q.1.2) := by
    funext q
    rfl
  change Continuous (U.domRestrict (fun q : ℝ × ℝ ↦
    lRegularizedLagrangian S q.1 alpha q.2))
  rw [heq]
  exact hlag

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem lRegularizedAction_continuousWithinAt_of_carrier
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (hdown : ∀ {x y : ℝ}, y ∈ D.carrier → x ≤ y → x ∈ D.carrier)
    (T a b : ℝ)
    (hslab : ∀ s ∈ [[a, b]], T - s ^ 2 ∈ D.carrier)
    (alpha : ℝ → M)
    (halpha : ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 alpha) :
    ContinuousWithinAt (fun R ↦ lRegularizedAction S R alpha a b) (Set.Iic T) T := by
  have hlag := lRegularizedLagrangian_continuousOn_carrier
    (I := I) (M := M) (D := D) S hS alpha halpha
  refine intervalIntegral.continuousWithinAt_of_continuousOn_Iic_prod
    (F := fun R s => lRegularizedLagrangian S R alpha s) ?_
  exact hlag.mono (by
    intro q hq
    have hq1 : q.1 ≤ T := hq.1
    exact hdown (hslab q.2 hq.2) (by linarith [hq1, sq_nonneg q.2]))

end DifferentialGeometry.RicciFlow.Perelman

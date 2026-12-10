module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.ObservedComparisonRecord
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Regularity
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Analysis.Matrix.Continuity
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Self
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
public import DifferentialGeometry.Geometry.Metric.Sphere.Isometry.KillingHopf
import all DifferentialGeometry.Geometry.Metric.Sphere.Isometry.KillingHopf

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open Bundle Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Coordinates
open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.Operator
open scoped Topology ENNReal Manifold ContDiff

namespace DifferentialGeometry.RicciFlow

universe u

open DifferentialGeometry.Topology.Manifold.Background
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Metric.Convergence (metricDerivNorm metricQuadFormDiff_le_metricDerivNorm)
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds (metricCovDerivNorm)
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative (covNorm_le_add covNorm_self_succ)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] in
theorem ricciNorm_ge_scalar_sq_div_finrank [NeZero (Module.finrank ℝ E)]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ) (x : M) :
    (1 / (Module.finrank ℝ E : ℝ)) * S.scalar t x ^ 2 ≤
      DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S t x := by
  classical
  let : Nonempty (CoordinateIdx (𝕜 := ℝ) E) :=
    ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
  let basis := coordinateFrameAtToBasis (I := I) x
  let gInv := fun k l => MetricCompatibility.inverseMetricFlatModelInChartComponent
    (I := I) (S.metric t) x k l (extChartAt I x x)
  have hinv : MetricInverseInBasis (I := I) (S.metric t) x basis gInv :=
    MetricCompatibility.inverseMetricFlatModelInChart_metricInverseInBasis_center (I := I) (S.metric t) x
  have h := metricTracePair_sq_div_finrank_le_normSq
    (I := I) (S.metric t) basis gInv hinv (S.ricci t x)
  rw [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar_apply]
  simpa only [CoordinateIdx, Fintype.card_fin, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, DifferentialGeometry.Geometry.Metric.Family.ricciNorm] using h

omit [SigmaCompactSpace M] in
theorem scalarEvolutionEquationOn_of_isSolutionOn
    [I.Boundaryless]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) :
    ScalarEvolutionEquationOn (D := D) S.scalar
      (fun t x => Family.laplacianAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t (S.scalar t) x)
      (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) :=
  scalar_evolution_of_smooth_solution (I := I) (M := M) S
    (smoothOfSolution (I := I) S hS) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) (fun _ => rfl) (fun _ => rfl)

omit [SigmaCompactSpace M] in
theorem scalarRegularity_of_isSolutionOn
    [I.Boundaryless]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    (T n c0 : ℝ) (K : NNReal)
    (hsubset : ∀ t : ℝ, t ∈ Set.Icc 0 T → t ∈ D.carrier)
    (hmetric : ∀ t : ℝ, t ∈ Set.Icc 0 T → G.metric t = S.metric t)
    (hden : ∀ t : ℝ, t ∈ Set.Icc 0 T → 1 - (2 / n) * c0 * t ≠ 0) :
    ScalarLowerBoundWeakMaximumPrincipleRegularity (I := I) G T n c0 S.scalar K :=
  scalarRegularityOfSmooth (I := I) (M := M) S (smoothOfSolution (I := I) S hS) G T n c0 K
    hsubset hmetric hden

end

theorem scalarLowerBarrier_neg {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    -3 / (2 * (t + c)) < 0 := by
  have hpos : 0 < 2 * (t + c) := by linarith
  exact div_neg_of_neg_of_pos (by norm_num) hpos

theorem scalarLowerBarrier_le_on_slab
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    {a s c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeModel) (M := P.Carrier))
    (hS : IsSolutionOn (I := ThreeModel) (M := P.Carrier) S D)
    (hcarrier : Set.Ico a s ⊆ D.carrier) (hregD : Set.Ioo a s ⊆ D.regular)
    (hinit : ∀ x : P.Carrier, -3 / (2 * (a + c)) ≤ metricScalarAt (S.metric a) x)
    {t : ℝ} (ht : t ∈ Set.Ico a s) (x : P.Carrier) :
    -3 / (2 * (t + c)) ≤ metricScalarAt (S.metric t) x := by
  rcases eq_or_lt_of_le ht.1 with hta | hat
  · rw [← hta]; exact hinit x
  · have hpos : 0 < a + c := by linarith [ha, hc]
    let c0 : ℝ := -3 / (2 * (a + c))
    let S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeModel) (M := P.Carrier) := S.timeShift a
    have hS' : IsSolutionOn (I := ThreeModel) (M := P.Carrier) S' (D.timeShift a) :=
      isSolutionOn_timeShift hS a
    have hTpos : 0 < t - a := by linarith
    have hslab : Set.Icc 0 (t - a) ⊆ (D.timeShift a).carrier := by
      intro u hu
      exact hcarrier ⟨by linarith [hu.1], by linarith [hu.2, ht.2]⟩
    have hregular : ∀ u : ℝ, u ∈ Set.Icc 0 (t - a) → 0 < u →
        u ∈ (D.timeShift a).regular := by
      intro u hu hu0
      exact hregD ⟨by linarith, by linarith [hu.2, ht.2]⟩
    have hden : ∀ u : ℝ, u ∈ Set.Icc 0 (t - a) → 0 < 1 - (2 / 3 : ℝ) * c0 * u := by
      intro u hu
      have h1 : (2 / 3 : ℝ) * c0 = -(1 / (a + c)) := by
        have h1def : c0 = -3 / (2 * (a + c)) := rfl
        rw [h1def]
        field_simp
      rw [h1]
      have h2 : 1 - -(1 / (a + c)) * u = 1 + u / (a + c) := by ring
      rw [h2]
      have : 0 ≤ u / (a + c) := div_nonneg hu.1 hpos.le
      linarith
    have hcont_scalar : ContinuousOn (fun p : ℝ × P.Carrier => S'.scalar p.1 p.2)
        (spacetimeSlab (M := P.Carrier) (t - a)) :=
      hS'.scalarCont.mono (Set.prod_mono hslab Set.Subset.rfl)
    have hcont_barrier : ContinuousOn (DifferentialGeometry.RicciFlow.scalarLowerBarrier 3 c0)
        (Set.Icc 0 (t - a)) := by
      have hden_cont : ContinuousOn (fun u : ℝ => 1 - (2 / 3 : ℝ) * c0 * u)
          (Set.Icc 0 (t - a)) := by fun_prop
      have hne : ∀ u ∈ Set.Icc 0 (t - a), 1 - (2 / 3 : ℝ) * c0 * u ≠ 0 :=
        fun u hu => ne_of_gt (hden u hu)
      unfold DifferentialGeometry.RicciFlow.scalarLowerBarrier
      exact (continuousOn_const (c := c0)).div hden_cont hne
    obtain ⟨K, hK⟩ := exists_scalarLowerReaction_lipschitzOn_valueSet 3 (t - a) S'.scalar
      (DifferentialGeometry.RicciFlow.scalarLowerBarrier 3 c0)
      (scalarWeakMaximumPrincipleValueSet_isCompact (M := P.Carrier) (t - a) S'.scalar
        (DifferentialGeometry.RicciFlow.scalarLowerBarrier 3 c0) hcont_scalar hcont_barrier)
    have hreg : ScalarLowerBoundWeakMaximumPrincipleRegularity (I := ThreeModel) (DifferentialGeometry.Geometry.Metric.Family.flowG S')
        (t - a) 3 c0 S'.scalar K :=
      scalarRegularity_of_isSolutionOn (D := D.timeShift a) S' hS' (DifferentialGeometry.Geometry.Metric.Family.flowG S') (t - a) 3 c0 K
        hslab (fun _ _ => rfl) (fun u hu => ne_of_gt (hden u hu))
    have hevol : ScalarEvolutionEquationOn (D := D.timeShift a) S'.scalar
        (fun u y => Family.laplacianAt (I := ThreeModel) (DifferentialGeometry.Geometry.Metric.Family.flowG S') u (S'.scalar u) y)
        (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := ThreeModel) S') :=
      scalarEvolutionEquationOn_of_isSolutionOn (D := D.timeShift a) S' hS'
    have hlap : ScalarLaplacianRealizesHeatOperatorOn (I := ThreeModel) (DifferentialGeometry.Geometry.Metric.Family.flowG S') (t - a)
        S'.scalar
        (fun u y => Family.laplacianAt (I := ThreeModel) (DifferentialGeometry.Geometry.Metric.Family.flowG S') u (S'.scalar u) y) :=
      ScalarLaplacianRealizesHeatOperatorOn.of_laplacianAt (fun _ _ _ => rfl)
    have hricci : ∀ u : ℝ, u ∈ Set.Icc 0 (t - a) → ∀ y : P.Carrier,
        (1 / 3 : ℝ) * (S'.scalar u y) ^ 2 ≤ DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := ThreeModel) S' u y := by
      intro u _ y
      have hfr : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
      have h := ricciNorm_ge_scalar_sq_div_finrank S' u y
      simpa [hfr] using h
    have hinit' : InitialScalarLowerBound (M := P.Carrier) S'.scalar c0 := by
      intro y
      have h0 : S'.scalar 0 y = metricScalarAt (S.metric a) y := by
        change metricScalarAt (S.metric (0 + a)) y = metricScalarAt (S.metric a) y
        rw [zero_add]
      rw [h0]
      exact hinit y
    have hF_lip : ∀ u : ℝ, u ∈ Set.Icc 0 (t - a) →
        LipschitzOnWith K (fun b : ℝ => scalarLowerReaction 3 b)
          (DifferentialGeometry.Analysis.Parabolic.scalarWeakMaximumPrincipleValueSet
            (M := P.Carrier) (t - a) S'.scalar
            (DifferentialGeometry.RicciFlow.scalarLowerBarrier 3 c0)) :=
      fun u hu => hK u hu
    have hmain := scalar_curvature_lower_bound_of_scalarEvolution_of_regularity
      (I := ThreeModel) (M := P.Carrier) (D := D.timeShift a) (DifferentialGeometry.Geometry.Metric.Family.flowG S')
      (t - a) 3 c0 hTpos (by norm_num : (3 : ℝ) ≠ 0)
      S'.scalar
      (fun u y => Family.laplacianAt (I := ThreeModel) (DifferentialGeometry.Geometry.Metric.Family.flowG S') u (S'.scalar u) y)
      (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := ThreeModel) S') K
      hslab hregular hden hreg hevol hlap hricci hinit' hF_lip
    have hb := hmain (t - a) ⟨by linarith, le_rfl⟩ x
    have hbar : DifferentialGeometry.RicciFlow.scalarLowerBarrier 3 c0 (t - a) =
        -3 / (2 * (t + c)) := by
      have h := DifferentialGeometry.RicciFlow.Extinction.Families.scalarLowerBarrier_three_neg_inv
        (c := a + c) (t := t - a) hpos.ne' (by linarith)
      have harg : t - a + (a + c) = t + c := by ring
      rw [harg] at h
      simpa only [c0] using h
    have hval : S'.scalar (t - a) x = metricScalarAt (S.metric t) x := by
      change metricScalarAt (S.metric (t - a + a)) x = metricScalarAt (S.metric t) x
      rw [sub_add_cancel]
    rw [hbar, hval] at hb
    exact hb

end DifferentialGeometry.RicciFlow

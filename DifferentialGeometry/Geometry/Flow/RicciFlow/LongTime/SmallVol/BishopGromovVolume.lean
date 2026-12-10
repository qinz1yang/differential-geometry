module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
public import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.LocalBallRatio
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Analysis.Matrix.Continuity
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimitData

public section

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem vol_ball_ge_of_nonround_witness_wide {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {x : P.Carrier} {eps C1 C2 K : ℝ} (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 x)
    (hnr : W.alternative.requiresVolume) (hK : 0 ≤ K)
    (hRic : ∀ y ∈ riemannianBallOf g x (2 * C1 / Real.sqrt (metricScalarAt g x)),
      ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        -(2 * K * metricScalarAt g x) * g.inner y v v ≤ ricciTensor (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) g y v v)
    {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ 2 * C1 / Real.sqrt (metricScalarAt g x)) :
    ENNReal.ofReal (Real.exp (-(4 * C1 * Real.sqrt K)) / (64 * C1 ^ 3 * C2) * ρ ^ 3) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier g (riemannianBallOf g x ρ) := by
  set Q := metricScalarAt g x with hQdef
  have hQ : 0 < Q := W.Q_pos
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hsq : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ.le
  have hC2 : 1 ≤ C2 := W.one_le_comparison_constant
  have hC2pos : 0 < C2 := zero_lt_one.trans_le hC2
  have hC1 : 1 ≤ C1 := by
    have h := W.radius_lower.trans W.radius_upper
    rw [← one_div, div_le_div_iff_of_pos_right hsQ] at h
    exact h
  have hC1pos : 0 < C1 := zero_lt_one.trans_le hC1
  set R : ℝ := 2 * C1 / Real.sqrt Q with hR
  have hRpos : 0 < R := by positivity
  have hdomain : W.domain.carrier ⊆ riemannianBallOf g x R := by
    refine W.inside_ball.trans (riemannianBallOf_mono g x ?_)
    have h := W.radius_upper
    rw [hR, mul_div_assoc]
    linarith
  have hvolR : ENNReal.ofReal (C2⁻¹ / (Q * Real.sqrt Q)) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier g (riemannianBallOf g x R) :=
    (W.volume hnr).trans (measure_mono hdomain)
  have hdim : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp
  have hq : 0 ≤ Real.sqrt K * Real.sqrt Q := by positivity
  have hcoef : ((Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace - 1 : ℕ) : ℝ) * (Real.sqrt K * Real.sqrt Q) ^ 2 =
      2 * K * Q := by
    rw [hdim, mul_pow, Real.sq_sqrt hK, Real.sq_sqrt hQ.le]
    norm_num
    ring
  have hRic' : ∀ y ∈ riemannianBallOf g x R, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
      -(((Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace - 1 : ℕ) : ℝ) * (Real.sqrt K * Real.sqrt Q) ^ 2) *
          g.inner y v v ≤ ricciTensor (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) g y v v := by
    intro y hy v
    rw [hcoef]
    exact hRic y hy v
  have hmain :=
    DifferentialGeometry.Geometry.Comparison.Volume.Bishop.riemannianBallOf_volume_ratio_ge_of_ricci_lower g
      (RiemannianMetricComplete.of_compact g) x hq hρ hρR hRic'
  rw [hdim] at hmain
  have h31 : ((3 - 1 : ℕ) : ℝ) = 2 := by norm_num
  rw [h31] at hmain
  have hexp : Real.sqrt K * Real.sqrt Q * 2 * R = 4 * C1 * Real.sqrt K := by
    rw [hR]
    field_simp
    ring
  have hQs : Q * Real.sqrt Q = Real.sqrt Q ^ 3 :=
    calc Q * Real.sqrt Q = Real.sqrt Q ^ 2 * Real.sqrt Q := by rw [hsq]
      _ = Real.sqrt Q ^ 3 := by ring
  have hid : Real.exp (-(Real.sqrt K * Real.sqrt Q * 2 * R)) * (ρ / (2 * R)) ^ 3 *
      (C2⁻¹ / (Q * Real.sqrt Q)) =
        Real.exp (-(4 * C1 * Real.sqrt K)) / (64 * C1 ^ 3 * C2) * ρ ^ 3 := by
    rw [hexp, hQs, hR]
    field_simp
    ring
  have hA : 0 ≤ Real.exp (-(Real.sqrt K * Real.sqrt Q * 2 * R)) * (ρ / (2 * R)) ^ 3 := by
    positivity
  calc ENNReal.ofReal (Real.exp (-(4 * C1 * Real.sqrt K)) / (64 * C1 ^ 3 * C2) * ρ ^ 3)
      = ENNReal.ofReal (Real.exp (-(Real.sqrt K * Real.sqrt Q * 2 * R)) * (ρ / (2 * R)) ^ 3) *
          ENNReal.ofReal (C2⁻¹ / (Q * Real.sqrt Q)) := by
        rw [← ENNReal.ofReal_mul hA, hid]
    _ ≤ ENNReal.ofReal (Real.exp (-(Real.sqrt K * Real.sqrt Q * 2 * R)) * (ρ / (2 * R)) ^ 3) *
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier g (riemannianBallOf g x R) :=
        mul_le_mul' le_rfl hvolR
    _ ≤ riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier g (riemannianBallOf g x ρ) := hmain

theorem vol_ball_ge_of_nonround_witness {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {x : P.Carrier} {eps C1 C2 K : ℝ} (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 x)
    (hnr : W.alternative.requiresVolume) (hK : 0 ≤ K)
    (hRic : ∀ y ∈ riemannianBallOf g x (2 * C1 / Real.sqrt (metricScalarAt g x)),
      ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        -(2 * K * metricScalarAt g x) * g.inner y v v ≤ ricciTensor (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) g y v v)
    {ρ : ℝ} (hρ : 0 < ρ) (hρQ : ρ ≤ (Real.sqrt (metricScalarAt g x))⁻¹) :
    ENNReal.ofReal (Real.exp (-(4 * C1 * Real.sqrt K)) / (64 * C1 ^ 3 * C2) * ρ ^ 3) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier g (riemannianBallOf g x ρ) := by
  have hsQ : 0 < Real.sqrt (metricScalarAt g x) := Real.sqrt_pos.mpr W.Q_pos
  have hC1 : 1 ≤ C1 := by
    have h := W.radius_lower.trans W.radius_upper
    rw [← one_div, div_le_div_iff_of_pos_right hsQ] at h
    exact h
  refine vol_ball_ge_of_nonround_witness_wide W hnr hK hRic hρ (hρQ.trans ?_)
  rw [inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by linarith) hsQ.le

theorem not_requiresVolume_of_round {M : Type u} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M} {eps C : ℝ} {x : M} {U : Set M}
    (whole : U = connectedComponent x) (data : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialRoundComponent g eps x U) :
    ¬ (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.round (C := C) whole data).requiresVolume :=
  id

theorem exists_kappa_ballVolume_of_nonround_witness {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {g : P.Metric} {x : P.Carrier} {eps C1 C2 K : ℝ} (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 x)
    (hnr : W.alternative.requiresVolume) (hK : 0 ≤ K)
    (hRic : ∀ y ∈ riemannianBallOf g x (2 * C1 / Real.sqrt (metricScalarAt g x)),
      ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        -(2 * K * metricScalarAt g x) * g.inner y v v ≤ ricciTensor (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) g y v v) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ (Real.sqrt (metricScalarAt g x))⁻¹ →
      ENNReal.ofReal (κ * ρ ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume g x ρ := by
  have hC1 : 1 ≤ C1 := by
    have hsQ : 0 < Real.sqrt (metricScalarAt g x) := Real.sqrt_pos.mpr W.Q_pos
    have h := W.radius_lower.trans W.radius_upper
    rw [← one_div, div_le_div_iff_of_pos_right hsQ] at h
    exact h
  have hC2 : 1 ≤ C2 := W.one_le_comparison_constant
  refine ⟨Real.exp (-(4 * C1 * Real.sqrt K)) / (64 * C1 ^ 3 * C2), by positivity, ?_⟩
  intro ρ hρ hρQ
  exact vol_ball_ge_of_nonround_witness W hnr hK hRic hρ hρQ

end DifferentialGeometry.RicciFlow.LongTime

import DifferentialGeometry.Geometry.Comparison.Volume.Intrinsic.Gronwall
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.BallChart
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Jacobi
import DifferentialGeometry.Geometry.Comparison.Jacobi.FrameBounds
import DifferentialGeometry.Geometry.Comparison.Jacobi.LocalDiffeomorphism

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Bundle Set _root_.Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [PseudoEMetricSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem intrinsicRm04Bound_of_ball
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) {R K : ℝ}
    (hRm : ∀ y : M, riemannianEDist I p y < ENNReal.ofReal R →
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) g y 4
        (metricRm04At (I := I) g y)) ≤ K)
    {z : E} (hz : ‖z‖ < R) :
    IntrinsicRm04Bound (I := I) g hEnorm p (normalFrame (I := I) g p z) K :=
  DifferentialGeometry.Geometry.Comparison.Jacobi.intrinsicRm04Bound_of_curvature_le
    (I := I) g hEnorm p hRm hz

theorem intrinsicFrameMetric_bounds_of_local_curvature
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) {R K : ℝ} (hK : 0 ≤ K)
    (hRm : ∀ y : M, riemannianEDist I p y < ENNReal.ofReal R →
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) g y 4
        (metricRm04At (I := I) g y)) ≤ K)
    {z : E} (hz : ‖z‖ < R)
    (herr : gronwallBound 0
      (max (Real.sqrt (Module.finrank ℝ E : ℝ) * K * ‖z‖ ^ 2) 1)
      (Real.sqrt (Module.finrank ℝ E : ℝ) * K * ‖z‖ ^ 2) 1 ≤ 1 / 4)
    (v : E) :
    (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ intrinsicFrameMetric (I := I) g hEnorm p z v v ∧
      intrinsicFrameMetric (I := I) g hEnorm p z v v ≤ 2 * ‖v‖ ^ 2 :=
  DifferentialGeometry.Geometry.Comparison.Jacobi.intrinsicFrameMetric_bounds_of_gronwall
    (I := I) g hEnorm p hK hRm hz herr v

theorem exists_uniform_local_jacobi_scale (n : ℕ) {R K : ℝ}
    (hR : 0 < R) (hK : 0 ≤ K) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∀ s : ℝ, 0 ≤ s → s ≤ r →
      gronwallBound 0 (max (Real.sqrt (n : ℝ) * K * s ^ 2) 1)
        (Real.sqrt (n : ℝ) * K * s ^ 2) 1 ≤ 1 / 4 :=
  DifferentialGeometry.Geometry.Comparison.Jacobi.exists_uniform_intrinsicFrame_gronwall_scale
    n hR hK

theorem exists_uniform_gronwall_scale (n : ℕ) (hn : 0 < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 0 < K → ∀ s : ℝ,
      0 ≤ s → s ≤ c / Real.sqrt K →
        gronwallBound 0 (max (Real.sqrt (n : ℝ) * K * s ^ 2) 1)
          (Real.sqrt (n : ℝ) * K * s ^ 2) 1 ≤ 1 / 4 := by
  obtain ⟨κ, B, hκ, hB, hsmall⟩ :=
    exists_gron_smallK (D := 1) (B₀ := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hnR : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hdiv : 0 < κ / Real.sqrt (n : ℝ) := div_pos hκ hnR
  refine ⟨Real.sqrt (κ / Real.sqrt (n : ℝ)), Real.sqrt_pos.mpr hdiv, ?_⟩
  intro K hK s hs0 hs
  have hKpos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  have hs2 : s ^ 2 ≤ (Real.sqrt (κ / Real.sqrt (n : ℝ)) / Real.sqrt K) ^ 2 :=
    (sq_le_sq₀ hs0 (div_nonneg (Real.sqrt_nonneg _) hKpos.le)).2 hs
  have hquot : (Real.sqrt (κ / Real.sqrt (n : ℝ)) / Real.sqrt K) ^ 2 =
      κ / Real.sqrt (n : ℝ) / K := by
    rw [div_pow, Real.sq_sqrt hdiv.le, Real.sq_sqrt hK.le]
  have hkey : Real.sqrt (n : ℝ) * K * s ^ 2 ≤ κ := by
    have h3 : K * s ^ 2 ≤ κ / Real.sqrt (n : ℝ) :=
      (mul_le_mul_of_nonneg_left (hs2.trans_eq hquot) hK.le).trans_eq (by
        field_simp)
    calc Real.sqrt (n : ℝ) * K * s ^ 2
        = Real.sqrt (n : ℝ) * (K * s ^ 2) := by ring
      _ ≤ Real.sqrt (n : ℝ) * (κ / Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 hnR.le
      _ = κ := by field_simp
  have hnonneg : 0 ≤ Real.sqrt (n : ℝ) * K * s ^ 2 :=
    mul_nonneg (mul_nonneg hnR.le hK.le) (sq_nonneg s)
  have hbound := hsmall hnonneg hkey
  simp only [mul_one] at hbound
  linarith

theorem intrinsicFrame_localOn_of_local_curvature
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) {R K r : ℝ} (hK : 0 ≤ K) (hrR : r ≤ R)
    (hRm : ∀ y : M, riemannianEDist I p y < ENNReal.ofReal R →
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) g y 4
        (metricRm04At (I := I) g y)) ≤ K)
    (herror : ∀ s : ℝ, 0 ≤ s → s ≤ r →
      gronwallBound 0 (max (Real.sqrt (Module.finrank ℝ E : ℝ) * K * s ^ 2) 1)
        (Real.sqrt (Module.finrank ℝ E : ℝ) * K * s ^ 2) 1 ≤ 1 / 4) :
    IsLocalDiffeomorphOn (modelWithCornersSelf ℝ E) I ∞
      (intrinsicFramedExp (I := I) g hEnorm p) (Metric.ball (0 : E) r) :=
  DifferentialGeometry.Geometry.Comparison.Jacobi.intrinsicFrame_localOn_of_gronwall
    (I := I) g hEnorm p hK hrR hRm herror

theorem exists_uniform_local_intrFrame_control
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∀ p : M,
      (∀ y : M, riemannianEDist I p y < ENNReal.ofReal R →
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g y 4
          (metricRm04At (I := I) g y)) ≤ K) →
      (∀ z ∈ Metric.ball (0 : E) r, ∀ v : E,
        (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ intrinsicFrameMetric (I := I) g hEnorm p z v v ∧
          intrinsicFrameMetric (I := I) g hEnorm p z v v ≤ 2 * ‖v‖ ^ 2) ∧
      (∀ z ∈ Metric.ball (0 : E) r,
        ¬ IsConjVec (I := I) g hEnorm p (normalFrame (I := I) g p z : E)) ∧
      (∀ z ∈ Metric.ball (0 : E) r, ∃ B : ExponentialInverseBranch (I := I) g hEnorm p,
        (normalFrame (I := I) g p z : E) ∈ B.hom.source) ∧
      IsLocalDiffeomorphOn (modelWithCornersSelf ℝ E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p) (Metric.ball (0 : E) r) :=
  DifferentialGeometry.Geometry.Comparison.Jacobi.exists_uniform_intrinsicFrame_metric_bounds_and_localDiffeomorph
    (I := I) g hEnorm hR hK
end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

module

public import DifferentialGeometry.Geometry.Comparison.ScalarComparison
public import DifferentialGeometry.Geometry.Comparison.BallCapture
public import DifferentialGeometry.Geometry.Neck.ComparisonVolume
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm

open DifferentialGeometry.Geometry.Neck

public section

set_option autoImplicit false
noncomputable section

open DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Topology.Homotopy.LoopModel
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Comparison

universe u

variable {M N : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space N] [SigmaCompactSpace N]

private theorem volume_le_sq_mul_of_one_sub_mul_le {a b eps : ℝ} (h0 : 0 ≤ a) (heps : eps ≤ 1 / 10)
    (he : (1 - eps) * a ≤ b) : a ≤ (10 / 9) ^ 2 * b := by
  nlinarith

private theorem volume_rmNormSq_le_of_mul_pow_four_le {r a : ℝ} (hr : 0 < r) (h : r ^ 4 * a ≤ 1) :
    a ≤ (1 / r ^ 2) ^ 2 := by
  have hr4 : 0 < r ^ 4 := by positivity
  have hval : (1 / r ^ 2) ^ 2 = 1 / r ^ 4 := by ring
  rw [hval, le_div_iff₀ hr4]
  linarith

private theorem volume_div_five_pow_four_mul_le_one_of_le {r a : ℝ} (hr : 0 < r)
    (h : a ≤ 324 * (1 / r ^ 2) ^ 2) : (r / 5) ^ 4 * a ≤ 1 := by
  have hval : (r / 5) ^ 4 * (324 * (1 / r ^ 2) ^ 2) = 324 / 625 := by
    field_simp
    ring
  have hmul := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (r / 5) ^ 4)
  linarith


theorem _root_.DifferentialGeometry.Geometry.Neck.MetricComparisonOn.volume_ball_ge_of_image_parabolic_volume_bound
    {G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N} {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
    {E : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞} {t r eps κ : ℝ} {p : N}
    (C : MetricComparisonOn G g (E : N → M) (riemannianClosedBallOf (G t) p r) (Icc (t - r ^ 2) t) 2 eps)
    (hr : 0 < r) (hcomplete : RiemannianMetricComplete (G t))
    (hsrc : riemannianClosedBallOf (G t) p r ⊆ E.source)
    (heps : 0 < eps) (heps10 : eps ≤ 1 / 10) (hepsK : 40 * eps ≤ 1 / r ^ 2) (hκ : 0 ≤ κ)
    (hcurvG : ∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ riemannianBallOf (G t) p r,
      r ^ 4 * normSq0S (G s) y 4 (metricRm04At (G s) y) ≤ 1)
    (htest : IsCompact (riemannianClosedBallOf (g t) (E p) (r / 5)) →
      (∀ s ∈ Icc (t - (r / 5) ^ 2) t, ∀ w ∈ riemannianBallOf (g t) (E p) (r / 5),
        (r / 5) ^ 4 * curvDerivNormSq 0 (g s) w ≤ 1) →
      ENNReal.ofReal (κ * (r / 5) ^ 3) ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M (g t) (riemannianBallOf (g t) (E p) (r / 5))) :
    ENNReal.ofReal (κ / 250) * ENNReal.ofReal r ^ 3 ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N (G t) (riemannianBallOf (G t) p r) := by
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hcpt : ∀ ρ : ℝ, IsCompact (riemannianClosedBallOf (G t) p ρ) :=
    fun ρ => hcomplete.closedEBall_isCompact p ρ
  have httimes : t ∈ Icc (t - r ^ 2) t := ⟨by nlinarith only [hr], le_rfl⟩
  have hsmall : riemannianClosedBallOf (G t) p (r / 4) ⊆ riemannianClosedBallOf (G t) p r :=
    riemannianClosedBallOf_mono _ _ (by linarith)
  have hsmallB : riemannianClosedBallOf (G t) p (r / 4) ⊆ riemannianBallOf (G t) p r := by
    intro y hy
    exact lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith))
  have hcap : riemannianBallOf (g t) (E p) (9 * r / 40) ⊆
      (E : N → M) '' riemannianClosedBallOf (G t) p (r / 4) := by
    have hlower : ∀ y ∈ riemannianClosedBallOf (G t) p (r / 4), ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
        (G t).inner y v v ≤ (10 / 9) ^ 2 * (g t).inner (E y)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (E : N → M) y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (E : N → M) y v) := by
      intro y hy v
      have hy' := hsmall hy
      have he := (C.equivalence t httimes y hy' v).1
      rw [C.pullback_eq t y hy' (fun _ => v)] at he
      exact volume_le_sq_mul_of_one_sub_mul_le (Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg (G t) y v) heps10 he
    have hcap := PartialDiffeomorph.ball_subset_image_closedBall_of_metric_lower (G t) (g t) E p
      (R := r / 4) (L := 10 / 9) (by positivity) (by norm_num) (hcpt _) (hsmall.trans hsrc)
      hlower
    have hrad : r / 4 / (10 / 9) = 9 * r / 40 := by ring
    rwa [hrad] at hcap
  have hball5 : riemannianBallOf (g t) (E p) (r / 5) ⊆
      riemannianBallOf (g t) (E p) (9 * r / 40) :=
    DifferentialGeometry.riemannianBallOf_mono _ _ (by linarith)
  have hcpt5 : IsCompact (riemannianClosedBallOf (g t) (E p) (r / 5)) := by
    refine IsCompact.of_isClosed_subset ((hcpt (r / 4)).image_of_continuousOn
      (E.contMDiffOn_toFun.continuousOn.mono (hsmall.trans hsrc)))
      (Geometry.Metric.isClosed_riemannianClosedBallOf (g t) (E p) (r / 5)) ?_
    intro y hy
    refine hcap ?_
    exact lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  have hsub : Icc (t - (r / 5) ^ 2) t ⊆ Icc (t - r ^ 2) t := by
    intro s hs
    exact ⟨by nlinarith only [hs.1, hr], hs.2⟩
  have hcurv : ∀ s ∈ Icc (t - (r / 5) ^ 2) t, ∀ w ∈ riemannianBallOf (g t) (E p) (r / 5),
      (r / 5) ^ 4 * curvDerivNormSq 0 (g s) w ≤ 1 := by
    intro s hs w hw
    obtain ⟨y, hy, rfl⟩ := hcap (hball5 hw)
    have hyr := hsmall hy
    have hrm := volume_rmNormSq_le_of_mul_pow_four_le hr (hcurvG s (hsub hs) y (hsmallB hy))
    have htr := C.rmNormSq_image_le_of_rmNormSq_le (G t) hcomplete p hr heps.le
      heps10 hepsK le_rfl (hsub hs) (hsrc hyr) hyr hrm
    exact volume_div_five_pow_four_mul_le_one_of_le hr htr
  have hV : IsOpen (riemannianBallOf (G t) p r) :=
    isOpen_lt (Comparison.Distance.continuous_riemannianEDist (G t) p) continuous_const
  have hballsub : riemannianBallOf (G t) p r ⊆ riemannianClosedBallOf (G t) p r := fun y hy =>
    show riemannianEDistOf (G t) p y ≤ ENNReal.ofReal r from le_of_lt hy
  have himg := MetricComparisonOn.volume_image_le E C httimes heps.le (by linarith) hV
    hballsub (hballsub.trans hsrc) (hcpt _) hsmallB
  have hsqrt : Real.sqrt ((1 + eps) ^ Module.finrank ℝ ThreeSpace) ≤ 2 := by
    rw [hdim, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have h1 : 1 + eps ≤ 11 / 10 := by linarith
    have h2 : (1 + eps) ^ 3 ≤ (11 / 10) ^ 3 := pow_le_pow_left₀ (by linarith) h1 3
    nlinarith only [h2]
  have hchain : ENNReal.ofReal (κ * (r / 5) ^ 3) ≤
      ENNReal.ofReal 2 * riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N (G t) (riemannianBallOf (G t) p r) := by
    calc ENNReal.ofReal (κ * (r / 5) ^ 3)
        ≤ riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M (g t) (riemannianBallOf (g t) (E p) (r / 5)) :=
          htest hcpt5 hcurv
      _ ≤ riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M (g t)
          ((E : N → M) '' riemannianClosedBallOf (G t) p (r / 4)) :=
          MeasureTheory.measure_mono (hball5.trans hcap)
      _ ≤ ENNReal.ofReal (Real.sqrt ((1 + eps) ^ Module.finrank ℝ ThreeSpace)) *
          riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N (G t) (riemannianClosedBallOf (G t) p (r / 4)) := himg
      _ ≤ ENNReal.ofReal 2 * riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N (G t)
            (riemannianBallOf (G t) p r) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hsqrt) (MeasureTheory.measure_mono hsmallB)
  have heq : ENNReal.ofReal (κ * (r / 5) ^ 3) =
      ENNReal.ofReal 2 * (ENNReal.ofReal (κ / 250) * ENNReal.ofReal r ^ 3) := by
    rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [heq] at hchain
  exact (ENNReal.mul_le_mul_iff_right (by simp) ENNReal.ofReal_ne_top).mp hchain


end DifferentialGeometry.Geometry.Comparison

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.LocalMetricExtraction
public import DifferentialGeometry.Geometry.Metric.ThickLimitCenterBalls
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitVolumeLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitCenterGap
public import DifferentialGeometry.Geometry.Metric.Volume.DeficitRealization
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimitData
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimit
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Metric.Convergence
open Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.LongTime

variable {V : Type*} [TopologicalSpace V] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace V]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ V] [T2Space V] [SigmaCompactSpace V]

omit [SigmaCompactSpace V] in
theorem defect_le_of_close_einstein (h ref : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V) (q : V)
    (hE : ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q, ricciTensor ref q v w = -(1 / 2) * ref.inner q v w)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hsmall : ∀ k : ℕ, k ≤ 2 → metricDerivNorm k h ref ref q ≤ ε) :
    sSup (defectSet h q) ≤ 2882 * ε := by
  have hne : (defectSet h q).Nonempty :=
    ⟨_, 0, 0, by simp, by simp, rfl⟩
  apply csSup_le hne
  rintro r ⟨v, w, hv, hw, rfl⟩
  have hrefv : ref.inner q v v ≤ 2 := by
    have h1 := metricDifference_abs_le h ref ref q v v
    rw [mul_assoc, Real.mul_self_sqrt (metric_inner_self_nonneg _ _ _)] at h1
    have h2 := mul_le_mul_of_nonneg_right (hsmall 0 (by norm_num))
      (metric_inner_self_nonneg ref q v)
    have := (abs_le.mp (h1.trans h2)).1
    have h0 := metric_inner_self_nonneg ref q v
    nlinarith
  have hrefw : ref.inner q w w ≤ 2 := by
    have h1 := metricDifference_abs_le h ref ref q w w
    rw [mul_assoc, Real.mul_self_sqrt (metric_inner_self_nonneg _ _ _)] at h1
    have h2 := mul_le_mul_of_nonneg_right (hsmall 0 (by norm_num))
      (metric_inner_self_nonneg ref q w)
    have := (abs_le.mp (h1.trans h2)).1
    have h0 := metric_inner_self_nonneg ref q w
    nlinarith
  have hsq : Real.sqrt (ref.inner q v v) * Real.sqrt (ref.inner q w w) ≤ 2 := by
    rw [← Real.sqrt_mul (metric_inner_self_nonneg _ _ _)]
    calc Real.sqrt (ref.inner q v v * ref.inner q w w) ≤ Real.sqrt 4 := by
          apply Real.sqrt_le_sqrt
          nlinarith [metric_inner_self_nonneg ref q v, metric_inner_self_nonneg ref q w]
      _ = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hS0 : 0 ≤ Real.sqrt (ref.inner q v v) * Real.sqrt (ref.inner q w w) := by positivity
  have hric := abs_ricci_difference_bound_of_small_metric_derivatives h ref q ε hε hsmall v w
  have hdim : (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) = 3 := by simp
  rw [hdim] at hric
  have hmet := metricDifference_abs_le h ref ref q v w
  have hmet' : |h.inner q v w - ref.inner q v w| ≤
      ε * (Real.sqrt (ref.inner q v v) * Real.sqrt (ref.inner q w w)) := by
    rw [← mul_assoc]
    exact hmet.trans (by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_right (hsmall 0 (by norm_num)) (Real.sqrt_nonneg _))
  have hkey : 2 * ricciTensor h q v w + h.inner q v w =
      2 * (ricciTensor h q v w - ricciTensor ref q v w) + (h.inner q v w - ref.inner q v w) := by
    rw [hE]; ring
  rw [hkey]
  calc |2 * (ricciTensor h q v w - ricciTensor ref q v w) + (h.inner q v w - ref.inner q v w)|
      ≤ 2 * |ricciTensor h q v w - ricciTensor ref q v w| + |h.inner q v w - ref.inner q v w| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_two]
    _ ≤ 2 * (240 * 3 * ε * Real.sqrt (ref.inner q v v) * Real.sqrt (ref.inner q w w)) +
        ε * (Real.sqrt (ref.inner q v v) * Real.sqrt (ref.inner q w w)) := by gcongr
    _ = (1441 * ε) * (Real.sqrt (ref.inner q v v) * Real.sqrt (ref.inner q w w)) := by ring
    _ ≤ (1441 * ε) * 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 2882 * ε := by ring

end DifferentialGeometry.RicciFlow.LongTime
end
end

section

set_option autoImplicit false

noncomputable section
open Set Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Metric.Convergence
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

private local instance {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [SigmaCompactSpace M] (U : Opens M) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel U.isOpen)

section Transport

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ N] [T2Space N]

theorem defectSet_localPullMetric (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel N)
    (f : M → N) (hf : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f) (x : M) :
    defectSet (localPullMetric g f hf) x = defectSet g (f x) := by
  unfold defectSet
  ext r
  constructor
  · rintro ⟨v, w, hv, hw, hr⟩
    refine ⟨mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f x v, mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f x w,
      ?_, ?_, ?_⟩
    · simpa only [localPullMetric_inner] using hv
    · simpa only [localPullMetric_inner] using hw
    · rw [ricciTensor_localPullMetric, localPullMetric_inner] at hr
      exact hr
  · rintro ⟨v, w, hv, hw, hr⟩
    let e := hf.mfderivToContinuousLinearEquiv (by decide : (∞ : WithTop ℕ∞) ≠ 0) x
    obtain ⟨v', hv'⟩ := e.surjective v
    obtain ⟨w', hw'⟩ := e.surjective w
    have hvd : mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f x v' = v := hv'
    have hwd : mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f x w' = w := hw'
    refine ⟨v', w', ?_, ?_, ?_⟩
    · rw [localPullMetric_inner, hvd]
      exact hv
    · rw [localPullMetric_inner, hwd]
      exact hw
    · rw [ricciTensor_localPullMetric, localPullMetric_inner, hvd, hwd]
      exact hr

theorem defectSet_restrictOpen (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M)
    (U : Opens M) (x : U) :
    defectSet (g.restrictOpen U) x = defectSet g (x : M) := by
  rw [← localPullMetric_subtype_val]
  exact defectSet_localPullMetric g _ (isLocalDiffeomorph_subtype_val U) x

end Transport

section Limit

variable {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem eventually_defect_lt_of_einstein_limit
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M)
    (L : ℕ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) (q : M)
    (hE : ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q,
      ricciTensor g q v w = -(1 / 2) * g.inner q v w)
    (hconv : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ k : ℕ, k ≤ 2 →
      metricDerivNorm k (L n) g g q < η) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, sSup (defectSet (L n) q) < ε := by
  intro ε hε
  let η := min (1 / 2) (ε / 5764)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  filter_upwards [hconv η hη] with n hn
  have hle := defect_le_of_close_einstein (L n) g q hE hη.le
    (min_le_left _ _) (fun k hk => (hn k hk).le)
  have hηε : η ≤ ε / 5764 := min_le_right _ _
  exact hle.trans_lt (by nlinarith)

end Limit

end DifferentialGeometry.RicciFlow.LongTime
end
end

section

set_option autoImplicit false

noncomputable section
open Set Filter TopologicalSpace MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

section Realized

variable {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] in
theorem inner_comparison_of_curvature
    (L : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) {θ K : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K)
    (hS : IsSolutionOn (flowOn L) (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ)))
    (hcurv : ∀ s ∈ Icc (-θ) 0, ∀ x : M, CurvatureOperator.Derivatives.curvDerivNormSq 0 (L s) x ≤ K ^ 2)
    (s : ℝ) (hs : s ∈ Icc (-θ) 0) (x : M) (v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    (L 0).inner x v v ≤ Real.exp (18 * K * θ) * (L s).inner x v v := by
  have hRm : ∀ r ∈ Icc (-θ) 0, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (L r) x 4
      (metricRm04At (L r) x) ≤ K ^ 2 := by
    intro r hr
    simpa only [FILL910.curvDerivNormSq_zero_eq_normSq0S_metricRm04At] using hcurv r hr x
  have h := (metric_inner_exp_bounds_of_curvature_bound (flowOn L) hS
    (fun _ h => h) (fun _ h => h) x hRm ⟨by linarith, le_rfl⟩ hs v).2
  have hdim : (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) = 3 := by simp
  simp only [hdim, Real.sqrt_sq hK] at h
  refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (metric_inner_self_nonneg _ _ _))
  have habs : |(0 : ℝ) - s| ≤ θ := abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
  nlinarith

theorem eventually_defect_lt_of_realized_limit
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g₀ : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g₀}
    {δ : ℝ → ℝ} (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M)
    (L : ℕ → ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M)
    {θ K : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hK : 0 ≤ K)
    (hS : IsSolutionOn (flowOn g) (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ.le)))
    (hLS : ∀ n, IsSolutionOn (flowOn (L n)) (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ.le)))
    (hcurv : ∀ n, ∀ s ∈ Icc (-θ) 0, ∀ x : M, CurvatureOperator.Derivatives.curvDerivNormSq 0 (L n s) x ≤ K ^ 2)
    (hconv : ∀ A : Set M, IsCompact A → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ s ∈ Icc (-θ) 0,
        metricDerivNormSupOn A 2 (L n s) (g s) (g 0) < ε)
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (httend : Tendsto t atTop atTop)
    (hreal : ∀ n, ∀ s ∈ Icc (-θ) 0, ∃ (X : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (m : X.Metric)
      (f : M → X.Carrier) (hf : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f),
      Function.Injective f ∧
      L n s = scaleMetric (t n)⁻¹ (inv_pos.mpr (ht n)) (localPullMetric m f hf) ∧
      (∀ x : X.Carrier, -3 / (2 * (t n * (1 + s) + Hp.scalarShift)) ≤ metricScalarAt m x) ∧
      metricDeficit m Hp.scalarShift (t n * (1 + s)) =
        metricDeficit (DifferentialGeometry.RicciFlow.LongTime.postMetric F.observation (t n * (1 + s)))
          Hp.scalarShift (t n * (1 + s))) (q : M) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, sSup (defectSet (L n 0) q) < ε := by
  have hconv' : ∀ A : Set M, IsCompact A → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ s ∈ Icc (-θ) 0, ∀ y ∈ A, ∀ k : ℕ, k ≤ 2 →
        metricDerivNorm k (L n s) (g s) (g 0) y < ε := by
    intro A hA ε hε
    obtain ⟨N, hN⟩ := hconv A hA ε hε
    exact ⟨N, fun n hn s hs y hy k hk =>
      (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.derivNorm_le_sup hA hk (L n s) (g s) (g 0) hy).trans_lt (hN n hn s hs)⟩
  have hlow : ∀ n, ∀ s ∈ Icc (-θ) 0, ∀ y,
      -3 * t n / (2 * (t n * (1 + s) + Hp.scalarShift)) ≤ metricScalarAt (L n s) y := by
    intro n s hs y
    obtain ⟨X, m, f, hf, -, hm, hlow, -⟩ := hreal n s hs
    rw [hm, metricScalarAt_scaleMetric, inv_inv, metricScalarAt_localPull]
    convert mul_le_mul_of_nonneg_left (hlow (f y)) (ht n).le using 1
    ring
  have hreal' : ∀ n, ∀ s ∈ Icc (-θ) 0, t n * (1 + s) ∉ F.observation.eventTimes →
      ∀ B : Set M, MeasurableSet B → ∀ κ : ℝ, 0 ≤ κ →
      (∀ y ∈ B, κ ≤ metricScalarAt (L n s) y +
        3 * t n / (2 * (t n * (1 + s) + Hp.scalarShift))) →
      Real.sqrt (t n) * κ * (riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel M (L n s) B).toReal ≤
        metricDeficit (DifferentialGeometry.RicciFlow.LongTime.postMetric F.observation (t n * (1 + s)))
          Hp.scalarShift (t n * (1 + s)) := by
    intro n s hs _ B hB κ hκ hκB
    obtain ⟨X, m, f, hf, hinj, hm, hlow, hdef⟩ := hreal n s hs
    rw [hm] at hκB ⊢
    rw [← hdef]
    have h := DifferentialGeometry.Geometry.Metric.sqrt_mul_scalar_mul_volume_le_deficit
      (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (W := M) (X := X.Carrier) (m := m)
      (c := Hp.scalarShift) (T := t n * (1 + s)) (t := t n) (hdim := by simp)
      (ht n) (fun x => by simpa only [neg_div] using hlow x) f hf hinj hB hκB
    simpa only [metricDeficit] using h
  have hric := ricci_limit_of_realizations Hp g L hθ hθ1 (Real.exp_pos (18 * K * θ)) hS
    (fun n s hs x v => inner_comparison_of_curvature (L n) hθ.le hK (hLS n)
      (hcurv n) s hs x v) hconv' t ht httend hlow hreal'
  apply eventually_defect_lt_of_einstein_limit (g 0) (fun n => L n 0) q
  · intro v w
    simpa using hric 0 ⟨by linarith, le_rfl⟩ q v w
  · intro ε hε
    obtain ⟨N, hN⟩ := hconv' {q} isCompact_singleton ε hε
    exact eventually_atTop.2 ⟨N, fun n hn k hk => hN n hn 0 ⟨by linarith, le_rfl⟩
      q (mem_singleton q) k hk⟩

end Realized

end DifferentialGeometry.RicciFlow.LongTime
end
end


set_option autoImplicit false

noncomputable section
open Set Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Metric.Convergence
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

private local instance {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [SigmaCompactSpace M] (U : Opens M) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel U.isOpen)

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (exists_small_volume_radius)

attribute [local instance] DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

theorem exists_center_defect_lt_of_survivors
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g₀ : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g₀}
    {δ : ℝ → ℝ} (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (S : LatePointSequence F) {a v b θ K : ℝ}
    (hv : 0 < v) (hb : 0 < b) (hba : b ≤ a) (hθ : 0 < θ) (hθ1 : θ < 1) (hK : 0 < K)
    (hseed : ∀ n, HasNormalizedSeed (S.slices n) (S.point n) a v)
    (W : ∀ n, Opens (S.slices n).stage.Carrier)
    (h : ∀ n, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (W n))
    (hW : ∀ n, (W n : Set (S.slices n).stage.Carrier) =
      riemannianBallOf (S.slices n).normalizedMetric (S.point n) (2 * b))
    (hsol : ∀ n, IsSolutionOn (flowOn (h n)) (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ.le)))
    (hzero : ∀ n, h n 0 = (S.slices n).normalizedMetric.restrictOpen (W n))
    (hcurv : ∀ n, ∀ s ∈ Icc (-θ) 0, ∀ x : W n, CurvatureOperator.Derivatives.curvDerivNormSq 0 (h n s) x ≤ K ^ 2)
    (hreal : ∀ n, ∀ s ∈ Icc (-θ) 0, ∃ (X : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (m : X.Metric)
      (f : W n → X.Carrier) (hf : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f),
      Function.Injective f ∧
      h n s = scaleMetric (S.slices n).time⁻¹ (inv_pos.mpr (S.slices n).positive)
        (localPullMetric m f hf) ∧
      (∀ x : X.Carrier, -3 / (2 * ((S.slices n).time * (1 + s) + Hp.scalarShift)) ≤
        metricScalarAt m x) ∧
      metricDeficit m Hp.scalarShift ((S.slices n).time * (1 + s)) =
        metricDeficit (DifferentialGeometry.RicciFlow.LongTime.postMetric F.observation ((S.slices n).time * (1 + s)))
          Hp.scalarShift ((S.slices n).time * (1 + s)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n, NormalizedRicciDefect (S.slices n) (S.point n) < ε := by
  have hp (n : ℕ) : S.point n ∈ W n := by
    change S.point n ∈ (W n : Set _)
    rw [hW]
    change riemannianEDistOf _ _ _ < ENNReal.ofReal (2 * b)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  let X : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
    { obj := fun n => { M := W n, metric := h n 0, basepoint := ⟨S.point n, hp n⟩ } }
  have hconn : ∀ n, ConnectedSpace (X.obj n).M := by
    intro n
    have hpath : IsPathConnected (W n : Set (S.slices n).stage.Carrier) := by
      rw [hW]
      exact isPathConnected_riemannianBallOf _ _ (by positivity)
    exact isConnected_iff_connectedSpace.mp hpath.isConnected
  obtain ⟨r, hr, -, hrb, hrK, -⟩ :=
    EventData.ObservedHistory.exists_small_volume_radius (r := 0) (R' := b / 32) (C := K) (K := 0)
      (by positivity) hK.le le_rfl
  have hrb' : r ≤ b / 32 := by simpa only [zero_add] using hrb
  obtain ⟨κ, hκ, hvol⟩ := DifferentialGeometry.Geometry.Metric.seed_volume_on_open_ball.{u} v hv
  have hcompact : ∀ᶠ n in atTop,
      IsCompact (riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint b) := by
    apply Eventually.of_forall
    intro n
    change IsCompact (riemannianClosedBallOf (h n 0) ⟨S.point n, hp n⟩ b)
    rw [hzero]
    apply FILL910.isCompact_riemannianClosedBallOf_restrictOpen_of_subset
    intro x hx
    rw [hW]
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
      (by linarith only [hb]))
  have hvol' : ∀ᶠ n in atTop, ∀ x ∈ riemannianClosedBallOf
      (X.obj n).metric (X.obj n).basepoint r,
      ENNReal.ofReal (κ * r ^ Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ≤
        Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (X.obj n).M (X.obj n).metric
          (riemannianBallOf (X.obj n).metric x r) := by
    apply Eventually.of_forall
    intro n x hx
    change x ∈ riemannianClosedBallOf (h n 0) ⟨S.point n, hp n⟩ r at hx
    change ENNReal.ofReal (κ * r ^ Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (h n 0) x r
    rw [hzero] at hx ⊢
    simpa using hvol _ (S.slices n).normalizedMetric (S.point n) hb hba
      (hseed n).1 (hseed n).2 (W n) (hW n) (hp n) r hr
      (by linarith only [hrb', hb]) x hx
  have hlimit :=
    exists_local_flow_limit_of_curvature_bound_and_volume_lower_bound X
      (fun n => flowOn (h n)) hsol hconn
      (R := b) (r := r) (a := r) (κ := κ) (K := K)
      hr.le hr (by linarith only [hrb', hb]) hκ hK hrK (neg_neg_of_pos hθ)
      (fun _ hs => hs) (fun _ hs => hs) (fun _ => rfl) hcompact
      (Eventually.of_forall fun n s hs x _ => hcurv n s hs x) hvol'
  obtain ⟨φ, hφ, Q, top, charts, hman, hT2, hsecond, gQ, V, q, Φ, G,
      hV, hq, hsource, hbase, -, -, -, -, L, hLS, hmetricL, -, ρ, hρ, g, hgzero, hgsol, hconv⟩ := hlimit
  let : TopologicalSpace Q := top
  let : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q := charts
  let : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Q := hman
  let : T2Space Q := hT2
  let : SecondCountableTopology Q := hsecond
  let : LocallyCompactSpace Q := ChartedSpace.locallyCompactSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q
  let : SigmaCompactSpace Q := inferInstance
  let f (n : ℕ) : V → (X.obj (φ n)).M := fun x => Φ n (x : Q)
  have hf (n : ℕ) : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f n) := by
    intro x
    exact IsLocalDiffeomorphAt.comp DifferentialGeometry.Topology.Manifold.Background.ThreeModel (X.obj (φ n)).M
      (isLocalDiffeomorph_subtype_val V x)
      ((Φ n).isLocalDiffeomorphAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (hsource n (subset_closure x.property)))
  have hfinj (n : ℕ) : Function.Injective (f n) := by
    intro x y hxy
    exact Subtype.ext ((Φ n).injOn (hsource n (subset_closure x.property))
      (hsource n (subset_closure y.property)) hxy)
  have hpull (n : ℕ) (s : ℝ) :
      (L n).metric s = localPullMetric (h (φ n) s) (f n) (hf n) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    have hd (v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
        mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (f n) x v =
          mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Φ n) (x : Q) v := by
      have hc := mfderiv_comp_apply x
        (((Φ n).isLocalDiffeomorphAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
          (hsource n (subset_closure x.property))).mdifferentiableAt (by simp))
        ((isLocalDiffeomorph_subtype_val V x).mdifferentiableAt (by simp))
      simpa only [f, Function.comp_def, mfderiv_subtype_val_apply] using hc v
    rw [localPullMetric_inner, hd v, hd w]
    exact hmetricL n s x v w
  have hhalf : 0 < θ / 2 := half_pos hθ
  have hsub : Icc (-(θ / 2)) 0 ⊆ Icc (-θ) 0 :=
    fun _ hs => ⟨by linarith only [hs.1, hθ], hs.2⟩
  simp only [add_zero, neg_div] at hgsol hconv
  have hgsol' : IsSolutionOn (flowOn g) (Analysis.TimeInterval.RealTimeInterval.closed (-(θ / 2)) 0 (neg_nonpos.mpr hhalf.le)) := by
    exact isSolutionOn_timeRestrict hgsol
      (fun s hs => ⟨by linarith only [hs.1], hs.2⟩)
      (fun s hs => ⟨by linarith only [hs.1], hs.2⟩)
  have hLS' : ∀ n, IsSolutionOn (flowOn (fun s => (L (ρ n)).metric s)) (Analysis.TimeInterval.RealTimeInterval.closed (-(θ / 2)) 0 (neg_nonpos.mpr hhalf.le)) := by
    intro n
    exact isSolutionOn_timeRestrict (hLS (ρ n)) hsub
      (fun _ hs => ⟨by linarith only [hs.1, hθ], hs.2⟩)
  have hcurv' : ∀ n, ∀ s ∈ Icc (-(θ / 2)) 0, ∀ x : V,
      CurvatureOperator.Derivatives.curvDerivNormSq 0 ((L (ρ n)).metric s) x ≤ K ^ 2 := by
    intro n s hs x
    rw [hpull, CurvatureOperator.Derivatives.curvDerivNormSq_localPullMetric]
    exact hcurv (φ (ρ n)) s (hsub hs) _
  have hreal' : ∀ n, ∀ s ∈ Icc (-(θ / 2)) 0,
      ∃ (Y : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (m : Y.Metric)
        (k : V → Y.Carrier) (hk : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ k),
        Function.Injective k ∧
        (L (ρ n)).metric s = scaleMetric (S.slices (φ (ρ n))).time⁻¹
          (inv_pos.mpr (S.slices (φ (ρ n))).positive) (localPullMetric m k hk) ∧
        (∀ x : Y.Carrier, -3 / (2 * ((S.slices (φ (ρ n))).time * (1 + s) + Hp.scalarShift)) ≤
          metricScalarAt m x) ∧
        metricDeficit m Hp.scalarShift ((S.slices (φ (ρ n))).time * (1 + s)) =
          metricDeficit (DifferentialGeometry.RicciFlow.LongTime.postMetric F.observation
            ((S.slices (φ (ρ n))).time * (1 + s))) Hp.scalarShift
              ((S.slices (φ (ρ n))).time * (1 + s)) := by
    intro n s hs
    obtain ⟨Y, m, k, hk, hinj, hm, hlow, hdef⟩ := hreal (φ (ρ n)) s (hsub hs)
    refine ⟨Y, m, k ∘ f (ρ n), isLocalDiffeomorph_comp hk (hf (ρ n)),
      hinj.comp (hfinj (ρ n)), ?_, hlow, hdef⟩
    rw [hpull, hm, localPullMetric_scaleMetric, localPullMetric_comp]
  have hev : ∀ᶠ n in atTop, sSup (defectSet ((L (ρ n)).metric 0) ⟨q, hq⟩) < ε :=
    eventually_defect_lt_of_realized_limit Hp g
    (fun n s => (L (ρ n)).metric s) hhalf
    (by linarith only [hθ1, hθ]) hK.le hgsol' hLS' hcurv'
    (fun A hA ε hε => by simpa only [hgzero] using hconv A hA 2 ε hε)
    (fun n => (S.slices (φ (ρ n))).time) (fun n => (S.slices (φ (ρ n))).positive)
    (S.times_tendsto.comp (hφ.comp hρ).tendsto_atTop) hreal' ⟨q, hq⟩ ε hε
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨φ (ρ n), ?_⟩
  rw [hpull, defectSet_localPullMetric] at hn
  change sSup (defectSet (h (φ (ρ n)) 0) (Φ (ρ n) q)) < ε at hn
  rw [hbase] at hn
  change sSup (defectSet (h (φ (ρ n)) 0) ⟨S.point (φ (ρ n)), hp (φ (ρ n))⟩) < ε at hn
  rw [hzero, defectSet_restrictOpen] at hn
  exact hn

end DifferentialGeometry.RicciFlow.LongTime

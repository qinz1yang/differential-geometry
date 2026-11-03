module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.HamiltonIvey.Complete
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.HamiltonIvey.MaximumPrinciple
public import DifferentialGeometry.Analysis.Asymptotics.LogarithmicGrowth

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] [CompactSpace M]

theorem hamilton_ivey_pinching_scaled
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {t0 T C : Real} (hT : 0 ≤ T) (hC : 0 < C)
    (hslab : Set.Icc t0 (t0 + T) ⊆ D.carrier)
    (hreg : Set.Ioo t0 (t0 + T) ⊆ D.regular)
    (hdim : Module.finrank Real E = 3)
    (hinit : ∀ x : M, -C ≤
      2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t0) x
        ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric t0) x⟩) :
    ∀ t ∈ Set.Icc t0 (t0 + T), ∀ x : M,
      let nu := 2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
        ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric t) x⟩
      nu < 0 → S.scalar t x ≥ (-nu) * (Real.log ((C⁻¹ + t - t0) * (-nu)) - 3) := by
  have hinit' : ∀ x : M,
      curvatureOperatorLowerBoundAt (I := I) (S.base.metric t0) x
        ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric t0) x⟩ (C / 2) := by
    intro x
    obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := I) (S.base.metric t0) x hdim
    exact (curvatureOperatorLowerBoundAt_iff_le_leastCurvatureOperatorEigenvalueAt
      (I := I) (S.base.metric t0) x basis horth _ _).mpr (by linarith only [hinit x])
  have hpinch := (hamilton_ivey_pinching (I := I) S hS hT (half_pos hC)
    hslab hreg hdim hinit').2
  intro t ht x nu hnu
  let k := leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
    ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.base.metric t) x⟩
  have hk : k < 0 := by change 2 * k < 0 at hnu; linarith only [hnu]
  have htime : 0 < 1 + 2 * (C / 2) * (t - t0) := by
    have h3 : (0 : Real) ≤ 2 * (C / 2) * (t - t0) :=
      mul_nonneg (by linarith only [hC]) (sub_nonneg.mpr ht.1)
    linarith only [h3]
  have harg : (C⁻¹ + t - t0) * (-nu) =
      ((-k) / (C / 2)) * (1 + 2 * (C / 2) * (t - t0)) := by
    change (C⁻¹ + t - t0) * (-(2 * k)) = _
    field_simp
    ring
  have h := hpinch t ht x hk
  change 2 * (-k) *
    (Real.log ((-k) / (C / 2)) + Real.log (1 + 2 * (C / 2) * (t - t0)) - 3) ≤
      S.scalar t x at h
  rw [harg, Real.log_mul (ne_of_gt (div_pos (neg_pos.mpr hk) (half_pos hC)))
    htime.ne']
  change -(2 * k) * _ ≤ _
  linarith only [h]

theorem hamilton_ivey_pinching_normalized
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {t0 T : Real} (hT : 0 ≤ T)
    (hslab : Set.Icc t0 (t0 + T) ⊆ D.carrier)
    (hreg : Set.Ioo t0 (t0 + T) ⊆ D.regular)
    (hdim : Module.finrank Real E = 3)
    (hinit : ∀ x : M, -1 ≤
      2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t0) x
        ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric t0) x⟩) :
    ∀ t ∈ Set.Icc t0 (t0 + T), ∀ x : M,
      let nu := 2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
        ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric t) x⟩
      nu < 0 → S.scalar t x ≥
        (-nu) * (Real.log (-nu) + Real.log (1 + t - t0) - 3) := by
  intro t ht x nu hnu
  have h := hamilton_ivey_pinching_scaled (I := I) S hS hT
    (by norm_num : 0 < (1 : Real)) hslab hreg hdim hinit t ht x hnu
  have htime : 0 < 1 + t - t0 := by linarith only [ht.1]
  change (-nu) * (Real.log (((1 : Real)⁻¹ + t - t0) * (-nu)) - 3) ≤ _ at h
  rw [inv_one, Real.log_mul htime.ne' (neg_pos.mpr hnu).ne'] at h
  simpa only [add_comm] using h

theorem hamilton_ivey_pinching_positive_time
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {s t : Real} (hst : s < t)
    (hslab : Set.Icc s t ⊆ D.carrier)
    (hreg : Set.Ioo s t ⊆ D.regular)
    (hdim : Module.finrank Real E = 3) (x : M) :
    let nu := 2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
      ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t) x⟩
    nu < 0 → S.scalar t x ≥ (-nu) * (Real.log ((t - s) * (-nu)) - 3) := by
  intro nu hnu
  exact hamilton_ivey_inequality_on_interval_of_complete (I := I) (M := M) S hS hst hslab hreg
    (fun r _ => RiemannianMetricComplete.of_compact (S.base.metric r)) hdim x (by
      change 2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.family.metric t) x
        ⟨metricRm04At (S.family.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩ < 0 at hnu
      linarith only [hnu])

theorem curvatureOperatorNonnegative_of_ancient
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) {T : Real}
    (hancient : Set.Iio T ⊆ D.regular)
    (hdim : Module.finrank Real E = 3) {t : Real} (ht : t < T) (x : M) :
    (⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.base.metric t) x⟩ :
        algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) := by
  exact curvatureOperator_nonnegative_of_complete_ancient (I := I) (M := M) S hS
    (fun r hr => D.regular_subset (hancient (hr.trans_lt ht)))
    (fun r hr => hancient (hr.trans ht))
    (fun r _ => RiemannianMetricComplete.of_compact (S.base.metric r)) hdim x

theorem hamilton_ivey_negative_ratio_tendsto_zero
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {t0 C : Real} (hC : 0 < C)
    (hdim : Module.finrank Real E = 3)
    (hinit : ∀ x : M, -C ≤
      2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t0) x
        ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric t0) x⟩)
    {α : Type*} {l : Filter α} (time : α → Real) (point : α → M)
    (htime : ∀ i, t0 ≤ time i)
    (hslab : ∀ i, Set.Icc t0 (time i) ⊆ D.carrier)
    (hreg : ∀ i, Set.Ioo t0 (time i) ⊆ D.regular)
    (hneg : ∀ i,
      2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric (time i)) (point i)
        ⟨S.base.rm04 (time i) (point i), metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric (time i)) (point i)⟩ < 0)
    (hblowup : Filter.Tendsto (fun i => (C⁻¹ + time i - t0) *
      (-(2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric (time i)) (point i)
        ⟨S.base.rm04 (time i) (point i), metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric (time i)) (point i)⟩))) l Filter.atTop) :
    (∀ᶠ i in l, 0 < S.scalar (time i) (point i)) ∧
      Filter.Tendsto (fun i =>
        (-(2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric (time i)) (point i)
          ⟨S.base.rm04 (time i) (point i), metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric (time i)) (point i)⟩)) /
          S.scalar (time i) (point i)) l (𝓝 0) := by
  let q : α → Real := fun i =>
    -(2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric (time i)) (point i)
      ⟨S.base.rm04 (time i) (point i), metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric (time i)) (point i)⟩)
  let Q : α → Real := fun i => (C⁻¹ + time i - t0) * q i
  let R : α → Real := fun i => S.scalar (time i) (point i)
  let Rfac : α → Real := fun i => (C⁻¹ + time i - t0) * R i
  have hq : ∀ i, 0 < q i := fun i => neg_pos.mpr (hneg i)
  have hfacpos : ∀ i, 0 < C⁻¹ + time i - t0 := by
    intro i
    have hle : C⁻¹ ≤ C⁻¹ + time i - t0 := by linarith only [htime i]
    exact lt_of_lt_of_le (inv_pos.mpr hC) hle
  have hQpos : ∀ i, 0 < Q i := fun i => mul_pos (hfacpos i) (hq i)
  have hQ : Filter.Tendsto Q l Filter.atTop := by
    simpa only [Q, q] using hblowup
  have hQlog : Filter.Tendsto (fun i => Real.log (Q i) - 3) l Filter.atTop := by
    have h1 : Filter.Tendsto (fun i => Real.log (Q i) + (-3)) l Filter.atTop :=
      Filter.tendsto_atTop_add_const_right l (-3) (Real.tendsto_log_atTop.comp hQ)
    simpa only [sub_eq_add_neg] using h1
  have hpinch : ∀ i, q i * (Real.log (Q i) - 3) ≤ R i := by
    intro i
    have h := hamilton_ivey_pinching_scaled (I := I) S hS (sub_nonneg.mpr (htime i)) hC
      (by simpa only [add_sub_cancel] using hslab i)
      (by simpa only [add_sub_cancel] using hreg i) hdim hinit
      (time i) ⟨htime i, by simp⟩ (point i) (hneg i)
    simpa only [Q, q, R] using h
  have hQR : ∀ᶠ i in l, Q i * (Real.log (Q i) - 3) ≤ Rfac i := by
    filter_upwards with i
    calc
      Q i * (Real.log (Q i) - 3) =
          (C⁻¹ + time i - t0) * (q i * (Real.log (Q i) - 3)) := by
        dsimp only [Q]
        ring
      _ ≤ (C⁻¹ + time i - t0) * R i :=
        mul_le_mul_of_nonneg_left (hpinch i) (hfacpos i).le
      _ = Rfac i := rfl
  have hRQ : Filter.Tendsto (fun i => R i / q i) l Filter.atTop := by
    apply Filter.tendsto_atTop_mono' l _ hQlog
    filter_upwards with i
    rw [le_div_iff₀ (hq i)]
    exact (mul_comm _ _).trans_le (hpinch i)
  have hRpos : ∀ᶠ i in l, 0 < R i := by
    have hpos : ∀ᶠ i in l, 0 < R i / q i := hRQ.eventually_gt_atTop 0
    filter_upwards [hpos] with i hi
    have hrw : R i = (R i / q i) * q i := by
      field_simp [(hq i).ne']
    rw [hrw]
    exact mul_pos hi (hq i)
  have hmain : Filter.Tendsto (fun i => Q i / Rfac i) l (𝓝 0) :=
    DifferentialGeometry.Analysis.tendsto_div_atTop_of_le_mul_log_sub hQ
      (Filter.Eventually.of_forall hQpos) hQR
  have hfinal : Filter.Tendsto (fun i => q i / R i) l (𝓝 0) := by
    convert hmain using 1
    ext i
    dsimp only [Q, Rfac]
    rw [mul_div_mul_left _ _ (hfacpos i).ne']
  exact ⟨hRpos, hfinal⟩

end DifferentialGeometry.RicciFlow

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.UniformClass
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.JetBounds

@[expose] public section

section

open MeasureTheory
open scoped BigOperators

namespace DifferentialGeometry.Analysis

theorem grid_l2_jet_sum_le {α V : Type*} [MeasurableSpace α]
    [NormedAddCommGroup V] (μ : Measure α) (f : ℕ → α → V)
    (g : ℕ → α → ℝ) (C K : ℕ → ℝ) (N : ℕ) (n : ℕ → ℕ)
    (hfi : ∀ i, Integrable (fun x => ‖f i x‖ ^ 2) μ)
    (hg : ∀ k, Integrable (g k) μ)
    (hK : ∀ k, ∫ x, g k x ∂μ ≤ K k)
    (hC : ∀ i, 0 ≤ C i)
    (h : ∀ i < N, ∀ x, ‖f i x‖ ^ 2 ≤ C i * ∑ k ∈ Finset.range (n i), g k x) :
    (∑ i ∈ Finset.range N, ∫ x, ‖f i x‖ ^ 2 ∂μ) ≤
      ∑ i ∈ Finset.range N, C i * ∑ k ∈ Finset.range (n i), K k := by
  classical
  apply Finset.sum_le_sum
  intro i hi
  have hiN : i < N := Finset.mem_range.mp hi
  have hsumInt : Integrable
      (fun x => ∑ k ∈ Finset.range (n i), g k x) μ :=
    MeasureTheory.integrable_finsetSum (Finset.range (n i)) (fun k _ => hg k)
  have hscaled : Integrable
      (fun x => C i * ∑ k ∈ Finset.range (n i), g k x) μ :=
    hsumInt.const_mul (C i)
  calc
    ∫ x, ‖f i x‖ ^ 2 ∂μ ≤
        ∫ x, C i * ∑ k ∈ Finset.range (n i), g k x ∂μ :=
      MeasureTheory.integral_mono (hfi i) hscaled (fun x => h i hiN x)
    _ = C i * ∫ x, ∑ k ∈ Finset.range (n i), g k x ∂μ := by
      rw [MeasureTheory.integral_const_mul]
    _ = C i * ∑ k ∈ Finset.range (n i), ∫ x, g k x ∂μ := by
      rw [MeasureTheory.integral_finsetSum _ (fun k _ => hg k)]
    _ ≤ C i * ∑ k ∈ Finset.range (n i), K k :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k _ => hK k) (hC i)

end DifferentialGeometry.Analysis

end

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [CompactSpace M] in
omit [I.Boundaryless] in
private theorem grid_h1_low
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (P : SmoothCcTensor g 0 2)
    (K C : ℕ → ℝ)
    (hgrid : ∀ k : ℕ, k ≤ 2 →
      MeasureTheory.Integrable (Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k)
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤ K k)
    (hC : ∀ i, 0 ≤ C i)
    (Φ : SmoothCcTensor g r s)
    (hΦ : ∀ (i : ℕ), i < 2 → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ).toSection x) ≤
        C i * ∑ k ∈ Finset.range (i + 2),
          Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k x) :
    (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤
      ∑ i ∈ Finset.range 2,
        C i * ∑ k ∈ Finset.range (i + 2), K k := by
  classical
  let f : ℕ → M → ℝ := fun i x =>
    Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ).toSection x))
  let g' : ℕ → M → ℝ := fun k x =>
    if k ≤ 2 then Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k x else 0
  let K' : ℕ → ℝ := fun k => if k ≤ 2 then K k else 0
  have hfi : ∀ i, MeasureTheory.Integrable
      (fun x => ‖f i x‖ ^ 2) (riemannianVolumeMeasure (I := I) (M := M) g) := by
    intro i
    have hbase := Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
      (I := I) (M := M) g r (s + i) (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ)
    refine hbase.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [f, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq_nonneg
        (I := I) (M := M) g r (s + i) x _)]
  have hg : ∀ k, MeasureTheory.Integrable (g' k)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    intro k
    by_cases hk : k ≤ 2
    · simpa [g', hk] using (hgrid k hk).1
    · simp [g', hk]
  have hK : ∀ k, ∫ x, g' k x ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤ K' k := by
    intro k
    by_cases hk : k ≤ 2
    · simpa [g', K', hk] using (hgrid k hk).2
    · simp [g', K', hk]
  have hpoint : ∀ i < 2, ∀ x, ‖f i x‖ ^ 2 ≤
      C i * ∑ k ∈ Finset.range (i + 2), g' k x := by
    intro i hi x
    have hx := hΦ i hi x
    have hsum : (∑ k ∈ Finset.range (i + 2), g' k x) =
        ∑ k ∈ Finset.range (i + 2),
          Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k x := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk2 : k ≤ 2 := by
        have := Finset.mem_range.mp hk
        omega
      simp [g', hk2]
    rw [hsum]
    simpa [f, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq_nonneg
        (I := I) (M := M) g r (s + i) x _)] using hx
  have hle := DifferentialGeometry.Analysis.grid_l2_jet_sum_le
    (μ := riemannianVolumeMeasure (I := I) (M := M) g)
    (f := f) (g := g') (C := C) (K := K') (N := 2) (n := fun i => i + 2)
    hfi hg hK hC hpoint
  calc
    (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤
        ∑ i ∈ Finset.range 2,
          ∫ x, ‖f i x‖ ^ 2 ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi2 : i < 2 := Finset.mem_range.mp hi
      have hbase := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
        (I := I) (M := M) g r (s + i)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ)
        (fun x => riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ).toSection x))
        (Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
          (I := I) (M := M) g r (s + i) (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ))
        (fun x => le_rfl)
      refine hbase.trans_eq ?_
      apply MeasureTheory.integral_congr_ae
      filter_upwards with x
      simp only [f, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq_nonneg
          (I := I) (M := M) g r (s + i) x _)]
    _ ≤ ∑ i ∈ Finset.range 2,
        C i * ∑ k ∈ Finset.range (i + 2), K' k := hle
    _ = ∑ i ∈ Finset.range 2,
        C i * ∑ k ∈ Finset.range (i + 2), K k := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi2 : i < 2 := Finset.mem_range.mp hi
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      have hk2 : k ≤ 2 := by
        have := Finset.mem_range.mp hk
        omega
      simp [K', hk2]

theorem exists_uniform_lowJetGrid_h1_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {r s : ℕ} (C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g gBase Λ →
        ∀ (P : SmoothCcTensor g 0 2) (Φ : SmoothCcTensor g r s)
          (R : ℝ), 0 ≤ R →
          (∑ j ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          (∀ (i : ℕ), i < 2 → ∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ).toSection x) ≤
              C i * ∑ k ∈ Finset.range (i + 2),
                Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k x) →
          (∑ i ∈ Finset.range 2,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤ (B R) ^ 2 := by
  classical
  let K : ℝ → ℕ → ℝ := fun R k ↦
    DifferentialGeometry.Analysis.Sobolev.h2GridC
      (E := E) (I := I) (M := M) gBase Λ R k
  let Q : ℝ → ℝ := fun R ↦ ∑ i ∈ Finset.range 2,
    C i * ∑ k ∈ Finset.range (i + 2), K R k
  let B : ℝ → ℝ := fun R ↦ Real.sqrt (Q R)
  have hK : ∀ R : ℝ, 0 ≤ R → ∀ k, 0 ≤ K R k := by
    intro R _ k
    simpa only [K] using
      (DifferentialGeometry.Analysis.Sobolev.h2_grid_nonneg
        (E := E) (I := I) (M := M) gBase Λ R k)
  have hQ : ∀ R : ℝ, 0 ≤ R → 0 ≤ Q R := by
    intro R hR
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC i)
      (Finset.sum_nonneg fun k _ ↦ hK R hR k)
  refine ⟨B, fun R _ ↦ Real.sqrt_nonneg _, ?_⟩
  intro g hEq hjet1 hjet2 P Φ R hR hP hΦ
  have hgrid := DifferentialGeometry.Analysis.Sobolev.h2_grid_uniform
    (E := E) (I := I) (M := M) hDim gBase hΛ
    g hEq hjet1 hjet2 P R hR hP
  have hgr : ∀ k : ℕ, k ≤ 2 →
      MeasureTheory.Integrable (Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k)
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤ K R k := by
    intro k hk
    have hlow : Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k = fun x =>
        ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m, riemannianFiberNormSq (I := I) (M := M) g 0 (2 + e m) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 (e m) P).toSection x) := by
      rfl
    rw [hlow]
    simpa only [K] using hgrid k hk
  have hle := grid_h1_low (I := I) (M := M) g P (K R) C
    hgr hC Φ hΦ
  change _ ≤ (B R) ^ 2
  rw [show (B R) ^ 2 = Q R by
    simp only [B, Real.sq_sqrt (hQ R hR)]]
  exact hle

theorem exists_uniform_lowJetGrid_h2_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {r s : ℕ} (C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g gBase Λ →
        ∀ (P : SmoothCcTensor g 0 2) (Φ : SmoothCcTensor g r s)
          (R A : ℝ), 0 ≤ R → 0 ≤ A →
          (∑ j ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 3 P‖ ≤ A →
          (∀ (i : ℕ), i < 3 → ∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ).toSection x) ≤
              C i * ∑ k ∈ Finset.range (i + 2),
                Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k x) →
          (∑ i ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤
            (B0 R + B1 R * A) ^ 2 := by
  classical
  let K0 : ℝ → ℕ → ℝ := fun R k ↦
    DifferentialGeometry.Analysis.Sobolev.h2GridC
      (E := E) (I := I) (M := M) gBase Λ R k
  let K3 : ℝ → ℝ := fun R ↦
    DifferentialGeometry.Analysis.Sobolev.h3TopGridC
      (E := E) (I := I) (M := M) gBase Λ R
  let L : ℝ → ℕ → ℝ := fun R i ↦
    ∑ k ∈ Finset.range (i + 2), if k = 3 then 0 else K0 R k
  let T : ℝ → ℕ → ℝ := fun R i ↦
    ∑ k ∈ Finset.range (i + 2), if k = 3 then K3 R else 0
  let Q0 : ℝ → ℝ := fun R ↦
    ∑ i ∈ Finset.range 3, C i * L R i
  let Q1 : ℝ → ℝ := fun R ↦
    ∑ i ∈ Finset.range 3, C i * T R i
  let B0 : ℝ → ℝ := fun R ↦ Real.sqrt (Q0 R)
  let B1 : ℝ → ℝ := fun R ↦ Real.sqrt (Q1 R)
  have hK0 : ∀ R : ℝ, 0 ≤ R → ∀ k, 0 ≤ K0 R k := by
    intro R _ k
    simpa only [K0] using
      (DifferentialGeometry.Analysis.Sobolev.h2_grid_nonneg
        (E := E) (I := I) (M := M) gBase Λ R k)
  have hK3 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K3 R := by
    intro R _
    simpa only [K3, DifferentialGeometry.Analysis.Sobolev.h3TopGridC] using
      (DifferentialGeometry.Analysis.Sobolev.rank_two_grid_nonneg
        (E := E) (I := I) (M := M) gBase Λ 3 R)
  have hL : ∀ R : ℝ, 0 ≤ R → ∀ i, 0 ≤ L R i := by
    intro R hR i
    exact Finset.sum_nonneg fun k _ ↦ by
      by_cases hk : k = 3
      · simp only [hk, ite_eq_left]
        exact le_rfl
      · simp only [ite_eq_right hk]
        exact hK0 R hR k
  have hT : ∀ R : ℝ, 0 ≤ R → ∀ i, 0 ≤ T R i := by
    intro R hR i
    exact Finset.sum_nonneg fun k _ ↦ by
      by_cases hk : k = 3
      · simp only [hk, ite_eq_left]
        exact hK3 R hR
      · simp only [ite_eq_right hk]
        exact le_rfl
  have hQ0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ Q0 R := by
    intro R hR
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC i) (hL R hR i)
  have hQ1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ Q1 R := by
    intro R hR
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC i) (hT R hR i)
  refine ⟨B0, B1, fun R _ ↦ Real.sqrt_nonneg _,
    fun R _ ↦ Real.sqrt_nonneg _, ?_⟩
  intro g hEq hjet1 hjet2 P Φ R A hR hA hP2 htop hΦ
  have hgrid0 := DifferentialGeometry.Analysis.Sobolev.h2_grid_uniform
    (E := E) (I := I) (M := M) hDim gBase hΛ
    g hEq hjet1 hjet2 P R hR hP2
  have hgrid3 := DifferentialGeometry.Analysis.Sobolev.h3_top_grid_uniform
    (E := E) (I := I) (M := M) hDim gBase hΛ
    g hEq hjet1 hjet2 P R A hR hA hP2 htop
  let Km : ℕ → ℝ := fun k ↦ if k = 3 then K3 R * A ^ 2 else K0 R k
  have hKm : ∀ k, 0 ≤ Km k := by
    intro k
    by_cases hk : k = 3
    · simp only [Km, hk, ite_eq_left]
      exact mul_nonneg (hK3 R hR) (sq_nonneg A)
    · simp only [Km, ite_eq_right hk]
      exact hK0 R hR k
  have hgr : ∀ k : ℕ, k ≤ 3 →
      MeasureTheory.Integrable (Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k)
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤ Km k := by
    intro k hk
    have hlow : Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k =
        fun x => ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g 0 (2 + e m) x
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 (e m) P).toSection x) := by
      rfl
    rw [hlow]
    by_cases hk3 : k = 3
    · subst k
      simpa only [Km, ite_eq_left, K3, Nat.reduceAdd] using hgrid3
    · have hk2 : k ≤ 2 := by omega
      simpa only [Km, ite_eq_right hk3, K0] using hgrid0 k hk2
  let f : ℕ → M → ℝ := fun i x =>
    Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ).toSection x))
  let g' : ℕ → M → ℝ := fun k x =>
    if k ≤ 3 then Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k x else 0
  have hfi : ∀ i, MeasureTheory.Integrable
      (fun x => ‖f i x‖ ^ 2) (riemannianVolumeMeasure (I := I) (M := M) g) := by
    intro i
    have hbase := Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
      (I := I) (M := M) g r (s + i) (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ)
    refine hbase.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [f, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq_nonneg
        (I := I) (M := M) g r (s + i) x _)]
  have hg : ∀ k, MeasureTheory.Integrable (g' k)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    intro k
    by_cases hk : k ≤ 3
    · simpa [g', hk] using (hgr k hk).1
    · simp [g', hk]
  have hK : ∀ k, ∫ x, g' k x ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤ Km k := by
    intro k
    by_cases hk : k ≤ 3
    · simpa [g', hk] using (hgr k hk).2
    · simpa [g', hk] using hKm k
  have hpoint : ∀ i < 3, ∀ x, ‖f i x‖ ^ 2 ≤
      C i * ∑ k ∈ Finset.range (i + 2), g' k x := by
    intro i hi x
    have hx := hΦ i hi x
    have hsum : (∑ k ∈ Finset.range (i + 2), g' k x) =
        ∑ k ∈ Finset.range (i + 2),
          Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k x := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk3 : k ≤ 3 := by
        have := Finset.mem_range.mp hk
        omega
      simp [g', hk3]
    rw [hsum]
    simpa [f, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq_nonneg
        (I := I) (M := M) g r (s + i) x _)] using hx
  have hle_sum := DifferentialGeometry.Analysis.grid_l2_jet_sum_le
    (μ := riemannianVolumeMeasure (I := I) (M := M) g)
    (f := f) (g := g') (C := C) (K := Km) (N := 3) (n := fun i => i + 2)
    hfi hg hK hC hpoint
  have hle : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤
        ∑ i ∈ Finset.range 3,
          C i * ∑ k ∈ Finset.range (i + 2), Km k := by
    calc
      (∑ i ∈ Finset.range 3,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤
          ∑ i ∈ Finset.range 3,
            ∫ x, ‖f i x‖ ^ 2 ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
        apply Finset.sum_le_sum
        intro i hi
        have hbase := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
          (I := I) (M := M) g r (s + i)
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ)
          (fun x => riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ).toSection x))
          (Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
            (I := I) (M := M) g r (s + i) (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ))
          (fun x => le_rfl)
        refine hbase.trans_eq ?_
        apply MeasureTheory.integral_congr_ae
        filter_upwards with x
        simp only [f, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq_nonneg
            (I := I) (M := M) g r (s + i) x _)]
      _ ≤ ∑ i ∈ Finset.range 3,
          C i * ∑ k ∈ Finset.range (i + 2), Km k := hle_sum
  have hsplit : ∀ i : ℕ,
      (∑ k ∈ Finset.range (i + 2), Km k) = L R i + T R i * A ^ 2 := by
    intro i
    simp only [L, T]
    calc
      _ = ∑ k ∈ Finset.range (i + 2),
          ((if k = 3 then 0 else K0 R k) +
            (if k = 3 then K3 R else 0) * A ^ 2) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k = 3
        · simp only [Km, hk, ite_eq_left, zero_add]
        · simp only [Km, ite_eq_right hk, zero_mul, add_zero]
      _ = (∑ k ∈ Finset.range (i + 2), if k = 3 then 0 else K0 R k) +
          ∑ k ∈ Finset.range (i + 2),
            (if k = 3 then K3 R else 0) * A ^ 2 := by
        rw [Finset.sum_add_distrib]
      _ = (∑ k ∈ Finset.range (i + 2), if k = 3 then 0 else K0 R k) +
          (∑ k ∈ Finset.range (i + 2), if k = 3 then K3 R else 0) *
            A ^ 2 := by
        rw [Finset.sum_mul]
  have hQeq :
      (∑ i ∈ Finset.range 3,
        C i * ∑ k ∈ Finset.range (i + 2), Km k) =
        Q0 R + Q1 R * A ^ 2 := by
    calc
      _ = ∑ i ∈ Finset.range 3,
          (C i * L R i + (C i * T R i) * A ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hsplit i, mul_add, mul_assoc]
      _ = (∑ i ∈ Finset.range 3, C i * L R i) +
          ∑ i ∈ Finset.range 3, (C i * T R i) * A ^ 2 := by
        rw [Finset.sum_add_distrib]
      _ = Q0 R + Q1 R * A ^ 2 := by
        simp only [Q0, Q1, Finset.sum_mul]
  rw [hQeq] at hle
  calc
    _ ≤ Q0 R + Q1 R * A ^ 2 := hle
    _ = (B0 R) ^ 2 + (B1 R * A) ^ 2 := by
      simp only [B0, B1, mul_pow, Real.sq_sqrt (hQ0 R hR),
        Real.sq_sqrt (hQ1 R hR)]
    _ ≤ (B0 R + B1 R * A) ^ 2 := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg (Q0 R))
        (mul_nonneg (Real.sqrt_nonneg (Q1 R)) hA)]

theorem exists_uniform_lowJetGrid_h2_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {r s : ℕ} (C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g gBase Λ →
        ∀ (P : SmoothCcTensor g 0 2) (Φ : SmoothCcTensor g r s)
          (R : ℝ), 0 ≤ R →
          (∑ j ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          (∀ (i : ℕ), i < 3 → ∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ).toSection x) ≤
              C i * ∑ k ∈ Finset.range (i + 1),
                Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k x) →
          (∑ i ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤ (B R) ^ 2 := by
  classical
  let K : ℝ → ℕ → ℝ := fun R k ↦
    DifferentialGeometry.Analysis.Sobolev.h2GridC
      (E := E) (I := I) (M := M) gBase Λ R k
  let Q : ℝ → ℝ := fun R ↦ ∑ i ∈ Finset.range 3,
    C i * ∑ k ∈ Finset.range (i + 1), K R k
  let B : ℝ → ℝ := fun R ↦ Real.sqrt (Q R)
  have hK : ∀ R : ℝ, 0 ≤ R → ∀ k, 0 ≤ K R k := by
    intro R _ k
    simpa only [K] using
      (DifferentialGeometry.Analysis.Sobolev.h2_grid_nonneg
        (E := E) (I := I) (M := M) gBase Λ R k)
  have hQ : ∀ R : ℝ, 0 ≤ R → 0 ≤ Q R := by
    intro R hR
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC i)
      (Finset.sum_nonneg fun k _ ↦ hK R hR k)
  refine ⟨B, fun R _ ↦ Real.sqrt_nonneg _, ?_⟩
  intro g hEq hjet1 hjet2 P Φ R hR hP hΦ
  have hgrid := DifferentialGeometry.Analysis.Sobolev.h2_grid_uniform
    (E := E) (I := I) (M := M) hDim gBase hΛ
    g hEq hjet1 hjet2 P R hR hP
  have hgr : ∀ k : ℕ, k ≤ 2 →
      MeasureTheory.Integrable (Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k)
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤ K R k := by
    intro k hk
    have hlow : Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k =
        fun x => ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g 0 (2 + e m) x
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 (e m) P).toSection x) := by
      rfl
    rw [hlow]
    simpa only [K] using hgrid k hk
  let f : ℕ → M → ℝ := fun i x =>
    Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ).toSection x))
  let g' : ℕ → M → ℝ := fun k x =>
    if k ≤ 2 then Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k x else 0
  have hfi : ∀ i, MeasureTheory.Integrable
      (fun x => ‖f i x‖ ^ 2) (riemannianVolumeMeasure (I := I) (M := M) g) := by
    intro i
    have hbase := Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
      (I := I) (M := M) g r (s + i) (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ)
    refine hbase.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [f, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq_nonneg
        (I := I) (M := M) g r (s + i) x _)]
  have hg : ∀ k, MeasureTheory.Integrable (g' k)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    intro k
    by_cases hk : k ≤ 2
    · simpa [g', hk] using (hgr k hk).1
    · simp [g', hk]
  have hK : ∀ k, ∫ x, g' k x ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤ K R k := by
    intro k
    by_cases hk : k ≤ 2
    · simpa [g', hk] using (hgr k hk).2
    · simpa [g', hk] using hK R hR k
  have hpoint : ∀ i < 3, ∀ x, ‖f i x‖ ^ 2 ≤
      C i * ∑ k ∈ Finset.range (i + 1), g' k x := by
    intro i hi x
    have hx := hΦ i hi x
    have hsum : (∑ k ∈ Finset.range (i + 1), g' k x) =
        ∑ k ∈ Finset.range (i + 1),
          Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k x := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk2 : k ≤ 2 := by
        have := Finset.mem_range.mp hk
        omega
      simp [g', hk2]
    rw [hsum]
    simpa [f, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq_nonneg
        (I := I) (M := M) g r (s + i) x _)] using hx
  have hle_sum := DifferentialGeometry.Analysis.grid_l2_jet_sum_le
    (μ := riemannianVolumeMeasure (I := I) (M := M) g)
    (f := f) (g := g') (C := C) (K := K R) (N := 3) (n := fun i => i + 1)
    hfi hg hK hC hpoint
  have hle : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤
        ∑ i ∈ Finset.range 3,
          C i * ∑ k ∈ Finset.range (i + 1), K R k := by
    calc
      (∑ i ∈ Finset.range 3,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤
          ∑ i ∈ Finset.range 3,
            ∫ x, ‖f i x‖ ^ 2 ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
        apply Finset.sum_le_sum
        intro i hi
        have hbase := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
          (I := I) (M := M) g r (s + i)
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ)
          (fun x => riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ).toSection x))
          (Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
            (I := I) (M := M) g r (s + i) (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ))
          (fun x => le_rfl)
        refine hbase.trans_eq ?_
        apply MeasureTheory.integral_congr_ae
        filter_upwards with x
        simp only [f, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq_nonneg
            (I := I) (M := M) g r (s + i) x _)]
      _ ≤ ∑ i ∈ Finset.range 3,
          C i * ∑ k ∈ Finset.range (i + 1), K R k := hle_sum
  change _ ≤ (B R) ^ 2
  rw [show (B R) ^ 2 = Q R by
    simp only [B, Real.sq_sqrt (hQ R hR)]]
  exact hle

theorem exists_uniform_jetGrid_h1_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {r s : ℕ} (C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g gBase Λ →
        ∀ (P : SmoothCcTensor g 0 2) (Φ : SmoothCcTensor g r s)
          (R A : ℝ), 0 ≤ R → 0 ≤ A →
          (∑ j ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 3 P‖ ≤ A →
          (∀ (i : ℕ), i < 2 → ∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ).toSection x) ≤
              C i * ∑ k ∈ Finset.range (i + 3),
                Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k x) →
          (∑ i ∈ Finset.range 2,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤
            (B0 R + B1 R * A) ^ 2 := by
  classical
  let K0 : ℝ → ℕ → ℝ := fun R k ↦
    DifferentialGeometry.Analysis.Sobolev.h2GridC
      (E := E) (I := I) (M := M) gBase Λ R k
  let K3 : ℝ → ℝ := fun R ↦
    DifferentialGeometry.Analysis.Sobolev.h3TopGridC
      (E := E) (I := I) (M := M) gBase Λ R
  let L : ℝ → ℕ → ℝ := fun R i ↦
    ∑ k ∈ Finset.range (i + 3), if k = 3 then 0 else K0 R k
  let T : ℝ → ℕ → ℝ := fun R i ↦
    ∑ k ∈ Finset.range (i + 3), if k = 3 then K3 R else 0
  let Q0 : ℝ → ℝ := fun R ↦
    ∑ i ∈ Finset.range 2, C i * L R i
  let Q1 : ℝ → ℝ := fun R ↦
    ∑ i ∈ Finset.range 2, C i * T R i
  let B0 : ℝ → ℝ := fun R ↦ Real.sqrt (Q0 R)
  let B1 : ℝ → ℝ := fun R ↦ Real.sqrt (Q1 R)
  have hK0 : ∀ R : ℝ, 0 ≤ R → ∀ k, 0 ≤ K0 R k := by
    intro R _ k
    simpa only [K0] using
      (DifferentialGeometry.Analysis.Sobolev.h2_grid_nonneg
        (E := E) (I := I) (M := M) gBase Λ R k)
  have hK3 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K3 R := by
    intro R _
    simpa only [K3, DifferentialGeometry.Analysis.Sobolev.h3TopGridC] using
      (DifferentialGeometry.Analysis.Sobolev.rank_two_grid_nonneg
        (E := E) (I := I) (M := M) gBase Λ 3 R)
  have hL : ∀ R : ℝ, 0 ≤ R → ∀ i, 0 ≤ L R i := by
    intro R hR i
    exact Finset.sum_nonneg fun k _ ↦ by
      by_cases hk : k = 3
      · simp only [hk, ite_eq_left]
        exact le_rfl
      · simp only [ite_eq_right hk]
        exact hK0 R hR k
  have hT : ∀ R : ℝ, 0 ≤ R → ∀ i, 0 ≤ T R i := by
    intro R hR i
    exact Finset.sum_nonneg fun k _ ↦ by
      by_cases hk : k = 3
      · simp only [hk, ite_eq_left]
        exact hK3 R hR
      · simp only [ite_eq_right hk]
        exact le_rfl
  have hQ0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ Q0 R := by
    intro R hR
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC i) (hL R hR i)
  have hQ1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ Q1 R := by
    intro R hR
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC i) (hT R hR i)
  refine ⟨B0, B1, fun R _ ↦ Real.sqrt_nonneg _,
    fun R _ ↦ Real.sqrt_nonneg _, ?_⟩
  intro g hEq hjet1 hjet2 P Φ R A hR hA hP2 htop hΦ
  have hgrid0 := DifferentialGeometry.Analysis.Sobolev.h2_grid_uniform
    (E := E) (I := I) (M := M) hDim gBase hΛ
    g hEq hjet1 hjet2 P R hR hP2
  have hgrid3 := DifferentialGeometry.Analysis.Sobolev.h3_top_grid_uniform
    (E := E) (I := I) (M := M) hDim gBase hΛ
    g hEq hjet1 hjet2 P R A hR hA hP2 htop
  let Km : ℕ → ℝ := fun k ↦ if k = 3 then K3 R * A ^ 2 else K0 R k
  have hKm : ∀ k, 0 ≤ Km k := by
    intro k
    by_cases hk : k = 3
    · simp only [Km, hk, ite_eq_left]
      exact mul_nonneg (hK3 R hR) (sq_nonneg A)
    · simp only [Km, ite_eq_right hk]
      exact hK0 R hR k
  have hgr : ∀ k : ℕ, k ≤ 3 →
      MeasureTheory.Integrable (Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k)
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤ Km k := by
    intro k hk
    have hlow : Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k =
        fun x => ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g 0 (2 + e m) x
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 (e m) P).toSection x) := by
      rfl
    rw [hlow]
    by_cases hk3 : k = 3
    · subst k
      simpa only [Km, ite_eq_left, K3, Nat.reduceAdd] using hgrid3
    · have hk2 : k ≤ 2 := by omega
      simpa only [Km, ite_eq_right hk3, K0] using hgrid0 k hk2
  let f : ℕ → M → ℝ := fun i x =>
    Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ).toSection x))
  let g' : ℕ → M → ℝ := fun k x =>
    if k ≤ 3 then Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k x else 0
  have hfi : ∀ i, MeasureTheory.Integrable
      (fun x => ‖f i x‖ ^ 2) (riemannianVolumeMeasure (I := I) (M := M) g) := by
    intro i
    have hbase := Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
      (I := I) (M := M) g r (s + i) (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ)
    refine hbase.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [f, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq_nonneg
        (I := I) (M := M) g r (s + i) x _)]
  have hg : ∀ k, MeasureTheory.Integrable (g' k)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    intro k
    by_cases hk : k ≤ 3
    · simpa [g', hk] using (hgr k hk).1
    · simp [g', hk]
  have hK : ∀ k, ∫ x, g' k x ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤ Km k := by
    intro k
    by_cases hk : k ≤ 3
    · simpa [g', hk] using (hgr k hk).2
    · simpa [g', hk] using hKm k
  have hpoint : ∀ i < 2, ∀ x, ‖f i x‖ ^ 2 ≤
      C i * ∑ k ∈ Finset.range (i + 3), g' k x := by
    intro i hi x
    have hx := hΦ i hi x
    have hsum : (∑ k ∈ Finset.range (i + 3), g' k x) =
        ∑ k ∈ Finset.range (i + 3),
          Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k x := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk3 : k ≤ 3 := by
        have := Finset.mem_range.mp hk
        omega
      simp [g', hk3]
    rw [hsum]
    simpa [f, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq_nonneg
        (I := I) (M := M) g r (s + i) x _)] using hx
  have hle_sum := DifferentialGeometry.Analysis.grid_l2_jet_sum_le
    (μ := riemannianVolumeMeasure (I := I) (M := M) g)
    (f := f) (g := g') (C := C) (K := Km) (N := 2) (n := fun i => i + 3)
    hfi hg hK hC hpoint
  have hle : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤
        ∑ i ∈ Finset.range 2,
          C i * ∑ k ∈ Finset.range (i + 3), Km k := by
    calc
      (∑ i ∈ Finset.range 2,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤
          ∑ i ∈ Finset.range 2,
            ∫ x, ‖f i x‖ ^ 2 ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
        apply Finset.sum_le_sum
        intro i hi
        have hbase := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
          (I := I) (M := M) g r (s + i)
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ)
          (fun x => riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ).toSection x))
          (Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
            (I := I) (M := M) g r (s + i) (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ))
          (fun x => le_rfl)
        refine hbase.trans_eq ?_
        apply MeasureTheory.integral_congr_ae
        filter_upwards with x
        simp only [f, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq_nonneg
            (I := I) (M := M) g r (s + i) x _)]
      _ ≤ ∑ i ∈ Finset.range 2,
          C i * ∑ k ∈ Finset.range (i + 3), Km k := hle_sum
  have hsplit : ∀ i : ℕ,
      (∑ k ∈ Finset.range (i + 3), Km k) = L R i + T R i * A ^ 2 := by
    intro i
    simp only [L, T]
    calc
      _ = ∑ k ∈ Finset.range (i + 3),
          ((if k = 3 then 0 else K0 R k) +
            (if k = 3 then K3 R else 0) * A ^ 2) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k = 3
        · simp only [Km, hk, ite_eq_left, zero_add]
        · simp only [Km, ite_eq_right hk, zero_mul, add_zero]
      _ = (∑ k ∈ Finset.range (i + 3), if k = 3 then 0 else K0 R k) +
          ∑ k ∈ Finset.range (i + 3),
            (if k = 3 then K3 R else 0) * A ^ 2 := by
        rw [Finset.sum_add_distrib]
      _ = (∑ k ∈ Finset.range (i + 3), if k = 3 then 0 else K0 R k) +
          (∑ k ∈ Finset.range (i + 3), if k = 3 then K3 R else 0) *
            A ^ 2 := by
        rw [Finset.sum_mul]
  have hQeq :
      (∑ i ∈ Finset.range 2,
        C i * ∑ k ∈ Finset.range (i + 3), Km k) =
        Q0 R + Q1 R * A ^ 2 := by
    calc
      _ = ∑ i ∈ Finset.range 2,
          (C i * L R i + (C i * T R i) * A ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hsplit i, mul_add, mul_assoc]
      _ = (∑ i ∈ Finset.range 2, C i * L R i) +
          ∑ i ∈ Finset.range 2, (C i * T R i) * A ^ 2 := by
        rw [Finset.sum_add_distrib]
      _ = Q0 R + Q1 R * A ^ 2 := by
        simp only [Q0, Q1, Finset.sum_mul]
  rw [hQeq] at hle
  calc
    _ ≤ Q0 R + Q1 R * A ^ 2 := hle
    _ = (B0 R) ^ 2 + (B1 R * A) ^ 2 := by
      simp only [B0, B1, mul_pow, Real.sq_sqrt (hQ0 R hR),
        Real.sq_sqrt (hQ1 R hR)]
    _ ≤ (B0 R + B1 R * A) ^ 2 := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg (Q0 R))
        (mul_nonneg (Real.sqrt_nonneg (Q1 R)) hA)]

end DifferentialGeometry.Analysis.Sobolev

end

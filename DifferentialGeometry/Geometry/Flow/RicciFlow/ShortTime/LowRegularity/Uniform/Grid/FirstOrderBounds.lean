module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Uniform.Sobolev.GagliardoNirenberg
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.JetBounds
public import DifferentialGeometry.Analysis.Integration.L2.GridBounds

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

local instance FirstOrderBounds.instCompleteSpace_differentialGeometry : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : MeasurableSpace M := borel M

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [CompactSpace M] in
private theorem grid_h1_low
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (P : SmoothCcTensor g 0 2)
    (K C : ℕ → ℝ)
    (hgrid : ∀ k : ℕ, k ≤ 2 →
      MeasureTheory.Integrable (lowJetGrid (I := I) (M := M) g P k)
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, lowJetGrid (I := I) (M := M) g P k x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤ K k)
    (hC : ∀ i, 0 ≤ C i)
    (Φ : SmoothCcTensor g r s)
    (hΦ : ∀ (i : ℕ), i < 2 → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
          ((iteratedCovGrad (I := I) g r s i Φ).toSection x) ≤
        C i * ∑ k ∈ Finset.range (i + 2),
          lowJetGrid (I := I) (M := M) g P k x) :
    (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤
      ∑ i ∈ Finset.range 2,
        C i * ∑ k ∈ Finset.range (i + 2), K k := by
  classical
  let f : ℕ → M → ℝ := fun i x =>
    Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
      ((iteratedCovGrad (I := I) g r s i Φ).toSection x))
  let g' : ℕ → M → ℝ := fun k x =>
    if k ≤ 2 then lowJetGrid (I := I) (M := M) g P k x else 0
  let K' : ℕ → ℝ := fun k => if k ≤ 2 then K k else 0
  have hfi : ∀ i, MeasureTheory.Integrable
      (fun x => ‖f i x‖ ^ 2) (riemannianVolumeMeasure (I := I) (M := M) g) := by
    intro i
    have hbase := integrable_riemannianFiberNormSq_toSection
      (I := I) (M := M) g r (s + i) (iteratedCovGrad (I := I) g r s i Φ)
    refine hbase.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [f, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (DifferentialGeometry.TensorMetric.riemannianFiberNormSq_nonneg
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
          lowJetGrid (I := I) (M := M) g P k x := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk2 : k ≤ 2 := by
        have := Finset.mem_range.mp hk
        omega
      simp [g', hk2]
    rw [hsum]
    simpa [f, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (DifferentialGeometry.TensorMetric.riemannianFiberNormSq_nonneg
        (I := I) (M := M) g r (s + i) x _)] using hx
  have hle := DifferentialGeometry.Analysis.grid_l2_jet_sum_le
    (μ := riemannianVolumeMeasure (I := I) (M := M) g)
    (f := f) (g := g') (C := C) (K := K') (N := 2) (n := fun i => i + 2)
    hfi hg hK hC hpoint
  calc
    (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤
        ∑ i ∈ Finset.range 2,
          ∫ x, ‖f i x‖ ^ 2 ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi2 : i < 2 := Finset.mem_range.mp hi
      have hbase := normSq_le_integral_of_pointwise_fiberNormSq_le_rs
        (I := I) (M := M) g r (s + i)
        (iteratedCovGrad (I := I) g r s i Φ)
        (fun x => riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
          ((iteratedCovGrad (I := I) g r s i Φ).toSection x))
        (integrable_riemannianFiberNormSq_toSection
          (I := I) (M := M) g r (s + i) (iteratedCovGrad (I := I) g r s i Φ))
        (fun x => le_rfl)
      refine hbase.trans_eq ?_
      apply MeasureTheory.integral_congr_ae
      filter_upwards with x
      simp only [f, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (DifferentialGeometry.TensorMetric.riemannianFiberNormSq_nonneg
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

theorem h1_low_uniform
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
            ‖iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          (∀ (i : ℕ), i < 2 → ∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
                ((iteratedCovGrad (I := I) g r s i Φ).toSection x) ≤
              C i * ∑ k ∈ Finset.range (i + 2),
                lowJetGrid (I := I) (M := M) g P k x) →
          (∑ i ∈ Finset.range 2,
            ‖iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤ (B R) ^ 2 := by
  classical
  let K : ℝ → ℕ → ℝ := fun R k ↦
    DifferentialGeometry.RicciFlow.h2GridC
      (E := E) (I := I) (M := M) gBase Λ R k
  let Q : ℝ → ℝ := fun R ↦ ∑ i ∈ Finset.range 2,
    C i * ∑ k ∈ Finset.range (i + 2), K R k
  let B : ℝ → ℝ := fun R ↦ Real.sqrt (Q R)
  have hK : ∀ R : ℝ, 0 ≤ R → ∀ k, 0 ≤ K R k := by
    intro R _ k
    simpa only [K] using
      (DifferentialGeometry.RicciFlow.h2_grid_nonneg
        (E := E) (I := I) (M := M) gBase Λ R k)
  have hQ : ∀ R : ℝ, 0 ≤ R → 0 ≤ Q R := by
    intro R hR
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC i)
      (Finset.sum_nonneg fun k _ ↦ hK R hR k)
  refine ⟨B, fun R _ ↦ Real.sqrt_nonneg _, ?_⟩
  intro g hEq hjet1 hjet2 P Φ R hR hP hΦ
  have hgrid := DifferentialGeometry.RicciFlow.h2_grid_uniform
    (E := E) (I := I) (M := M) hDim gBase hΛ
    g hEq hjet1 hjet2 P R hR hP
  have hgr : ∀ k : ℕ, k ≤ 2 →
      MeasureTheory.Integrable (lowJetGrid (I := I) (M := M) g P k)
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, lowJetGrid (I := I) (M := M) g P k x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤ K R k := by
    intro k hk
    have hlow : lowJetGrid (I := I) (M := M) g P k = fun x =>
        ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m, riemannianFiberNormSq (I := I) (M := M) g 0 (2 + e m) x
              ((iteratedCovGrad (I := I) g 0 2 (e m) P).toSection x) := by
      rfl
    rw [hlow]
    simpa only [K] using hgrid k hk
  have hle := grid_h1_low (I := I) (M := M) g P (K R) C
    hgr hC Φ hΦ
  change _ ≤ (B R) ^ 2
  rw [show (B R) ^ 2 = Q R by
    simp only [B, Real.sq_sqrt (hQ R hR)]]
  exact hle

end DifferentialGeometry.RicciFlow.IntrinsicSpectral

end

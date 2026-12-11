module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.JetBounds

public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

theorem exists_covariantJet_h1_bound_of_lowJetGrid
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (C : ℕ → ℝ)
    (hC : ∀ i, 0 ≤ C i) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (P : SmoothCcTensor g 0 2) (Φ : SmoothCcTensor g r s)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 3 P‖ ≤ A →
        (∀ (i : ℕ), i < 2 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ).toSection x) ≤
            C i * ∑ k ∈ Finset.range (i + 3),
              DifferentialGeometry.Analysis.Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k x) →
        (∑ i ∈ Finset.range 2,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤
          (B0 R + B1 R * A) ^ 2 := by
  classical
  obtain ⟨K0, hK0, hgrid0⟩ := h2_grid_int (I := I) (M := M) hDim g
  obtain ⟨K3, hK3, hgrid3⟩ := h3_top_grid_int (I := I) (M := M) hDim g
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
  have hL : ∀ R : ℝ, 0 ≤ R → ∀ i, 0 ≤ L R i := by
    intro R hR i
    exact Finset.sum_nonneg fun k _ ↦ by
      by_cases hk : k = 3
      · simp [hk]
      · simp only [ite_eq_right hk]
        exact hK0 R hR k
  have hT : ∀ R : ℝ, 0 ≤ R → ∀ i, 0 ≤ T R i := by
    intro R hR i
    exact Finset.sum_nonneg fun k _ ↦ by
      by_cases hk : k = 3
      · simp only [hk, ite_eq_left]
        exact hK3 R hR
      · simp [hk]
  have hQ0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ Q0 R := by
    intro R hR
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC i) (hL R hR i)
  have hQ1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ Q1 R := by
    intro R hR
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC i) (hT R hR i)
  refine ⟨B0, B1, fun R _ ↦ Real.sqrt_nonneg _,
    fun R _ ↦ Real.sqrt_nonneg _, ?_⟩
  intro P Φ R A hR hA hP2 htop hΦ
  let Km : ℕ → ℝ := fun k ↦ if k = 3 then K3 R * A ^ 2 else K0 R k
  have hKm : ∀ k, 0 ≤ Km k := by
    intro k
    by_cases hk : k = 3
    · simp only [Km, hk, ite_eq_left]
      exact mul_nonneg (hK3 R hR) (sq_nonneg A)
    · simp only [Km, ite_eq_right hk]
      exact hK0 R hR k
  have hgr : ∀ k : ℕ, k ≤ 3 →
      MeasureTheory.Integrable (DifferentialGeometry.Analysis.Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k)
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, DifferentialGeometry.Analysis.Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤ Km k := by
    intro k hk
    have hlow : DifferentialGeometry.Analysis.Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k = fun x =>
        ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m, riemannianFiberNormSq (I := I) (M := M) g 0 (2 + e m) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 (e m) P).toSection x) := by
      rfl
    rw [hlow]
    by_cases hk3 : k = 3
    · subst k
      simpa only [Km, ite_eq_left, Nat.reduceAdd] using
        hgrid3 P R A hR hA hP2 htop
    · have hk2 : k ≤ 2 := by omega
      simpa only [Km, ite_eq_right hk3] using
        hgrid0 P R hR hP2 k hk2
  have hle := Parabolic.RicciLinearization.grid_h1_le (I := I) (M := M) g P Km C
    hgr hC Φ hΦ
  have hsplit : ∀ i : ℕ,
      (∑ k ∈ Finset.range (i + 3), Km k) = L R i + T R i * A ^ 2 := by
    intro i
    simp only [L, T]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k = 3
    · simp only [Km, hk, ite_eq_left]
      ring
    · simp only [Km, ite_eq_right hk]
      ring
  have hQeq :
      (∑ i ∈ Finset.range 2,
        C i * ∑ k ∈ Finset.range (i + 3), Km k) =
        Q0 R + Q1 R * A ^ 2 := by
    calc
      _ = ∑ i ∈ Finset.range 2,
          (C i * L R i + (C i * T R i) * A ^ 2) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hsplit i]
            ring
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

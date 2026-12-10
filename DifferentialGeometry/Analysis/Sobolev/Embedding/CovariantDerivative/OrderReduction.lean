module

public import DifferentialGeometry.Analysis.Sobolev.Embedding.CovariantDerivative.Cm

public section

section

open Bundle Manifold MeasureTheory Set Filter Topology Metric DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem iteratedCovGradSobolevNorm_zero
    (g : SmoothRiemannianMetric I M) (r s k : ℕ) (T : SmoothCcTensor g r s) :
    iteratedCovGradSobolevNorm g r s k 0 T =
      ‖TensorHilbert.Hilbert.toHs (g := g) (r := r) (s := s) (2 * k) T‖ := by
  unfold iteratedCovGradSobolevNorm
  simp

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem toHs_norm_le_succ
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (σ : ℕ)
    (T' : SmoothCcTensor g r s) :
    ‖TensorHilbert.Hilbert.toHs (g := g) (r := r) (s := s) σ T'‖ ≤
      ‖TensorHilbert.Hilbert.toHs (g := g) (r := r) (s := s) (σ + 1) T'‖ := by
  rw [tensorPouSobolevHilbert_norm_eq, tensorPouSobolevHilbert_norm_eq]
  refine ENNReal.toReal_mono ?_ (tensorPouSobolevHsNorm_le_succ (I := I) (M := M) g σ T')
  exact (tensorPouSobolevHsNorm_lt_top (I := I) (M := M) g (σ + 1) T').ne

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem toHs_norm_mono_order
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {σ τ : ℕ} (hστ : σ ≤ τ)
    (T' : SmoothCcTensor g r s) :
    ‖TensorHilbert.Hilbert.toHs (g := g) (r := r) (s := s) σ T'‖ ≤
      ‖TensorHilbert.Hilbert.toHs (g := g) (r := r) (s := s) τ T'‖ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hστ
  clear hστ
  induction d with
  | zero => simp
  | succ d ih =>
      refine le_trans ih ?_
      rw [show σ + (d + 1) = (σ + d) + 1 from by ring]
      exact toHs_norm_le_succ (I := I) (M := M) g (σ + d) T'

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem iteratedCovGradSobolevNorm_le_topOrder
    (g : SmoothRiemannianMetric I M) (r s k j : ℕ) (T : SmoothCcTensor g r s) :
    iteratedCovGradSobolevNorm g r s k j T ≤
      ‖TensorHilbert.Hilbert.toHs (g := g) (r := r) (s := s + j) (2 * k)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad g r s j T)‖ := by
  unfold iteratedCovGradSobolevNorm
  exact toHs_norm_mono_order (I := I) (M := M) g
    (by omega : 2 * (k - j) ≤ 2 * k) (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad g r s j T)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [BoundarylessManifold I M] in
theorem iteratedCovGrad_toSobolev_embedding_Cm_of_rankBound
    (g : SmoothRiemannianMetric I M) (r s k m : ℕ)
    (h_super : 2 * k > Module.finrank ℝ E + 2 * m)
    (Cred : ℝ)
    (h_rank : ∀ (T : SmoothCcTensor g r s), ∀ j ∈ Finset.range (m + 1),
      ‖TensorHilbert.Hilbert.toHs (g := g) (r := r) (s := s + j) (2 * k)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad g r s j T)‖ ≤
        Cred * ‖TensorHilbert.Hilbert.toHs (g := g) (r := r) (s := s) (2 * k) T‖) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : SmoothCcTensor g r s) (x : M),
        (∑ j ∈ Finset.range (m + 1),
            (letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r (s + j) I b) :=
              DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g r (s + j)
            ‖(DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad g r s j T).toSection x‖)) ≤
          C * ((m + 1 : ℝ) * Cred) *
            ‖TensorHilbert.Hilbert.toHs (g := g) (r := r) (s := s) (2 * k) T‖ := by
  classical
  obtain ⟨C, hC_pos, hC⟩ :=
    iteratedCovGrad_toSobolev_embedding_Cm (I := I) (M := M) g r s k m h_super
  refine ⟨C, hC_pos, ?_⟩
  intro T x
  set N : ℝ := ‖TensorHilbert.Hilbert.toHs (g := g) (r := r) (s := s) (2 * k) T‖ with hN_def
  have : 0 ≤ N := norm_nonneg _
  have h_perdeg : ∀ j ∈ Finset.range (m + 1),
      iteratedCovGradSobolevNorm g r s k j T ≤ Cred * N := by
    intro j hj
    exact le_trans
      (iteratedCovGradSobolevNorm_le_topOrder (I := I) (M := M) g r s k j T)
      (h_rank T j hj)
  refine le_trans (hC T x) ?_
  have h_sum_le :
      (∑ j ∈ Finset.range (m + 1), iteratedCovGradSobolevNorm g r s k j T) ≤
        (m + 1 : ℝ) * Cred * N := by
    calc (∑ j ∈ Finset.range (m + 1), iteratedCovGradSobolevNorm g r s k j T)
        ≤ ∑ _j ∈ Finset.range (m + 1), Cred * N := Finset.sum_le_sum h_perdeg
      _ = (Finset.range (m + 1)).card • (Cred * N) := by rw [Finset.sum_const]
      _ = (m + 1 : ℝ) * (Cred * N) := by
          rw [Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ = (m + 1 : ℝ) * Cred * N := by ring
  calc C * ∑ j ∈ Finset.range (m + 1), iteratedCovGradSobolevNorm g r s k j T
      ≤ C * ((m + 1 : ℝ) * Cred * N) :=
        mul_le_mul_of_nonneg_left h_sum_le (le_of_lt hC_pos)
    _ = C * ((m + 1 : ℝ) * Cred) * N := by ring

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [BoundarylessManifold I M] in
theorem iteratedCovGrad_toSobolev_embedding_C2_of_rankBound
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (h_super : 2 * k > Module.finrank ℝ E + 4)
    (Cred : ℝ)
    (h_rank : ∀ (T : SmoothCcTensor g 0 2), ∀ j ∈ Finset.range 3,
      ‖TensorHilbert.Hilbert.toHs (g := g) (r := 0) (s := 2 + j) (2 * k)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad g 0 2 j T)‖ ≤
        Cred * ‖TensorHilbert.Hilbert.toHs (g := g) (r := 0) (s := 2) (2 * k) T‖) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : SmoothCcTensor g 0 2) (x : M),
        (∑ j ∈ Finset.range 3,
            (letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 (2 + j) I b) :=
              DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g 0 (2 + j)
            ‖(DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad g 0 2 j T).toSection x‖)) ≤
          C * ((2 + 1 : ℝ) * Cred) *
            ‖TensorHilbert.Hilbert.toHs (g := g) (r := 0) (s := 2) (2 * k) T‖ := by
  have h_super' : 2 * k > Module.finrank ℝ E + 2 * 2 := by omega
  exact iteratedCovGrad_toSobolev_embedding_Cm_of_rankBound (I := I) (M := M)
    g 0 2 k 2 h_super' Cred h_rank

end DifferentialGeometry.Analysis.Sobolev

end

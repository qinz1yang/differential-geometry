module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.GridWindow.OperatorComposition
public import DifferentialGeometry.Analysis.Sobolev.Embedding.CovariantDerivative.Pointwise

@[expose] public section

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq)

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter Topology Bundle Manifold ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
theorem iteratedCovGrad_norm_comp (g₀ : SmoothRiemannianMetric I M) (r s l m : ℕ)
    (Ψ : SmoothCcTensor g₀ r s) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r (s + l) m (CovariantGradient.iteratedCovGrad (I := I) g₀ r s l Ψ)‖ =
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r s (l + m) Ψ‖ := by
  have hnn1 : 0 ≤ ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r (s + l) m
      (CovariantGradient.iteratedCovGrad (I := I) g₀ r s l Ψ)‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r s (l + m) Ψ‖ := norm_nonneg _
  have hsq : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r (s + l) m
        (CovariantGradient.iteratedCovGrad (I := I) g₀ r s l Ψ)‖ ^ 2 =
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r s (l + m) Ψ‖ ^ 2 := by
    simp only [SmoothCcTensor.norm_def]
    rw [Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
        (I := I) (M := M) g₀ r ((s + l) + m),
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
        (I := I) (M := M) g₀ r (s + (l + m))]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    exact Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_comp (I := I) (M := M) g₀ r s l m Ψ x
  nlinarith [hsq, hnn1, hnn2,
    sq_nonneg (‖CovariantGradient.iteratedCovGrad (I := I) g₀ r (s + l) m (CovariantGradient.iteratedCovGrad (I := I) g₀ r s l Ψ)‖ -
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r s (l + m) Ψ‖)]

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
theorem covariantDerivative_grid_eq (g₀ : SmoothRiemannianMetric I M) {rb sb : ℕ}
    (P : SmoothCcTensor g₀ rb sb) (x : M) (j : ℕ) :
    GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ (CovariantGradient.iteratedCovGrad (I := I) g₀ rb sb 1 P) x j =
      GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x (1 + j) :=
  Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_comp (I := I) (M := M) g₀ rb sb 1 j P x

omit [BoundarylessManifold I M] in
theorem exists_covariantDerivative_pointwise_bound_of_jet_bounds (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ) (ha : 1 ≤ a) {R₀ : ℝ} :
    ∃ Λ₁ : ℝ, 0 ≤ Λ₁ ∧
      ∀ (T : SmoothCcTensor g₀ 0 2),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R₀) →
        ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x) ≤ Λ₁ ^ 2 :=
  DifferentialGeometry.Analysis.Sobolev.Embedding.CovariantDerivative.Pointwise.exists_covariantDerivative_pointwise_bound_of_jet_bounds
    (I := I) (M := M) g₀ a (by rw [hDim]; omega)

theorem exists_covariantDerivative_pointwise_bound_of_sobolev_ball (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ) (ha : 1 ≤ a) {R₀ : ℝ} :
    ∃ Λ₁ : ℝ, 0 ≤ Λ₁ ∧
      ∀ (T : SmoothCcTensor g₀ 0 2),
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) T‖ ≤ R₀ →
        ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x) ≤ Λ₁ ^ 2 := by
  classical
  obtain ⟨C2, hC2_nn, hC2⟩ :=
    exists_iteratedCovGrad_sum_le_smoothCcToTensorHs (I := I) (M := M) g₀ (a + 2)
  obtain ⟨Λ₁, hΛ₁_nn, hΛ₁⟩ :=
    exists_covariantDerivative_pointwise_bound_of_jet_bounds (I := I) (M := M) hDim g₀ a ha (R₀ := C2 * R₀)
  refine ⟨Λ₁, hΛ₁_nn, ?_⟩
  intro T hball
  refine hΛ₁ T (fun j hj => ?_)
  have hsum := hC2 T
  have hcast : ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a + 2 : ℕ) : ℝ) T‖ =
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) T‖ :=
    norm_smoothCc_congr (I := I) (M := M) g₀ (by push_cast; ring) T
  rw [hcast] at hsum
  have hsumB : ∑ l ∈ Finset.range (a + 2 + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T‖ ≤ C2 * R₀ :=
    le_trans hsum (mul_le_mul_of_nonneg_left hball hC2_nn)
  exact le_trans
    (Finset.single_le_sum
      (f := fun l => ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T‖)
      (fun l _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))) hsumB

def antidiagonalTupleGridWindowShiftConstant (Λ : ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (k + 1), Λ ^ m * Combinatorics.compositionGridCount m

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] in
lemma antidiagonalTupleGridWindowShiftConstant_nonneg {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (k : ℕ) : 0 ≤ antidiagonalTupleGridWindowShiftConstant Λ k :=
  Finset.sum_nonneg (fun m _ => mul_nonneg (pow_nonneg hΛ0 m)
    (Combinatorics.compositionGridCount_nonneg m))

theorem antidiagonalTupleGridWindowShift {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) {Λ : ℝ} (hΛ1 : 1 ≤ Λ)
    (h0 : b 0 ≤ Λ) (h1 : b 1 ≤ Λ) {k : ℕ} (hk : 1 ≤ k) :
    Sobolev.antidiagonalTupleGridWindow b (k + 1) ≤
      antidiagonalTupleGridWindowShiftConstant Λ k * Sobolev.antidiagonalTupleGridWindow (fun j => b (j + 1)) k := by
  simpa only [antidiagonalTupleGridWindowShiftConstant,
    Sobolev.antidiagonalTupleGridWindowShiftConstant] using
    Sobolev.antidiagonalTupleGridWindowShift (b := b) hb hΛ1 h0 h1 hk

omit [BoundarylessManifold I M] in
theorem antidiagonalTupleGridWindow_bound_to_jet_bound (g₀ : SmoothRiemannianMetric I M) {Λ₁ : ℝ} (hΛ₁0 : 0 ≤ Λ₁) :
    ∃ Kint : ℕ → ℝ, (∀ k, 0 ≤ Kint k) ∧
      ∀ (P : SmoothCcTensor g₀ 0 2),
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x) ≤ Λ₁ ^ 2) →
        ∀ (r c n w : ℕ) (X : SmoothCcTensor g₀ r c) (K : ℝ), 0 ≤ K →
          (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ r (c + n) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ r c n X).toSection x) ≤
            K * Sobolev.antidiagonalTupleGridWindow
              (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 P) x) (n + w)) →
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ r c n X‖ ^ 2 ≤
            K * (∑ k ∈ Finset.range (n + w), Kint k) *
              (1 + ∑ j ∈ Finset.range (n + w + 1),
                ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  obtain ⟨Kint, hKint_nn, hint⟩ := GridWindow.antidiagonalTupleGridWindow_bound_to_covariant_jet_bound_rs (I := I) (M := M) g₀ 0 (2 + 1) hΛ₁0
  refine ⟨Kint, hKint_nn, ?_⟩
  intro P hsup r c n w X K hK hX
  have hbase := hint (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 P) hsup r c n w X K hK hX
  refine hbase.trans ?_
  have hKK_nn : 0 ≤ K * ∑ k ∈ Finset.range (n + w), Kint k :=
    mul_nonneg hK (Finset.sum_nonneg (fun k _ => hKint_nn k))
  refine mul_le_mul_of_nonneg_left ?_ hKK_nn
  have hstep : (∑ j ∈ Finset.range (n + w),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + 1) j
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 P)‖ ^ 2) ≤
      ∑ j ∈ Finset.range (n + w + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
    have hre : (∑ j ∈ Finset.range (n + w),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + 1) j
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 P)‖ ^ 2) =
        ∑ j ∈ Finset.Ico 1 (n + w + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr (by rw [show n + w + 1 - 1 = n + w from by omega]) (fun j _ => ?_)
      rw [iteratedCovGrad_norm_comp (I := I) (M := M) g₀ 0 2 1 j P]
    rw [hre]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj => Finset.mem_range.mpr (by
        rw [Finset.mem_Ico] at hj; omega))
      (fun j _ _ => sq_nonneg _)
  linarith only [hstep]

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
theorem covariantDerivative_grid (g₀ : SmoothRiemannianMetric I M) {rb sb : ℕ}
    (P : SmoothCcTensor g₀ rb sb) (x : M) :
    (fun j => GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x (j + 1)) =
      GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ (CovariantGradient.iteratedCovGrad (I := I) g₀ rb sb 1 P) x := by
  funext j
  rw [covariantDerivative_grid_eq (I := I) (M := M) g₀ P x j, Nat.add_comm 1 j]

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
theorem antidiagonalTupleGridWindow_covariantDerivative_shift (g₀ : SmoothRiemannianMetric I M) {rb sb : ℕ}
    (P : SmoothCcTensor g₀ rb sb) {Λ : ℝ} (hΛ1 : 1 ≤ Λ)
    (hP0 : ∀ x : M, GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x 0 ≤ Λ)
    (hP1 : ∀ x : M, GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x 1 ≤ Λ)
    {r c : ℕ} (X : SmoothCcTensor g₀ r c) {KX : ℕ → ℝ} (hKX : ∀ i, 0 ≤ KX i) (u : ℕ)
    (hX : ∀ (i : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ r (c + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ r c i X).toSection x) ≤
        KX i * Sobolev.antidiagonalTupleGridWindow
          (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + u + 2))
    (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ r (c + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ r c i X).toSection x) ≤
      KX i * antidiagonalTupleGridWindowShiftConstant Λ (i + u + 1) * Sobolev.antidiagonalTupleGridWindow
        (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ (CovariantGradient.iteratedCovGrad (I := I) g₀ rb sb 1 P) x)
        (i + u + 1) := by
  refine le_trans (hX i x) ?_
  have hb := GridWindow.covariantJetFiberNormSqGrid_nonneg (I := I) (M := M) g₀ P x
  have hshift := antidiagonalTupleGridWindowShift (b := GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) hb hΛ1
    (hP0 x) (hP1 x) (k := i + u + 1) (by omega)
  rw [← covariantDerivative_grid (I := I) (M := M) g₀ P x, mul_assoc]
  exact mul_le_mul_of_nonneg_left hshift (hKX i)

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem antidiagonalTupleGridWindow_covariantDerivative_bound (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    {Λ : ℝ} (hΛ1 : 1 ≤ Λ)
    (hP0 : ∀ x : M, GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x 0 ≤ Λ)
    (hP1 : ∀ x : M, GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x 1 ≤ Λ)
    {p a b : ℕ} (Φ : SmoothCcTensor g₀ a b) (W : SmoothCcTensor g₀ p a)
    {KΦ KW : ℕ → ℝ} (hKΦ : ∀ i, 0 ≤ KΦ i) (hKW : ∀ l, 0 ≤ KW l)
    (hΦ : ∀ (i' : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ a (b + i') x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ a b i' Φ).toSection x) ≤
        KΦ i' * Sobolev.antidiagonalTupleGridWindow
          (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i' + 2))
    (hW : ∀ (l : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ p (a + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ p a l W).toSection x) ≤
        KW l * Sobolev.antidiagonalTupleGridWindow
          (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (l + 2))
    (n : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ p (b + n) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ p b n
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ p a b Φ W)).toSection x) ≤
      GridWindow.operatorFieldCompositionGridConstant (E := E) 0 0 (fun i => KΦ i * antidiagonalTupleGridWindowShiftConstant Λ (i + 1))
          (fun l => KW l * antidiagonalTupleGridWindowShiftConstant Λ (l + 1)) n *
        Sobolev.antidiagonalTupleGridWindow
          (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 P) x)
          (n + 1) := by
  have hΛ0 : (0 : ℝ) ≤ Λ := le_trans zero_le_one hΛ1
  have hKΦ' : ∀ i, 0 ≤ KΦ i * antidiagonalTupleGridWindowShiftConstant Λ (i + 1) :=
    fun i => mul_nonneg (hKΦ i) (antidiagonalTupleGridWindowShiftConstant_nonneg hΛ0 _)
  have hKW' : ∀ l, 0 ≤ KW l * antidiagonalTupleGridWindowShiftConstant Λ (l + 1) :=
    fun l => mul_nonneg (hKW l) (antidiagonalTupleGridWindowShiftConstant_nonneg hΛ0 _)
  have hΦ' := antidiagonalTupleGridWindow_covariantDerivative_shift (I := I) (M := M) g₀ P hΛ1 hP0 hP1 Φ hKΦ 0
    (fun i y => by simpa using hΦ i y)
  have hW' := antidiagonalTupleGridWindow_covariantDerivative_shift (I := I) (M := M) g₀ P hΛ1 hP0 hP1 W hKW 0
    (fun l y => by simpa using hW l y)
  simpa using GridWindow.operatorFieldComposition_antidiagonalTupleGridWindow_bound (I := I) (M := M) g₀ (u := 0) (v := 0) Φ W
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 P) hKΦ' hKW'
    (fun i' y => by simpa using hΦ' i' y) (fun l y => by simpa using hW' l y) n x

theorem antidiagonalTupleGridWindow_operatorFieldComposition_bound (g₀ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ1 : 1 ≤ Λ) :
    ∃ Kint : ℕ → ℝ, (∀ k, 0 ≤ Kint k) ∧
      ∀ (P : SmoothCcTensor g₀ 0 2),
        (∀ x : M, GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x 0 ≤ Λ) →
        (∀ x : M, GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x 1 ≤ Λ) →
        ∀ {p a b : ℕ} (Φ : SmoothCcTensor g₀ a b) (W : SmoothCcTensor g₀ p a)
          {KΦ KW : ℕ → ℝ}, (∀ i, 0 ≤ KΦ i) → (∀ l, 0 ≤ KW l) →
          (∀ (i' : ℕ) (x : M),
            riemannianFiberNormSq (I := I) (M := M) g₀ a (b + i') x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ a b i' Φ).toSection x) ≤
              KΦ i' * Sobolev.antidiagonalTupleGridWindow
                (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i' + 2)) →
          (∀ (l : ℕ) (x : M),
            riemannianFiberNormSq (I := I) (M := M) g₀ p (a + l) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ p a l W).toSection x) ≤
              KW l * Sobolev.antidiagonalTupleGridWindow
                (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (l + 2)) →
          ∀ n : ℕ,
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ p b n
                (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ p a b Φ W)‖ ^ 2 ≤
              GridWindow.operatorFieldCompositionGridConstant (E := E) 0 0 (fun i => KΦ i * antidiagonalTupleGridWindowShiftConstant Λ (i + 1))
                  (fun l => KW l * antidiagonalTupleGridWindowShiftConstant Λ (l + 1)) n *
                (∑ k ∈ Finset.range (n + 1), Kint k) *
                (1 + ∑ j ∈ Finset.range (n + 2),
                  ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  have hΛ0 : (0 : ℝ) ≤ Λ := le_trans zero_le_one hΛ1
  obtain ⟨Kint, hKint_nn, hint⟩ :=
    antidiagonalTupleGridWindow_bound_to_jet_bound (I := I) (M := M) g₀ (Λ₁ := Real.sqrt Λ) (Real.sqrt_nonneg Λ)
  refine ⟨Kint, hKint_nn, ?_⟩
  intro P hP0 hP1 p a b Φ W KΦ KW hKΦ hKW hΦ hW n
  have hsqrt : Real.sqrt Λ ^ 2 = Λ := Real.sq_sqrt hΛ0
  have hcap : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x) ≤ Real.sqrt Λ ^ 2 := by
    intro x; rw [hsqrt]; exact hP1 x
  have hKΦ' : ∀ i, 0 ≤ KΦ i * antidiagonalTupleGridWindowShiftConstant Λ (i + 1) :=
    fun i => mul_nonneg (hKΦ i) (antidiagonalTupleGridWindowShiftConstant_nonneg hΛ0 _)
  have hKW' : ∀ l, 0 ≤ KW l * antidiagonalTupleGridWindowShiftConstant Λ (l + 1) :=
    fun l => mul_nonneg (hKW l) (antidiagonalTupleGridWindowShiftConstant_nonneg hΛ0 _)
  exact hint P hcap p b n 1 (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ p a b Φ W) _
    (GridWindow.operatorFieldCompositionGridConstant_nonneg (u := 0) (v := 0) hKΦ' hKW' n)
    (fun x => antidiagonalTupleGridWindow_covariantDerivative_bound (I := I) (M := M) g₀ P hΛ1 hP0 hP1 Φ W hKΦ hKW hΦ hW n x)

end DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet

end

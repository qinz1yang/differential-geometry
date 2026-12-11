module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CometricTraceSelf
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.MixedConnectionExpansion
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.GridWindow.OperatorComposition

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg
    riemannianFiberNormSq_zero)

noncomputable section

set_option autoImplicit false

open Bundle Manifold DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.GridWindow
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition
open DifferentialGeometry.Geometry.Metric.Contraction
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem trace_grid_of
    (p : ℕ) (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ}
    (CD S : ℕ → ℝ) (hCD_nn : ∀ i, 0 ≤ CD i)
    (hCD : ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
                (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) ≤
          CD i * ∑ n ∈ Finset.range (i + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))
    (hS_nn : ∀ i, 0 ≤ S i)
    (hS : ∀ (i : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ (p + 2) (p + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ (p + 2) p i
            (cometricDoubleTraceField (I := I) g₀ p)).toSection x) ≤ S i) :
    ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
      (_htie : ∀ (y : M) (v w : TangentSpace I y),
        g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
      {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
      (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
        (ccTensorBilinSymm (I := I) g₀ P) δ)
      (σ : Equiv.Perm (Fin (p + 2))) (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ (p + 2) (p + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ (p + 2) p i
              (reindexedPureTrace (I := I) (M := M) g₀ g₁ p σ)).toSection x) ≤
          (2 * operatorFieldCompositionGridConstant (E := E) 0 0 S
              (fun l => (Module.finrank ℝ E : ℝ) ^ (p + 1) * CD l) i + 2 * S i) *
            ∑ k ∈ Finset.range (i + 1),
            Combinatorics.compositionGrid
              (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) k := by
  classical
  let Φ : SmoothCcTensor g₀ (p + 2) p := cometricDoubleTraceField (I := I) g₀ p
  let fr : ℝ := Module.finrank ℝ E
  let CQ : ℕ → ℝ := fun i =>
    operatorFieldCompositionGridConstant (E := E) 0 0 S (fun l => fr ^ (p + 1) * CD l) i
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  intro g₁ P htie δ hδ_le hδ_nonneg hbound σ i x
  let b : ℕ → ℝ := fun j =>
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)
  let G : ℝ := ∑ k ∈ Finset.range (i + 1),
    Combinatorics.compositionGrid b k
  have hb : ∀ j, 0 ≤ b j := fun j =>
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j) x _
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun k _ =>
    Combinatorics.compositionGrid_nonneg b hb k
  have hG_one : (1 : ℝ) ≤ G := by
    calc
      (1 : ℝ) = Combinatorics.compositionGrid b 0 :=
        (Combinatorics.compositionGrid_zero b).symm
      _ ≤ G := Finset.single_le_sum
        (fun k _ => Combinatorics.compositionGrid_nonneg b hb k)
        (Finset.mem_range.mpr (by omega))
  let W : SmoothCcTensor g₀ (p + 2) (p + 2) :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ (p + 1)
      (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)
  have hW : ∀ (l : ℕ) (y : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ (p + 2) ((p + 2) + l) y
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ (p + 2) (p + 2) l W).toSection y) ≤
        fr ^ (p + 1) * (CD l * Combinatorics.compositionGrid
          (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) y
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection y)) l) := by
    intro l y
    refine le_trans
      (riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo
        (I := I) (M := M) g₀ (p + 1)
        (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) l y) ?_
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hfr (p + 1))
    simpa only [Combinatorics.compositionGrid, covariantJetFiberNormSqGrid] using
      hCD g₁ P htie hδ_le hδ_nonneg hbound l y
  have hQ :
      riemannianFiberNormSq (I := I) (M := M) g₀ (p + 2) (p + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ (p + 2) p i
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ (p + 2) (p + 2) p Φ W)).toSection x) ≤
        CQ i * G := by
    have hΦ : ∀ (i' : ℕ) (y : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ (p + 2) (p + i') y
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ (p + 2) p i' Φ).toSection y) ≤
          S i' * Sobolev.antidiagonalTupleGridWindow
            (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) y
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection y)) (i' + 0 + 1) := by
      intro i' y
      calc
        _ ≤ S i' := hS i' y
        _ = S i' * 1 := (mul_one _).symm
        _ ≤ S i' * Sobolev.antidiagonalTupleGridWindow
              (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) y
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection y)) (i' + 0 + 1) :=
          mul_le_mul_of_nonneg_left
            (Sobolev.one_le_antidiagonalTupleGridWindow _
              (covariantJetFiberNormSqGrid_nonneg (I := I) (M := M) g₀ P y) (by omega))
            (hS_nn i')
    have hW' : ∀ (l : ℕ) (y : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ (p + 2) ((p + 2) + l) y
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ (p + 2) (p + 2) l W).toSection y) ≤
          (fr ^ (p + 1) * CD l) * Sobolev.antidiagonalTupleGridWindow
            (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) y
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection y)) (l + 0 + 1) := by
      intro l y
      calc
        _ ≤ fr ^ (p + 1) * (CD l * Combinatorics.compositionGrid
              (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) y
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection y)) l) := hW l y
        _ = (fr ^ (p + 1) * CD l) * Combinatorics.compositionGrid
              (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) y
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection y)) l := by ring
        _ ≤ (fr ^ (p + 1) * CD l) * Sobolev.antidiagonalTupleGridWindow
              (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) y
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection y)) (l + 0 + 1) :=
          mul_le_mul_of_nonneg_left
            (Sobolev.antidiagonalTupleGrid_le_window _
              (covariantJetFiberNormSqGrid_nonneg (I := I) (M := M) g₀ P y) (by omega))
            (mul_nonneg (pow_nonneg hfr (p + 1)) (hCD_nn l))
    have hgen := operatorFieldComposition_antidiagonalTupleGridWindow_bound (I := I) (M := M) g₀
      (p := p + 2) (a := p + 2) (b := p) 0 0 Φ W P hS_nn
      (fun l => mul_nonneg (pow_nonneg hfr (p + 1)) (hCD_nn l)) hΦ hW' i x
    exact hgen
  have hfixed :
      riemannianFiberNormSq (I := I) (M := M) g₀ (p + 2) (p + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ (p + 2) p i Φ).toSection x) ≤
        S i * G := by
    exact (hS i x).trans (by nlinarith [hS_nn i, hG_one])
  rw [reindexedPureTrace, DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq
    (I := I) (M := M) g₀ (p + 2) p
      (pureTrace (I := I) (M := M) g₀ g₁ p) σ i x]
  rw [pureTrace_split (I := I) (M := M) g₀ g₁ p,
    iteratedCovGrad_add, SmoothCcTensor.toSection_add]
  refine le_trans
    (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ (p + 2) (p + i) x _ _) ?_
  change 2 * _ + 2 * _ ≤ (2 * CQ i + 2 * S i) * G
  have hQ' := mul_le_mul_of_nonneg_left hQ (by norm_num : (0 : ℝ) ≤ 2)
  have hfixed' := mul_le_mul_of_nonneg_left hfixed (by norm_num : (0 : ℝ) ≤ 2)
  linarith

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem trace_grid_uniform
    (p : ℕ) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₀ g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (σ : Equiv.Perm (Fin (p + 2))) (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ (p + 2) (p + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ (p + 2) p i
              (reindexedPureTrace (I := I) (M := M) g₀ g₁ p σ)).toSection x) ≤
          C i * ∑ k ∈ Finset.range (i + 1),
            Combinatorics.compositionGrid
              (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) k := by
  classical
  obtain ⟨CD, hCD_nn, hCD⟩ := invDiff_zero_uniform (I := I) (M := M) hδ₀
  let fr : ℝ := Module.finrank ℝ E
  let S : ℕ → ℝ := fun i => if i = 0 then fr ^ (p + 6) else 0
  let C : ℕ → ℝ := fun i =>
    2 * operatorFieldCompositionGridConstant (E := E) 0 0 S
      (fun l => fr ^ (p + 1) * CD l) i + 2 * S i
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hS_nn : ∀ i, 0 ≤ S i := by
    intro i
    dsimp only [S]
    split <;> positivity
  have hC : ∀ i, 0 ≤ C i := by
    intro i
    dsimp only [C]
    exact add_nonneg
      (mul_nonneg (by norm_num)
        (operatorFieldCompositionGridConstant_nonneg (u := 0) (v := 0) hS_nn
          (fun l => mul_nonneg (pow_nonneg hfr (p + 1)) (hCD_nn l)) i))
      (mul_nonneg (by norm_num) (hS_nn i))
  refine ⟨C, hC, ?_⟩
  intro g₀ g₁ P htie δ hδ_le hδ_nonneg hbound σ i x
  have hS : ∀ (m : ℕ) (y : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ (p + 2) (p + m) y
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ (p + 2) p m
            (cometricDoubleTraceField (I := I) g₀ p)).toSection y) ≤ S m := by
    intro m y
    match m with
    | 0 =>
        rw [CovariantGradient.iteratedCovGrad_zero]
        simpa only [S, fr, ite_eq_left, Nat.add_zero] using
          (cometricTrace_riemannianFiberNormSq_p (I := I) (M := M) p g₀ y)
    | (m' + 1) =>
        rw [Tensor.CovGrad.ConnectionDifference.RaisedKoszul.iteratedCovGrad_eq_zero_of_covGrad_eq_zero (I := I) (M := M) g₀
          (p + 2) p (cometricDoubleTraceField (I := I) g₀ p)
          (cometricDoubleTraceField_covGrad_eq_zero (I := I) g₀ p) m']
        rw [show ((0 : SmoothCcTensor g₀ (p + 2) (p + (m' + 1))).toSection y) =
            (0 : TensorRSSpace (p + 2) (p + (m' + 1)) I y) from by
          rw [SmoothCcTensor.toSection_zero]
          rfl]
        rw [riemannianFiberNormSq_zero (I := I) (M := M) g₀
          (p + 2) (p + (m' + 1)) y]
        simp [S]
  simpa only [C, fr] using
    trace_grid_of (I := I) (M := M) p g₀ CD S hCD_nn (hCD g₀) hS_nn hS
      g₁ P htie hδ_le hδ_nonneg hbound σ i x

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem trace2_grid_uniform
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₀ g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (σ : Equiv.Perm (Fin 4)) (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
              (reindexedPureTrace (I := I) (M := M) g₀ g₁ 2 σ)).toSection x) ≤
          C i * ∑ k ∈ Finset.range (i + 1),
            Combinatorics.compositionGrid
              (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) k := by
  simpa only [Nat.reduceAdd] using trace_grid_uniform (I := I) (M := M) 2 hδ₀

omit [I.Boundaryless] in
theorem trace_grid_rf
    (p : ℕ) (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (σ : Equiv.Perm (Fin (p + 2))) (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ (p + 2) (p + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ (p + 2) p i
              (reindexedPureTrace (I := I) (M := M) g₀ g₁ p σ)).toSection x) ≤
          C i * ∑ k ∈ Finset.range (i + 1),
            Combinatorics.compositionGrid
              (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) k := by
  classical
  obtain ⟨CD, hCD_nn, hCD⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  let Φ : SmoothCcTensor g₀ (p + 2) p := cometricDoubleTraceField (I := I) g₀ p
  have hS_ex : ∀ m : ℕ, ∃ S : ℝ, 0 ≤ S ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ (p + 2) (p + m) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ (p + 2) p m Φ).toSection x) ≤ S :=
    fun m => Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor
      (I := I) (M := M) g₀ (p + 2) (p + m)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ (p + 2) p m Φ)
  choose S hS_nn hS using hS_ex
  let fr : ℝ := Module.finrank ℝ E
  let C : ℕ → ℝ := fun i =>
    2 * operatorFieldCompositionGridConstant (E := E) 0 0 S
      (fun l => fr ^ (p + 1) * CD l) i + 2 * S i
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hC : ∀ i, 0 ≤ C i := by
    intro i
    dsimp only [C]
    exact add_nonneg
      (mul_nonneg (by norm_num)
        (operatorFieldCompositionGridConstant_nonneg (u := 0) (v := 0) hS_nn
          (fun l => mul_nonneg (pow_nonneg hfr (p + 1)) (hCD_nn l)) i))
      (mul_nonneg (by norm_num) (hS_nn i))
  refine ⟨C, hC, ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound σ i x
  simpa only [C, fr] using
    trace_grid_of (I := I) (M := M) p g₀ CD S hCD_nn hCD hS_nn hS
      g₁ P htie hδ_le hδ_nonneg hbound σ i x

end DifferentialGeometry.Analysis.Sobolev

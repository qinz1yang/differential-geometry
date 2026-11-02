import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.GridWindow.TermJets
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.GridWindow.OperatorComposition
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.EndomorphismInsertion.TopOrderSeparation
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.MetricComparisonEndomorphismJetBounds
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion
import DifferentialGeometry.Geometry.Connection.RicciConnectionTopOrderBounds
import DifferentialGeometry.Geometry.Metric.Perturbation.Pointwise

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Tensor0SBundle ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Geometry.Comparison

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_nonneg riemannianFiberNormSq_sub_le riemannianFiberNormSq_zero)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.IntrinsicSpectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.RicciFlow.DeTurck.RicciLinearization
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def connectionDifferenceLowOrderPermutation : Equiv.Perm (Fin 3) :=
  ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩

noncomputable def connectionDifferenceLowOrderOperator
    (g gm : SmoothRiemannianMetric I M) : SmoothCcTensor g 3 3 :=
  ccOperatorFieldComp (I := I) (M := M) g 3 3 3
    (permCoeff (I := I) (M := M) g connectionDifferenceLowOrderPermutation)
    (ccOperatorFieldComp (I := I) (M := M) g 3 3 3
      (slotInsertEndoCc (I := I) (M := M) g 2
        (metricComparisonEndomorphismField (I := I) (M := M) g gm))
      ((1 / 2 : ℝ) •
        (permCoeff (I := I) (M := M) g (Equiv.swap (0 : Fin 3) 2) +
          permCoeff (I := I) (M := M) g (finRotate 3) -
          permCoeff (I := I) (M := M) g (Equiv.swap (1 : Fin 3) 2))))

private lemma lieCovJet_two_term_window_bound
    {a b A B W : ℝ} (ha : a ≤ A * W) (hb : b ≤ B * W) :
    2 * a + 2 * b ≤ (2 * A + 2 * B) * W := by
  refine (add_le_add
    (mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2))).trans (le_of_eq ?_)
  ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private lemma sieSplit (g₀ g₁ : SmoothRiemannianMetric I M) (s : ℕ) :
    slotInsertEndoCc (I := I) (M := M) g₀ s
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁) =
      slotInsertEndoCc (I := I) (M := M) g₀ s (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) +
        slotInsertEndoCc (I := I) (M := M) g₀ s
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) := by
  have h := CurvatureCoefficientDifferenceJetTower.metricComparisonEndomorphismField_diff_split
    (I := I) (M := M) g₀ g₁
  have hsub : metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁ =
      metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁ -
        metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀ := by
    rw [h]; abel
  rw [hsub, slotInsertEndoCc_sub]
  abel

theorem metricComparisonEndomorphismField_covariantJetWindow_bound (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (s : ℕ) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ (s + 1) ((s + 1) + i) x
            ((iteratedCovGrad (I := I) g₀ (s + 1) (s + 1) i
              (slotInsertEndoCc (I := I) (M := M) g₀ s
                (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) ≤
          C i * Combinatorics.antidiagonalTupleGridWindow
            (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1) := by
  classical
  obtain ⟨Cb, hCb_nn, hCb⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  choose Sid hSid_nn hSid using
    (fun i : ℕ => exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀
      (s + 1) ((s + 1) + i)
      (iteratedCovGrad (I := I) g₀ (s + 1) (s + 1) i
        (slotInsertEndoCc (I := I) (M := M) g₀ s
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))))
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : (0 : ℝ) ≤ fr := Nat.cast_nonneg _
  refine ⟨fun i => 2 * (fr ^ s * Cb i) + 2 * Sid i, fun i => by
    have h1 : (0 : ℝ) ≤ fr ^ s * Cb i := mul_nonneg (pow_nonneg hfr_nn s) (hCb_nn i)
    have h2 := hSid_nn i
    linarith, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ i x
  have hbnn := covariantJetFiberNormSqGrid_nonneg (I := I) (M := M) g₀ P x
  have hone : (1 : ℝ) ≤ Combinatorics.antidiagonalTupleGridWindow
      (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1) :=
    Combinatorics.one_le_antidiagonalTupleGridWindow _ hbnn (by omega)
  rw [sieSplit (I := I) (M := M) g₀ g₁ s, iteratedCovGrad_add]
  rw [show ((iteratedCovGrad (I := I) g₀ (s + 1) (s + 1) i
        (slotInsertEndoCc (I := I) (M := M) g₀ s (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)) +
      iteratedCovGrad (I := I) g₀ (s + 1) (s + 1) i
        (slotInsertEndoCc (I := I) (M := M) g₀ s
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))).toSection x) =
      (iteratedCovGrad (I := I) g₀ (s + 1) (s + 1) i
          (slotInsertEndoCc (I := I) (M := M) g₀ s
            (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x +
        (iteratedCovGrad (I := I) g₀ (s + 1) (s + 1) i
          (slotInsertEndoCc (I := I) (M := M) g₀ s
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))).toSection x
      from by rw [SmoothCcTensor.toSection_add]; rfl]
  refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ (s + 1) ((s + 1) + i) x _ _) ?_
  have hA : riemannianFiberNormSq (I := I) (M := M) g₀ (s + 1) ((s + 1) + i) x
      ((iteratedCovGrad (I := I) g₀ (s + 1) (s + 1) i
        (slotInsertEndoCc (I := I) (M := M) g₀ s
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) ≤
      (fr ^ s * Cb i) * Combinatorics.antidiagonalTupleGridWindow
        (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1) := by
    have h1 := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) g₀ s
      (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) i x
    have h2 := hCb g₁ P htie hδ_le hδ0 hδ i x
    have hgrideq : (∑ n ∈ Finset.range (i + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
          ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) =
        Combinatorics.antidiagonalTupleGrid (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) i := rfl
    rw [hgrideq] at h2
    have hgw : Combinatorics.antidiagonalTupleGrid (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) i ≤
        Combinatorics.antidiagonalTupleGridWindow (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1) :=
      Combinatorics.antidiagonalTupleGrid_le_window _ hbnn (by omega)
    calc riemannianFiberNormSq (I := I) (M := M) g₀ (s + 1) ((s + 1) + i) x
            ((iteratedCovGrad (I := I) g₀ (s + 1) (s + 1) i
              (slotInsertEndoCc (I := I) (M := M) g₀ s
                (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x)
        ≤ fr ^ s * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
            ((iteratedCovGrad (I := I) g₀ 1 1 i
              (slotInsertEndoCc (I := I) (M := M) g₀ 0
                (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) := h1
      _ ≤ fr ^ s * (Cb i * Combinatorics.antidiagonalTupleGrid
            (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) i) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hfr_nn s)
      _ ≤ fr ^ s * (Cb i * Combinatorics.antidiagonalTupleGridWindow
            (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgw (hCb_nn i))
            (pow_nonneg hfr_nn s)
      _ = (fr ^ s * Cb i) * Combinatorics.antidiagonalTupleGridWindow
            (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1) := by ring
  have hB : riemannianFiberNormSq (I := I) (M := M) g₀ (s + 1) ((s + 1) + i) x
      ((iteratedCovGrad (I := I) g₀ (s + 1) (s + 1) i
        (slotInsertEndoCc (I := I) (M := M) g₀ s
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))).toSection x) ≤
      Sid i * Combinatorics.antidiagonalTupleGridWindow
        (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1) :=
    le_trans (hSid i x) (le_mul_of_one_le_right (hSid_nn i) hone)
  exact lieCovJet_two_term_window_bound hA hB

private theorem connectionDifferenceLowOrderOperator_covariantJetOperator_bound
    (g₀ : SmoothRiemannianMetric I M) (A Z : SmoothCcTensor g₀ 3 3) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (T : SmoothCcTensor g₀ 3 3)
        (_hT : T = ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 3 A
          (ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 3
            (slotInsertEndoCc (I := I) (M := M) g₀ 2
              (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)) Z))
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + i) x
            ((iteratedCovGrad (I := I) g₀ 3 3 i
              T).toSection x) ≤
          C i * Combinatorics.antidiagonalTupleGridWindow
            (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1) := by
  classical
  obtain ⟨Ce, hCe_nn, hCe⟩ := metricComparisonEndomorphismField_covariantJetWindow_bound (I := I) (M := M) g₀ hδ₀ 2
  choose SZ hSZ_nn hSZ using
    (fun i : ℕ => exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 3 (3 + i)
      (iteratedCovGrad (I := I) g₀ 3 3 i Z))
  choose SL hSL_nn hSL using
    (fun i : ℕ => exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 3 (3 + i)
      (iteratedCovGrad (I := I) g₀ 3 3 i A))
  set Kin : ℕ → ℝ := operatorFieldCompositionGridConstant (E := E) 0 0 Ce SZ with hKin_def
  have hKin_nn : ∀ i, 0 ≤ Kin i := fun i =>
    operatorFieldCompositionGridConstant_nonneg (E := E) (u := 0) (v := 0) hCe_nn hSZ_nn i
  refine ⟨operatorFieldCompositionGridConstant (E := E) 0 0 SL Kin,
    fun i => operatorFieldCompositionGridConstant_nonneg (E := E) (u := 0) (v := 0) hSL_nn hKin_nn i, ?_⟩
  intro g₁ P T hT htie δ hδ_le hδ0 hδ i x
  have hconst : ∀ (c : ℕ) (S : ℕ → ℝ), (∀ j, 0 ≤ S j) →
      ∀ (X : SmoothCcTensor g₀ 3 c), (∀ (j : ℕ) (y : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (c + j) y
          ((iteratedCovGrad (I := I) g₀ 3 c j X).toSection y) ≤ S j) →
      ∀ (j : ℕ) (y : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (c + j) y
            ((iteratedCovGrad (I := I) g₀ 3 c j X).toSection y) ≤
          S j * Combinatorics.antidiagonalTupleGridWindow
            (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P y) (j + 0 + 1) := by
    intro c S hS X hX j y
    have hy : (1 : ℝ) ≤ Combinatorics.antidiagonalTupleGridWindow
        (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P y) (j + 0 + 1) :=
      Combinatorics.one_le_antidiagonalTupleGridWindow _
        (covariantJetFiberNormSqGrid_nonneg (I := I) (M := M) g₀ P y) (by omega)
    exact le_trans (hX j y) (le_mul_of_one_le_right (hS j) hy)
  have hEw : ∀ (j : ℕ) (y : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + j) y
          ((iteratedCovGrad (I := I) g₀ 3 3 j
            (slotInsertEndoCc (I := I) (M := M) g₀ 2
              (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection y) ≤
        Ce j * Combinatorics.antidiagonalTupleGridWindow
          (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P y) (j + 0 + 1) := by
    intro j y
    have h := hCe g₁ P htie hδ_le hδ0 hδ j y
    have hidx : j + 0 + 1 = j + 1 := by omega
    rw [hidx]
    exact h
  have hinner := operatorFieldComposition_antidiagonalTupleGridWindow_bound (I := I) (M := M) g₀ (p := 3) (a := 3) (b := 3) 0 0
    (slotInsertEndoCc (I := I) (M := M) g₀ 2
      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)) Z P hCe_nn hSZ_nn hEw
    (hconst 3 SZ hSZ_nn Z (fun j y => hSZ j y))
  have hinner' : ∀ (l : ℕ) (y : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + l) y
          ((iteratedCovGrad (I := I) g₀ 3 3 l
            (ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 3
              (slotInsertEndoCc (I := I) (M := M) g₀ 2
                (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)) Z)).toSection y) ≤
        Kin l * Combinatorics.antidiagonalTupleGridWindow
          (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P y) (l + 0 + 1) := by
    intro l y
    have h := hinner l y
    have hidx : l + 0 + 0 + 1 = l + 0 + 1 := by omega
    rw [hidx] at h
    exact h
  have houter := operatorFieldComposition_antidiagonalTupleGridWindow_bound (I := I) (M := M) g₀ (p := 3) (a := 3) (b := 3) 0 0
    A
    (ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 3
      (slotInsertEndoCc (I := I) (M := M) g₀ 2
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)) Z) P hSL_nn hKin_nn
    (hconst 3 SL hSL_nn A (fun j y => hSL j y))
    hinner' i x
  rw [hT]
  have hidx : i + 0 + 0 + 1 = i + 1 := by omega
  rw [hidx] at houter
  exact houter

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private lemma connectionDifferenceLowOrderOperator_eq_permComposition
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    connectionDifferenceLowOrderOperator (I := I) (M := M) g₀ g₁ =
      ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 3
        (permCoeff (I := I) (M := M) g₀ connectionDifferenceLowOrderPermutation)
        (ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 3
          (slotInsertEndoCc (I := I) (M := M) g₀ 2
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))
          ((1 / 2 : ℝ) •
            (permCoeff (I := I) (M := M) g₀ (Equiv.swap (0 : Fin 3) 2) +
              permCoeff (I := I) (M := M) g₀ (finRotate 3) -
              permCoeff (I := I) (M := M) g₀ (Equiv.swap (1 : Fin 3) 2)))) := rfl

theorem connectionDifferenceLowOrderOperator_covariantJet_bound
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2),
        (∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w) →
        ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ δ₀ →
          gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ →
          ∀ (i : ℕ) (x : M),
            riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + i) x
              ((iteratedCovGrad (I := I) g₀ 3 3 i
                (connectionDifferenceLowOrderOperator (I := I) (M := M) g₀ g₁)).toSection x) ≤
            C i * Combinatorics.antidiagonalTupleGridWindow
              (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1) := by
  classical
  obtain ⟨C, hC_nn, hC⟩ :=
    connectionDifferenceLowOrderOperator_covariantJetOperator_bound (I := I) (M := M) g₀
      (permCoeff (I := I) (M := M) g₀ connectionDifferenceLowOrderPermutation)
      ((1 / 2 : ℝ) •
        (permCoeff (I := I) (M := M) g₀ (Equiv.swap (0 : Fin 3) 2) +
          permCoeff (I := I) (M := M) g₀ (finRotate 3) -
          permCoeff (I := I) (M := M) g₀ (Equiv.swap (1 : Fin 3) 2))) hδ₀
  refine ⟨C, hC_nn, ?_⟩
  intro g₁ P htie δ hδ0 hδ_le hδ i x
  exact hC g₁ P (connectionDifferenceLowOrderOperator (I := I) (M := M) g₀ g₁)
    (connectionDifferenceLowOrderOperator_eq_permComposition (I := I) (M := M) g₀ g₁)
    htie hδ_le hδ0 hδ i x

private lemma half_sq_three_term_le
    {x y q : ℝ} (hq : 0 ≤ q)
    (hx : x ≤ 2 * y + 2 * q) (hy : y ≤ 2 * q + 2 * q) :
    (1 / 2 : ℝ) ^ 2 * x ≤ 3 * q := by
  nlinarith

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [CompactSpace M] [SigmaCompactSpace M] in
private lemma iteratedCovGradSm (g₀ : SmoothRiemannianMetric I M) (r c j : ℕ) (k : ℝ)
    (X : SmoothCcTensor g₀ r c) :
    iteratedCovGrad (I := I) g₀ r c j (k • X) =
      k • iteratedCovGrad (I := I) g₀ r c j X := by
  induction j with
  | zero => simp only [iteratedCovGrad_zero]
  | succ j ih => rw [iteratedCovGrad_succ, iteratedCovGrad_succ, ih, covGrad_smul]

open DifferentialGeometry.Analysis.Spectral.CurvatureCoefficientDifferenceJetTower in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma sieZero (g₀ : SmoothRiemannianMetric I M) (s : ℕ) :
    covGrad (I := I) (M := M) g₀ (s + 1) (s + 1)
        (slotInsertEndoCc (I := I) (M := M) g₀ s
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)) = 0 := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  rw [covGrad_toSection_apply_eval (I := I) (M := M) g₀ (s + 1) (s + 1)
    (slotInsertEndoCc (I := I) (M := M) g₀ s
      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)) x D m]
  rw [tensorCovDerivAt_slotInsertEndoCc_eq (I := I) (M := M) g₀ s
    (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) x (m 0)]
  rw [show ((endoCovariantDerivative (I := I) (M := M) g₀)
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))) =
      (0 : TangentSpace I x →L[ℝ] TangentSpace I x) from by
    apply ContinuousLinearMap.ext
    intro w
    rw [zero_apply]
    obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I)
      (F := E) (V := fun y : M => TangentSpace I y) (n := (⊤ : ℕ∞)) x w
    rw [← hY]
    exact endoCovariantDerivative_fullRaised_self_eq_zero (I := I) (M := M) g₀ Y x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))]
  rw [show slotInsertEndoFib (I := I) (M := M) (s + 1) 0 x
        (0 : TangentSpace I x →L[ℝ] TangentSpace I x) = 0 from by
    rw [show (0 : TangentSpace I x →L[ℝ] TangentSpace I x) =
        (0 : ℝ) • (0 : TangentSpace I x →L[ℝ] TangentSpace I x) from (zero_smul ℝ _).symm,
      slotInsertEndoFib_smul_left, zero_smul]]
  simp [SmoothCcTensor.toSection_zero]

omit [SigmaCompactSpace M] in
private theorem connectionDifferenceLowOrderOperator_covariantJetGridOperator_bound
    (g₀ : SmoothRiemannianMetric I M) (ρ : Equiv.Perm (Fin 3)) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (T : SmoothCcTensor g₀ 3 3)
        (_hT : T = ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 3
          (permCoeff (I := I) (M := M) g₀ ρ)
          ((1 / 2 : ℝ) •
            (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 3
                (slotInsertEndoCc (I := I) (M := M) g₀ 2
                  (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))
                (Equiv.swap (0 : Fin 3) 2) +
              reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 3
                (slotInsertEndoCc (I := I) (M := M) g₀ 2
                  (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))
                (finRotate 3) -
              reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 3
                (slotInsertEndoCc (I := I) (M := M) g₀ 2
                  (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))
                (Equiv.swap (1 : Fin 3) 2))))
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + (i + 1)) x
            ((iteratedCovGrad (I := I) g₀ 3 3 (i + 1) T).toSection x) ≤
          C i * Combinatorics.antidiagonalTupleGrid
            (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1) := by
  classical
  obtain ⟨Cb, hCb_nn, hCb⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : (0 : ℝ) ≤ fr := Nat.cast_nonneg _
  refine ⟨fun i => 3 * (fr ^ 2 * Cb (i + 1)), fun i => by
    have : (0 : ℝ) ≤ fr ^ 2 * Cb (i + 1) := mul_nonneg (by positivity) (hCb_nn (i + 1))
    linarith, ?_⟩
  intro g₁ P T hT htie δ hδ_le hδ0 hδ i x
  set E₁ : SmoothCcTensor g₀ 3 3 :=
    slotInsertEndoCc (I := I) (M := M) g₀ 2
      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁) with hE₁_def
  set Y : SmoothCcTensor g₀ 3 3 :=
    (1 / 2 : ℝ) • (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 3 E₁
        (Equiv.swap (0 : Fin 3) 2) +
      reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 3 E₁ (finRotate 3) -
      reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 3 E₁ (Equiv.swap (1 : Fin 3) 2)) with hY_def
  have hiso : riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + (i + 1)) x
      ((iteratedCovGrad (I := I) g₀ 3 3 (i + 1) T).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + (i + 1)) x
        ((iteratedCovGrad (I := I) g₀ 3 3 (i + 1) Y).toSection x) := by
    refine DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr (I := I) (M := M) g₀ 3 3
      ρ Y T (fun y d => ?_) (i + 1) x
    rw [hT, operatorFieldComposition_toSection, ContinuousLinearMap.comp_apply]
    change Tensor0SSpace.toModel
        (slotPermCLM (I := I) ρ y
          ((show Tensor0SSpace 3 I y →L[ℝ] Tensor0SSpace 3 I y from Y.toSection y) d)) = _
    rw [slotPermCLM_apply, Tensor0SSpace.toModel_ofModel]
  set q : ℝ := riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + (i + 1)) x
    ((iteratedCovGrad (I := I) g₀ 3 3 (i + 1) E₁).toSection x) with hq_def
  have hq_nn : 0 ≤ q := riemannianFiberNormSq_nonneg _ _ _ _ _
  have hre : ∀ τ : Equiv.Perm (Fin 3),
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + (i + 1)) x
        ((iteratedCovGrad (I := I) g₀ 3 3 (i + 1)
          (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 3 E₁ τ)).toSection x) = q :=
    fun τ => DifferentialGeometry.Integral.Connection.riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq
      (I := I) (M := M) g₀ 3 3 E₁ τ (i + 1) x
  have hYq : riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + (i + 1)) x
      ((iteratedCovGrad (I := I) g₀ 3 3 (i + 1) Y).toSection x) ≤ 3 * q := by
    have hA := hre (Equiv.swap (0 : Fin 3) 2)
    have hB := hre (finRotate 3)
    have hC := hre (Equiv.swap (1 : Fin 3) 2)
    set DA : SmoothCcTensor g₀ 3 (3 + (i + 1)) := iteratedCovGrad (I := I) g₀ 3 3 (i + 1)
      (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 3 E₁ (Equiv.swap (0 : Fin 3) 2)) with hDA_def
    set DB : SmoothCcTensor g₀ 3 (3 + (i + 1)) := iteratedCovGrad (I := I) g₀ 3 3 (i + 1)
      (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 3 E₁ (finRotate 3)) with hDB_def
    set DC : SmoothCcTensor g₀ 3 (3 + (i + 1)) := iteratedCovGrad (I := I) g₀ 3 3 (i + 1)
      (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 3 E₁ (Equiv.swap (1 : Fin 3) 2)) with hDC_def
    rw [hY_def, iteratedCovGradSm, SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul,
      Pi.smul_apply, DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul,
      iteratedCovGrad_sub, iteratedCovGrad_add]
    rw [show ((DA + DB - DC).toSection x) =
        (DA.toSection x + DB.toSection x) - DC.toSection x from by
      rw [SmoothCcTensor.toSection_sub, SmoothCcTensor.toSection_add]; rfl]
    have hsub := riemannianFiberNormSq_sub_le (I := I) (M := M) g₀ 3 (3 + (i + 1)) x
      (DA.toSection x + DB.toSection x) (DC.toSection x)
    have hadd := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 3 (3 + (i + 1)) x
      (DA.toSection x) (DB.toSection x)
    rw [hC] at hsub
    rw [hA, hB] at hadd
    exact half_sq_three_term_le hq_nn hsub hadd
  have hE : q ≤ (fr ^ 2 * Cb (i + 1)) * Combinatorics.antidiagonalTupleGrid
      (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1) := by
    have hzero : iteratedCovGrad (I := I) g₀ 3 3 (i + 1)
        (slotInsertEndoCc (I := I) (M := M) g₀ 2
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)) = 0 :=
      DifferentialGeometry.Analysis.Parabolic.TensorSpectral.iteratedCovGrad_eq_zero_of_covGrad_eq_zero
        (I := I) (M := M) g₀ 3 3 _
        (sieZero (I := I) (M := M) g₀ 2) i
    have hsplit : iteratedCovGrad (I := I) g₀ 3 3 (i + 1) E₁ =
        iteratedCovGrad (I := I) g₀ 3 3 (i + 1)
          (slotInsertEndoCc (I := I) (M := M) g₀ 2
            (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)) := by
      rw [hE₁_def, sieSplit (I := I) (M := M) g₀ g₁ 2, iteratedCovGrad_add, hzero, add_zero]
    rw [hq_def, hsplit]
    have h1 := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) g₀ 2
      (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) (i + 1) x
    have h2 := hCb g₁ P htie hδ_le hδ0 hδ (i + 1) x
    have hgrideq : (∑ n ∈ Finset.range (i + 1 + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n (i + 1),
          ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) =
        Combinatorics.antidiagonalTupleGrid (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1) := rfl
    rw [hgrideq] at h2
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + (i + 1)) x
            ((iteratedCovGrad (I := I) g₀ 3 3 (i + 1)
              (slotInsertEndoCc (I := I) (M := M) g₀ 2
                (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x)
        ≤ fr ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + (i + 1)) x
            ((iteratedCovGrad (I := I) g₀ 1 1 (i + 1)
              (slotInsertEndoCc (I := I) (M := M) g₀ 0
                (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) := h1
      _ ≤ fr ^ 2 * (Cb (i + 1) * Combinatorics.antidiagonalTupleGrid
            (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1)) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg fr)
      _ = (fr ^ 2 * Cb (i + 1)) * Combinatorics.antidiagonalTupleGrid
            (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1) := by
          simp only [mul_assoc]
  rw [hiso]
  calc
    _ ≤ 3 * q := hYq
    _ ≤ 3 * ((fr ^ 2 * Cb (i + 1)) *
        Combinatorics.antidiagonalTupleGrid
          (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1)) :=
      mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ 3 by norm_num)
    _ = (3 * (fr ^ 2 * Cb (i + 1))) *
        Combinatorics.antidiagonalTupleGrid
          (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1) := by
      simp only [mul_assoc]


omit [SigmaCompactSpace M] in
theorem connectionDifferenceLowOrderOperator_covariantJetGrid_bound
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + (i + 1)) x
            ((iteratedCovGrad (I := I) g₀ 3 3 (i + 1)
              (connectionDifferenceLowOrderOperator (I := I) (M := M) g₀ g₁)).toSection x) ≤
          C i * Combinatorics.antidiagonalTupleGrid
            (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1) := by
  classical
  obtain ⟨Cb, hCb_nn, hCb⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : (0 : ℝ) ≤ fr := Nat.cast_nonneg _
  refine ⟨fun i => 3 * (fr ^ 2 * Cb (i + 1)), fun i => by
    have := hCb_nn (i + 1)
    have : (0 : ℝ) ≤ fr ^ 2 * Cb (i + 1) := mul_nonneg (by positivity) (hCb_nn (i + 1))
    linarith, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ i x
  set E₁ : SmoothCcTensor g₀ 3 3 :=
    slotInsertEndoCc (I := I) (M := M) g₀ 2
      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁) with hE₁_def
  set Zc : SmoothCcTensor g₀ 3 3 :=
    (1 / 2 : ℝ) • (permCoeff (I := I) (M := M) g₀ (Equiv.swap (0 : Fin 3) 2) +
      permCoeff (I := I) (M := M) g₀ (finRotate 3) -
      permCoeff (I := I) (M := M) g₀ (Equiv.swap (1 : Fin 3) 2)) with hZc_def
  set Y : SmoothCcTensor g₀ 3 3 := ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 3 E₁ Zc with hY_def
  have hiso : riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + (i + 1)) x
      ((iteratedCovGrad (I := I) g₀ 3 3 (i + 1)
        (connectionDifferenceLowOrderOperator (I := I) (M := M) g₀ g₁)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + (i + 1)) x
        ((iteratedCovGrad (I := I) g₀ 3 3 (i + 1) Y).toSection x) := by
    refine DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr (I := I) (M := M) g₀ 3 3
      connectionDifferenceLowOrderPermutation Y (connectionDifferenceLowOrderOperator (I := I) (M := M) g₀ g₁) (fun y d => ?_) (i + 1) x
    rw [connectionDifferenceLowOrderOperator, operatorFieldComposition_toSection,
      ContinuousLinearMap.comp_apply]
    change Tensor0SSpace.toModel
        (slotPermCLM (I := I) connectionDifferenceLowOrderPermutation y
          ((show Tensor0SSpace 3 I y →L[ℝ] Tensor0SSpace 3 I y from Y.toSection y) d)) = _
    rw [slotPermCLM_apply, Tensor0SSpace.toModel_ofModel]
  have hYsplit : Y = (1 / 2 : ℝ) •
      (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 3 E₁ (Equiv.swap (0 : Fin 3) 2) +
        reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 3 E₁ (finRotate 3) -
        reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 3 E₁ (Equiv.swap (1 : Fin 3) 2)) := by
    rw [hY_def, hZc_def, operatorFieldComposition_smul_right, ccOperatorFieldComp_sub_right, operatorFieldComposition_add_right,
      DifferentialGeometry.Geometry.Connection.operatorFieldComposition_permutation_eq_reindexCoefficient, DifferentialGeometry.Geometry.Connection.operatorFieldComposition_permutation_eq_reindexCoefficient, DifferentialGeometry.Geometry.Connection.operatorFieldComposition_permutation_eq_reindexCoefficient]
  set q : ℝ := riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + (i + 1)) x
    ((iteratedCovGrad (I := I) g₀ 3 3 (i + 1) E₁).toSection x) with hq_def
  have hq_nn : 0 ≤ q := riemannianFiberNormSq_nonneg _ _ _ _ _
  have hre : ∀ ρ : Equiv.Perm (Fin 3),
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + (i + 1)) x
        ((iteratedCovGrad (I := I) g₀ 3 3 (i + 1)
          (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 3 E₁ ρ)).toSection x) = q :=
    fun ρ => DifferentialGeometry.Integral.Connection.riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 3 3 E₁ ρ (i + 1) x
  have hYq : riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + (i + 1)) x
      ((iteratedCovGrad (I := I) g₀ 3 3 (i + 1) Y).toSection x) ≤ 3 * q := by
    have hA := hre (Equiv.swap (0 : Fin 3) 2)
    have hB := hre (finRotate 3)
    have hC := hre (Equiv.swap (1 : Fin 3) 2)
    set DA : SmoothCcTensor g₀ 3 (3 + (i + 1)) := iteratedCovGrad (I := I) g₀ 3 3 (i + 1)
      (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 3 E₁ (Equiv.swap (0 : Fin 3) 2)) with hDA_def
    set DB : SmoothCcTensor g₀ 3 (3 + (i + 1)) := iteratedCovGrad (I := I) g₀ 3 3 (i + 1)
      (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 3 E₁ (finRotate 3)) with hDB_def
    set DC : SmoothCcTensor g₀ 3 (3 + (i + 1)) := iteratedCovGrad (I := I) g₀ 3 3 (i + 1)
      (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 3 E₁ (Equiv.swap (1 : Fin 3) 2)) with hDC_def
    rw [hYsplit, iteratedCovGradSm, SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul,
      Pi.smul_apply, DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul, iteratedCovGrad_sub, iteratedCovGrad_add]
    rw [show ((DA + DB - DC).toSection x) =
        (DA.toSection x + DB.toSection x) - DC.toSection x from by
      rw [SmoothCcTensor.toSection_sub, SmoothCcTensor.toSection_add]; rfl]
    have hsub := riemannianFiberNormSq_sub_le (I := I) (M := M) g₀ 3 (3 + (i + 1)) x
      (DA.toSection x + DB.toSection x) (DC.toSection x)
    have hadd := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 3 (3 + (i + 1)) x
      (DA.toSection x) (DB.toSection x)
    rw [hC] at hsub
    rw [hA, hB] at hadd
    exact half_sq_three_term_le hq_nn hsub hadd
  have hE : q ≤ (fr ^ 2 * Cb (i + 1)) * Combinatorics.antidiagonalTupleGrid
      (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1) := by
    have hzero : iteratedCovGrad (I := I) g₀ 3 3 (i + 1)
        (slotInsertEndoCc (I := I) (M := M) g₀ 2
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)) = 0 :=
      DifferentialGeometry.Analysis.Parabolic.TensorSpectral.iteratedCovGrad_eq_zero_of_covGrad_eq_zero
        (I := I) (M := M) g₀ 3 3 _
        (sieZero (I := I) (M := M) g₀ 2) i
    have hsplit : iteratedCovGrad (I := I) g₀ 3 3 (i + 1) E₁ =
        iteratedCovGrad (I := I) g₀ 3 3 (i + 1)
          (slotInsertEndoCc (I := I) (M := M) g₀ 2
            (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)) := by
      rw [hE₁_def, sieSplit (I := I) (M := M) g₀ g₁ 2, iteratedCovGrad_add, hzero, add_zero]
    rw [hq_def, hsplit]
    have h1 := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) g₀ 2
      (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) (i + 1) x
    have h2 := hCb g₁ P htie hδ_le hδ0 hδ (i + 1) x
    have hgrideq : (∑ n ∈ Finset.range (i + 1 + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n (i + 1),
          ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) =
        Combinatorics.antidiagonalTupleGrid (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1) := rfl
    rw [hgrideq] at h2
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + (i + 1)) x
            ((iteratedCovGrad (I := I) g₀ 3 3 (i + 1)
              (slotInsertEndoCc (I := I) (M := M) g₀ 2
                (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x)
        ≤ fr ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + (i + 1)) x
            ((iteratedCovGrad (I := I) g₀ 1 1 (i + 1)
              (slotInsertEndoCc (I := I) (M := M) g₀ 0
                (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) := h1
      _ ≤ fr ^ 2 * (Cb (i + 1) * Combinatorics.antidiagonalTupleGrid
            (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1)) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg fr)
      _ = (fr ^ 2 * Cb (i + 1)) * Combinatorics.antidiagonalTupleGrid
            (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1) := by
          simp only [mul_assoc]
  rw [hiso]
  calc
    _ ≤ 3 * q := hYq
    _ ≤ 3 * ((fr ^ 2 * Cb (i + 1)) *
        Combinatorics.antidiagonalTupleGrid
          (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1)) :=
      mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ 3 by norm_num)
    _ = (3 * (fr ^ 2 * Cb (i + 1))) *
        Combinatorics.antidiagonalTupleGrid
          (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1) := by
      simp only [mul_assoc]


end DifferentialGeometry.Geometry.Comparison

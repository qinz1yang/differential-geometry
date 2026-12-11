module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.TraceRadiusFreeBounds

public section

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq riemannianFiberNormSq_nonneg)

noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

open Bundle Manifold Set
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem kernel_grid_of_conn
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (F : ℕ → ℝ) (hF : ∀ j, 0 ≤ F j) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₀ g_bg : SmoothRiemannianMetric I M),
        (∀ j, j < 3 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j
                (ConnectionDifference.connectionDifferenceSection (I := I) g_bg g₀)).toSection x) ≤ F j) →
        ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
          (_htie : ∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
          {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
          (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
            (ccTensorBilinSymm (I := I) g₀ T) δ)
          (i : ℕ), i < 2 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
                (deTurckLieConnectionDifferenceDerivativeKernel (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
            C i * antidiagonalTupleGridPartialSum
              (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 3) := by
  classical
  obtain ⟨CA, hCA_nn, hCA⟩ := connectionDifference_grid_uniform (I := I) (M := M) hδ₀
  let CQ1 : ℕ → ℝ := fun j => operatorFieldApplicationGdiag (E := E) j * ∑ i' ∈ Finset.range (j + 1),
    (Module.finrank ℝ E : ℝ) * CA i' *
      ∑ l ∈ Finset.range (j + 1 - i'), CA l * antidiagonalTuplePairCount (i' + 2) (l + 2)
  let CQ2 : ℕ → ℝ := fun j => operatorFieldApplicationGdiag (E := E) j * ∑ i' ∈ Finset.range (j + 1),
    (Module.finrank ℝ E : ℝ) * F i' *
      ∑ l ∈ Finset.range (j + 1 - i'), CA l * antidiagonalTuplePairCount (i' + 2) (l + 2)
  let CQ3 : ℕ → ℝ := fun j => operatorFieldApplicationGdiag (E := E) j * ∑ i' ∈ Finset.range (j + 1),
    (Module.finrank ℝ E : ℝ) * CA i' *
      ∑ l ∈ Finset.range (j + 1 - i'), F l * antidiagonalTuplePairCount (i' + 2) (l + 2)
  have hCQ1_nn : ∀ j, 0 ≤ CQ1 j := by
    intro j
    exact mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) j)
      (Finset.sum_nonneg fun i' _ => mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (hCA_nn i'))
        (Finset.sum_nonneg fun l _ => mul_nonneg (hCA_nn l) (antidiagonalTuplePairCount_nonneg _ _)))
  have hCQ2_nn : ∀ j, 0 ≤ CQ2 j := by
    intro j
    exact mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) j)
      (Finset.sum_nonneg fun i' _ => mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (hF i'))
        (Finset.sum_nonneg fun l _ => mul_nonneg (hCA_nn l) (antidiagonalTuplePairCount_nonneg _ _)))
  have hCQ3_nn : ∀ j, 0 ≤ CQ3 j := by
    intro j
    exact mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) j)
      (Finset.sum_nonneg fun i' _ => mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (hCA_nn i'))
        (Finset.sum_nonneg fun l _ => mul_nonneg (hF l) (antidiagonalTuplePairCount_nonneg _ _)))
  refine ⟨fun i =>
      2 * (2 * (2 * (2 * (2 * (2 * (2 * CA (i + 1) + 2 * F (i + 1)) + 2 * CQ1 i)
        + 2 * CQ2 i) + 2 * CQ1 i) + 2 * CQ3 i) + 2 * CQ1 i) + 2 * CQ3 i,
    fun i => by
      have htwo : (0 : ℝ) ≤ 2 := by norm_num
      have h0 := add_nonneg (mul_nonneg htwo (hCA_nn (i + 1)))
        (mul_nonneg htwo (hF (i + 1)))
      have h1 := add_nonneg (mul_nonneg htwo h0) (mul_nonneg htwo (hCQ1_nn i))
      have h2 := add_nonneg (mul_nonneg htwo h1) (mul_nonneg htwo (hCQ2_nn i))
      have h3 := add_nonneg (mul_nonneg htwo h2) (mul_nonneg htwo (hCQ1_nn i))
      have h4 := add_nonneg (mul_nonneg htwo h3) (mul_nonneg htwo (hCQ3_nn i))
      have h5 := add_nonneg (mul_nonneg htwo h4) (mul_nonneg htwo (hCQ1_nn i))
      exact add_nonneg (mul_nonneg htwo h5) (mul_nonneg htwo (hCQ3_nn i)), ?_⟩
  intro g₀ g_bg hfix g₁ T htie δ hδ_le hδ_nonneg hbound i hi x
  let b : ℕ → ℝ := fun l =>
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)
  have hb : ∀ l, 0 ≤ b l := fun l =>
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  let W : ℝ := antidiagonalTupleGridPartialSum b (i + 3)
  have hW_ge1 : 1 ≤ W := one_le_antidiagonalTupleGridPartialSum b hb (by omega)
  have harm : ∀ i', i' ≤ i →
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i') x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i'
          (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ≤
      CA i' * antidiagonalTupleGridPartialSum b (i' + 2) := by
    intro i' _
    simpa only [antidiagonalTupleGridPartialSum, b] using
      hCA g₀ g₁ T htie hδ_le hδ_nonneg hbound i' x
  have hfixWin : ∀ i', i' ≤ i →
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i') x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i'
          (ConnectionDifference.connectionDifferenceSection (I := I) g_bg g₀)).toSection x) ≤
      F i' * antidiagonalTupleGridPartialSum b (i' + 2) := by
    intro i' hi'
    refine (hfix i' (by omega) x).trans ?_
    have hone : (1 : ℝ) ≤ antidiagonalTupleGridPartialSum b (i' + 2) :=
      one_le_antidiagonalTupleGridPartialSum b hb (by omega)
    exact le_mul_of_one_le_right (hF i') hone
  have hQ1 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
        (deTurckLieConnectionDifferenceDerivativeQuad (I := I) (M := M) g₀ g₁ g₁)).toSection x) ≤ CQ1 i * W :=
    quad_tower (I := I) (M := M) g₀ g₁ g₁ i x b hb
      CA CA hCA_nn hCA_nn harm harm
  have hQ2 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
        (deTurckLieConnectionDifferenceDerivativeQuad (I := I) (M := M) g₀ g_bg g₁)).toSection x) ≤ CQ2 i * W :=
    quad_tower (I := I) (M := M) g₀ g_bg g₁ i x b hb
      F CA hF hCA_nn hfixWin harm
  have hQ3 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
        (deTurckLieConnectionDifferenceDerivativeQuad (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤ CQ3 i * W :=
    quad_tower (I := I) (M := M) g₀ g₁ g_bg i x b hb
      CA F hCA_nn hF harm hfixWin
  have hrs_eq : ∀ (σ : Equiv.Perm (Fin 3)) (A : SmoothCcTensor g₀ 1 3),
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
          (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 σ A)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i A).toSection x) := by
    intro σ A
    exact DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr
      (I := I) (M := M) g₀ 1 3 σ A
      (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 σ A)
      (fun y d => by rw [DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) i x
  have hA1 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2
          (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀))).toSection x) ≤ CA (i + 1) * W := by
    rw [Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_db
      (I := I) (M := M) g₀ 1 2 i (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) x]
    simpa only [W, antidiagonalTupleGridPartialSum, b] using
      hCA g₀ g₁ T htie hδ_le hδ_nonneg hbound (i + 1) x
  have hA2 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2
          (ConnectionDifference.connectionDifferenceSection (I := I) g_bg g₀))).toSection x) ≤ F (i + 1) * W := by
    rw [Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_db
      (I := I) (M := M) g₀ 1 2 i (ConnectionDifference.connectionDifferenceSection (I := I) g_bg g₀) x]
    refine (hfix (i + 1) (by omega) x).trans ?_
    exact le_mul_of_one_le_right (hF (i + 1)) hW_ge1
  let A1 := CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
  let A2 := CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g_bg g₀)
  let Q11 := deTurckLieConnectionDifferenceDerivativeQuad (I := I) (M := M) g₀ g₁ g₁
  let Qbg1 := deTurckLieConnectionDifferenceDerivativeQuad (I := I) (M := M) g₀ g_bg g₁
  let Q1bg := deTurckLieConnectionDifferenceDerivativeQuad (I := I) (M := M) g₀ g₁ g_bg
  let P1 := DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (Equiv.swap (0 : Fin 3) 2) Q11
  let P2 := DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (Equiv.swap (0 : Fin 3) 2) Q1bg
  let P3 := DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (finRotate 3) Q11
  let P4 := DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (finRotate 3) Q1bg
  have hP1_le : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i P1).toSection x) ≤ CQ1 i * W :=
    le_of_eq_of_le (hrs_eq (Equiv.swap (0 : Fin 3) 2) Q11) hQ1
  have hP2_le : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i P2).toSection x) ≤ CQ3 i * W :=
    le_of_eq_of_le (hrs_eq (Equiv.swap (0 : Fin 3) 2) Q1bg) hQ3
  have hP3_le : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i P3).toSection x) ≤ CQ1 i * W :=
    le_of_eq_of_le (hrs_eq (finRotate 3) Q11) hQ1
  have hP4_le : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i P4).toSection x) ≤ CQ3 i * W :=
    le_of_eq_of_le (hrs_eq (finRotate 3) Q1bg) hQ3
  have t1 :=
    DifferentialGeometry.Analysis.Sobolev.riemannianFiberNormSq_iteratedCovGrad_sub_le_deTurckLieConnectionDifferenceDerivative
      (I := I) (M := M) g₀ 1 3 i A1 A2 x
  have t2 :=
    DifferentialGeometry.Analysis.Sobolev.riemannianFiberNormSq_iteratedCovGrad_add_le_deTurckLieConnectionDifferenceDerivative
      (I := I) (M := M) g₀ 1 3 i (A1 - A2) Q11 x
  have t3 :=
    DifferentialGeometry.Analysis.Sobolev.riemannianFiberNormSq_iteratedCovGrad_sub_le_deTurckLieConnectionDifferenceDerivative
      (I := I) (M := M) g₀ 1 3 i (A1 - A2 + Q11) Qbg1 x
  have t4 :=
    DifferentialGeometry.Analysis.Sobolev.riemannianFiberNormSq_iteratedCovGrad_sub_le_deTurckLieConnectionDifferenceDerivative
      (I := I) (M := M) g₀ 1 3 i (A1 - A2 + Q11 - Qbg1) P1 x
  have t5 :=
    DifferentialGeometry.Analysis.Sobolev.riemannianFiberNormSq_iteratedCovGrad_add_le_deTurckLieConnectionDifferenceDerivative
      (I := I) (M := M) g₀ 1 3 i (A1 - A2 + Q11 - Qbg1 - P1) P2 x
  have t6 :=
    DifferentialGeometry.Analysis.Sobolev.riemannianFiberNormSq_iteratedCovGrad_sub_le_deTurckLieConnectionDifferenceDerivative
      (I := I) (M := M) g₀ 1 3 i
    (A1 - A2 + Q11 - Qbg1 - P1 + P2) P3 x
  have t7 :=
    DifferentialGeometry.Analysis.Sobolev.riemannianFiberNormSq_iteratedCovGrad_add_le_deTurckLieConnectionDifferenceDerivative
      (I := I) (M := M) g₀ 1 3 i
    (A1 - A2 + Q11 - Qbg1 - P1 + P2 - P3) P4 x
  have hKK : deTurckLieConnectionDifferenceDerivativeKernel (I := I) (M := M) g₀ g₁ g_bg =
      A1 - A2 + Q11 - Qbg1 - P1 + P2 - P3 + P4 := rfl
  rw [hKK]
  have hpair {a b A B w : ℝ} (ha : a ≤ A * w) (hb : b ≤ B * w) :
      2 * a + 2 * b ≤ (2 * A + 2 * B) * w := by
    linarith only [ha, hb]
  have h1 := t1.trans (hpair hA1 hA2)
  have h2 := t2.trans (hpair h1 hQ1)
  have h3 := t3.trans (hpair h2 hQ2)
  have h4 := t4.trans (hpair h3 hP1_le)
  have h5 := t5.trans (hpair h4 hP2_le)
  have h6 := t6.trans (hpair h5 hP3_le)
  exact t7.trans (hpair h6 hP4_le)

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem lowered_grid_of_conn
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (F : ℕ → ℝ) (hF : ∀ j, 0 ≤ F j) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₀ g_bg : SmoothRiemannianMetric I M),
        (∀ j, j < 3 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j
                (ConnectionDifference.connectionDifferenceSection (I := I) g_bg g₀)).toSection x) ≤ F j) →
        ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
          (_htie : ∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
          {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
          (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
            (ccTensorBilinSymm (I := I) g₀ T) δ)
          (i : ℕ), i < 2 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i
                (deTurckLieConnectionDifferenceDerivativeLowered (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
            C i * antidiagonalTupleGridPartialSum
              (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 3) := by
  obtain ⟨C, hC_nn, hC⟩ := kernel_grid_of_conn (I := I) (M := M) hδ₀ F hF
  refine ⟨C, hC_nn, ?_⟩
  intro g₀ g_bg hfix g₁ T htie δ hδ_le hδ_nonneg hbound i hi x
  have hbridge : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i
        (deTurckLieConnectionDifferenceDerivativeLowered (I := I) (M := M) g₀ g₁ g_bg)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
          (deTurckLieConnectionDifferenceDerivativeKernel (I := I) (M := M) g₀ g₁ g_bg)).toSection x) := by
    have h := Tensor.CovGrad.ConnectionDifference.riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq
      (I := I) (M := M) g₀ 2
      (deTurckLieConnectionDifferenceDerivativeLowered (I := I) (M := M) g₀ g₁ g_bg) i x
    rw [lower_raise (I := I) (M := M) g₀ g₁ g_bg] at h
    exact h.symm
  rw [hbridge]
  exact hC g₀ g_bg hfix g₁ T htie hδ_le hδ_nonneg hbound i hi x

private theorem grid_convolution_le
    (b A B C D : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hC : ∀ j, 0 ≤ C j) (hD : ∀ j, 0 ≤ D j) (hB : ∀ j, 0 ≤ B j)
    (n p q w : ℕ) (hw : n + p + q ≤ w + 1)
    (hA_bound : ∀ j, j ≤ n → A j ≤ C j * antidiagonalTupleGridPartialSum b (j + p))
    (hB_bound : ∀ j, j ≤ n → B j ≤ D j * antidiagonalTupleGridPartialSum b (j + q)) :
    (∑ j ∈ Finset.range (n + 1), A j * ∑ l ∈ Finset.range (n + 1 - j), B l) ≤
      (∑ j ∈ Finset.range (n + 1),
        C j * ∑ l ∈ Finset.range (n + 1 - j),
          D l * antidiagonalTuplePairCount (j + p) (l + q)) *
        antidiagonalTupleGridPartialSum b w := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjn : j ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
  have hsum : (∑ l ∈ Finset.range (n + 1 - j), B l) ≤
      ∑ l ∈ Finset.range (n + 1 - j), D l * antidiagonalTupleGridPartialSum b (l + q) := by
    refine Finset.sum_le_sum fun l hl => ?_
    have : l < n + 1 - j := Finset.mem_range.mp hl
    exact hB_bound l (by omega)
  refine (mul_le_mul (hA_bound j hjn) hsum (Finset.sum_nonneg fun l _ => hB l)
    (mul_nonneg (hC j) (antidiagonalTupleGridPartialSum_nonneg b hb (j + p)))).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl => ?_
  have hln : l < n + 1 - j := Finset.mem_range.mp hl
  have hpair := antidiagonalTupleGridPartialSum_mul_le b hb (j + p) (l + q) w (by omega)
  calc
    C j * antidiagonalTupleGridPartialSum b (j + p) *
        (D l * antidiagonalTupleGridPartialSum b (l + q)) =
        (C j * D l) *
          (antidiagonalTupleGridPartialSum b (j + p) * antidiagonalTupleGridPartialSum b (l + q)) := by ring
    _ ≤ (C j * D l) *
        (antidiagonalTuplePairCount (j + p) (l + q) * antidiagonalTupleGridPartialSum b w) :=
      mul_le_mul_of_nonneg_left hpair (mul_nonneg (hC j) (hD l))
    _ = (C j * (D l * antidiagonalTuplePairCount (j + p) (l + q))) *
        antidiagonalTupleGridPartialSum b w := by simp only [mul_assoc]

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem sym_grid_of_conn
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (F : ℕ → ℝ) (hF : ∀ j, 0 ≤ F j) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₀ g_bg : SmoothRiemannianMetric I M),
        (∀ j, j < 3 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j
                (ConnectionDifference.connectionDifferenceSection (I := I) g_bg g₀)).toSection x) ≤ F j) →
        ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
          (_htie : ∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
          {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
          (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
            (ccTensorBilinSymm (I := I) g₀ T) δ)
          (i : ℕ), i < 2 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i
                (deTurckLieConnectionDifferenceDerivativeSym (I := I) (M := M) g₀ T g₁ g_bg)).toSection x) ≤
            C i * antidiagonalTupleGridPartialSum
              (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 3) := by
  classical
  obtain ⟨CL, hCL_nn, hCL⟩ := lowered_grid_of_conn (I := I) (M := M) hδ₀ F hF
  let fr : ℝ := Module.finrank ℝ E
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  let CP : ℕ → ℝ := fun _ => fr ^ 3 * (fr ^ 2 * δ₀ ^ 2 + 1)
  have hCP_nn : ∀ i', 0 ≤ CP i' := by
    intro i'
    exact mul_nonneg (pow_nonneg hfr_nn 3)
      (add_nonneg (mul_nonneg (sq_nonneg fr) (sq_nonneg δ₀)) zero_le_one)
  let CLT : ℕ → ℝ := fun i => operatorFieldApplicationGdiag (E := E) i * ∑ i' ∈ Finset.range (i + 1),
    CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
      CL l * antidiagonalTuplePairCount (i' + 1) (l + 3)
  have hCLT_nn : ∀ i, 0 ≤ CLT i := by
    intro i
    exact mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
      (Finset.sum_nonneg fun i' _ => mul_nonneg (hCP_nn i')
        (Finset.sum_nonneg fun l _ => mul_nonneg (hCL_nn l) (antidiagonalTuplePairCount_nonneg _ _)))
  refine ⟨fun i => 4 * (2 * CL i + 2 * CLT i),
    fun i => by
      have htwo : (0 : ℝ) ≤ 2 := by norm_num
      exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
        (add_nonneg (mul_nonneg htwo (hCL_nn i)) (mul_nonneg htwo (hCLT_nn i))), ?_⟩
  intro g₀ g_bg hfix g₁ T htie δ hδ_le hδ_nonneg hbound i hi x
  let b : ℕ → ℝ := fun l =>
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)
  have hb : ∀ l, 0 ≤ b l := fun l =>
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  let W : ℝ := antidiagonalTupleGridPartialSum b (i + 3)
  have hPfac : ∀ i', i' ≤ i →
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + i') x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 i'
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 3
            (deTurckLieConnectionDifferenceDerivativePerturb (I := I) (M := M) g₀ T))).toSection x) ≤
      CP i' * antidiagonalTupleGridPartialSum b (i' + 1) := by
    intro i' _
    refine (insert_riemannianFiberNormSq (I := I) (M := M) g₀ T i' x).trans ?_
    have hfr3_nn : (0 : ℝ) ≤ fr ^ 3 := pow_nonneg hfr_nn 3
    match i' with
    | 0 =>
        have h0 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 0) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0
              (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) ≤ fr ^ 2 * δ ^ 2 := by
          rw [CovariantGradient.iteratedCovGrad_zero]
          exact riemannianFiberNormSq_ccTensor02Symm_zero_le_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ T hδ_nonneg hbound x
        have hδsq : δ ^ 2 ≤ δ₀ ^ 2 := by
          simpa only [pow_two] using
            mul_le_mul hδ_le hδ_le hδ_nonneg (hδ_nonneg.trans hδ_le)
        have hwin1 : (1 : ℝ) ≤ antidiagonalTupleGridPartialSum b (0 + 1) :=
          one_le_antidiagonalTupleGridPartialSum b hb (by omega)
        have hle1 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 0) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0
              (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) ≤ fr ^ 2 * δ₀ ^ 2 :=
          h0.trans (mul_le_mul_of_nonneg_left hδsq (sq_nonneg fr))
        calc
          fr ^ 3 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 0) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0
                  (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x)
              ≤ fr ^ 3 * (fr ^ 2 * δ₀ ^ 2) := mul_le_mul_of_nonneg_left hle1 hfr3_nn
          _ ≤ fr ^ 3 * (fr ^ 2 * δ₀ ^ 2 + 1) := by
                exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hfr3_nn
          _ ≤ (fr ^ 3 * (fr ^ 2 * δ₀ ^ 2 + 1)) * antidiagonalTupleGridPartialSum b (0 + 1) := by
                refine le_mul_of_one_le_right ?_ hwin1
                exact hCP_nn 0
          _ = CP 0 * antidiagonalTupleGridPartialSum b (0 + 1) := rfl
    | (m + 1) =>
        have h1 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (m + 1)) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (m + 1)
              (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) ≤ b (m + 1) :=
          DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_ccTensor02Symm_le
            (I := I) (M := M) g₀ T (m + 1) x
        have h2 : b (m + 1) ≤ Combinatorics.compositionGrid b (m + 1) :=
          single_le_antidiagonalTupleGridPartialSum b hb (m + 1) (by omega)
        have h3 : Combinatorics.compositionGrid b (m + 1) ≤
            antidiagonalTupleGridPartialSum b ((m + 1) + 1) :=
          antidiagonalTupleGrid_le_partialSum b hb (by omega)
        have hfac1 : (1 : ℝ) ≤ fr ^ 2 * δ₀ ^ 2 + 1 :=
          le_add_of_nonneg_left (mul_nonneg (sq_nonneg fr) (sq_nonneg δ₀))
        have hwin_nn : 0 ≤ antidiagonalTupleGridPartialSum b ((m + 1) + 1) := antidiagonalTupleGridPartialSum_nonneg b hb _
        calc
          fr ^ 3 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (m + 1)) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (m + 1)
                  (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x)
              ≤ fr ^ 3 * antidiagonalTupleGridPartialSum b ((m + 1) + 1) := by
                refine mul_le_mul_of_nonneg_left ?_ hfr3_nn
                exact h1.trans (h2.trans h3)
          _ ≤ CP (m + 1) * antidiagonalTupleGridPartialSum b ((m + 1) + 1) := by
                refine mul_le_mul_of_nonneg_right ?_ hwin_nn
                calc
                  fr ^ 3 = fr ^ 3 * 1 := (mul_one _).symm
                  _ ≤ fr ^ 3 * (fr ^ 2 * δ₀ ^ 2 + 1) :=
                    mul_le_mul_of_nonneg_left hfac1 hfr3_nn
  have hLT : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i
        (deTurckLieConnectionDifferenceDerivativeLoweredPerturb (I := I) (M := M) g₀ T g₁ g_bg)).toSection x) ≤
      CLT i * W := by
    refine (riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
      (I := I) (M := M) g₀ i 0 4 4
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 3
        (deTurckLieConnectionDifferenceDerivativePerturb (I := I) (M := M) g₀ T))
      (deTurckLieConnectionDifferenceDerivativeLowered (I := I) (M := M) g₀ g₁ g_bg) x).trans ?_
    have hconv := grid_convolution_le b
      (fun q => riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + q) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 q
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 3
            (deTurckLieConnectionDifferenceDerivativePerturb (I := I) (M := M) g₀ T))).toSection x))
      (fun q => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + q) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 q
          (deTurckLieConnectionDifferenceDerivativeLowered (I := I) (M := M) g₀ g₁ g_bg)).toSection x))
      CP CL hb hCP_nn hCL_nn
      (fun q => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + q) x _)
      i 1 3 (i + 3) (by omega) hPfac
      (fun l hl => hCL g₀ g_bg hfix g₁ T htie hδ_le hδ_nonneg hbound l (by omega) x)
    simpa only [CLT, mul_assoc] using
      mul_le_mul_of_nonneg_left hconv (operatorFieldApplicationGdiag_nonneg (E := E) i)
  have hL0 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i
        (deTurckLieConnectionDifferenceDerivativeLowered (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤ CL i * W :=
    hCL g₀ g_bg hfix g₁ T htie hδ_le hδ_nonneg hbound i hi x
  have hLG1 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i
        (deTurckLieConnectionDifferenceDerivativeLoweredLinearized (I := I) (M := M) g₀ T g₁ g_bg)).toSection x) ≤
      2 * (CL i * W) + 2 * (CLT i * W) := by
    refine
      (DifferentialGeometry.Analysis.Sobolev.riemannianFiberNormSq_iteratedCovGrad_add_le_deTurckLieConnectionDifferenceDerivative
        (I := I) (M := M) g₀ 0 4 i
      (deTurckLieConnectionDifferenceDerivativeLowered (I := I) (M := M) g₀ g₁ g_bg)
      (deTurckLieConnectionDifferenceDerivativeLoweredPerturb (I := I) (M := M) g₀ T g₁ g_bg) x).trans ?_
    linarith only [hL0, hLT]
  have hperm : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
          (deTurckLieConnectionDifferenceDerivativeLoweredLinearized (I := I) (M := M) g₀ T g₁ g_bg))).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i
          (deTurckLieConnectionDifferenceDerivativeLoweredLinearized (I := I) (M := M) g₀ T g₁ g_bg)).toSection x) :=
    Tensor.CovGrad.RicciDeTurck.riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection
      (I := I) (M := M) g₀ (Equiv.swap (0 : Fin 4) 1)
      (deTurckLieConnectionDifferenceDerivativeLoweredLinearized (I := I) (M := M) g₀ T g₁ g_bg) i x
  refine
    (DifferentialGeometry.Analysis.Sobolev.riemannianFiberNormSq_iteratedCovGrad_add_le_deTurckLieConnectionDifferenceDerivative
      (I := I) (M := M) g₀ 0 4 i
    (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
      (deTurckLieConnectionDifferenceDerivativeLoweredLinearized (I := I) (M := M) g₀ T g₁ g_bg))
    (deTurckLieConnectionDifferenceDerivativeLoweredLinearized (I := I) (M := M) g₀ T g₁ g_bg) x).trans ?_
  rw [hperm]
  linarith only [hLG1]

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem pair_trace_grid_uniform
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ)
        (j : ℕ), j < 2 → ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + j) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 6 2 j
              (deTurckLieConnectionDifferenceDerivativePairTrace (I := I) (M := M) g₀ g₁)).toSection x) ≤
          C j * antidiagonalTupleGridPartialSum
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (j + 1) := by
  classical
  obtain ⟨C2, hC2_nn, hC2⟩ := trace_grid_uniform (I := I) (M := M) 2 hδ₀
  obtain ⟨C4, hC4_nn, hC4⟩ := trace_grid_uniform (I := I) (M := M) 4 hδ₀
  refine ⟨fun j => operatorFieldApplicationGdiag (E := E) j * ∑ i' ∈ Finset.range (j + 1),
      C2 i' * ∑ l ∈ Finset.range (j + 1 - i'),
        C4 l * antidiagonalTuplePairCount (i' + 1) (l + 1),
    fun j => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) j)
      (Finset.sum_nonneg fun i' _ => mul_nonneg (hC2_nn i')
        (Finset.sum_nonneg fun l _ => mul_nonneg (hC4_nn l) (antidiagonalTuplePairCount_nonneg _ _))), ?_⟩
  intro g₀ g₁ T htie δ hδ_le hδ_nonneg hbound j _ x
  let b : ℕ → ℝ := fun l =>
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)
  have hb : ∀ l, 0 ≤ b l := fun l =>
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  let W : ℝ := antidiagonalTupleGridPartialSum b (j + 1)
  rw [pair_trace_def (I := I) (M := M) g₀ g₁]
  refine (riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
    (I := I) (M := M) g₀ j 6 4 2
    (pureTrace (I := I) (M := M) g₀ g₁ 2)
    (pureTrace (I := I) (M := M) g₀ g₁ 4) x).trans ?_
  have hpure2 : ∀ q : ℕ,
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + q) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 q
            (pureTrace (I := I) (M := M) g₀ g₁ 2)).toSection x) ≤
        C2 q * antidiagonalTupleGridPartialSum b (q + 1) := by
    intro q
    have h := hC2 g₀ g₁ T htie hδ_le hδ_nonneg hbound (Equiv.refl _) q x
    rw [reindexedPureTrace, DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq
      (I := I) (M := M) g₀ (2 + 2) 2
        (pureTrace (I := I) (M := M) g₀ g₁ 2) (Equiv.refl _) q x] at h
    simpa only [antidiagonalTupleGridPartialSum, b] using h
  have hpure4 : ∀ q : ℕ,
      riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + q) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 6 4 q
            (pureTrace (I := I) (M := M) g₀ g₁ 4)).toSection x) ≤
        C4 q * antidiagonalTupleGridPartialSum b (q + 1) := by
    intro q
    have h := hC4 g₀ g₁ T htie hδ_le hδ_nonneg hbound (Equiv.refl _) q x
    rw [reindexedPureTrace, DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq
      (I := I) (M := M) g₀ (4 + 2) 4
        (pureTrace (I := I) (M := M) g₀ g₁ 4) (Equiv.refl _) q x] at h
    simpa only [antidiagonalTupleGridPartialSum, b] using h
  have hconv := grid_convolution_le b
    (fun q => riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + q) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 q
        (pureTrace (I := I) (M := M) g₀ g₁ 2)).toSection x))
    (fun q => riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + q) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 6 4 q
        (pureTrace (I := I) (M := M) g₀ g₁ 4)).toSection x))
    C2 C4 hb hC2_nn hC4_nn
    (fun q => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 6 (4 + q) x _)
    j 1 1 (j + 1) (by omega) (fun q _ => hpure2 q) (fun q _ => hpure4 q)
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left hconv (operatorFieldApplicationGdiag_nonneg (E := E) j)

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem exists_deTurckLieConnectionDifferenceDerivativeKernel_gridBound_of_connectionDifference
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (F : ℕ → ℝ) (hF : ∀ j, 0 ≤ F j) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₀ g_bg : SmoothRiemannianMetric I M),
        (∀ j, j < 3 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j
                (ConnectionDifference.connectionDifferenceSection (I := I) g_bg g₀)).toSection x) ≤ F j) →
        ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
          (_htie : ∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
          {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
          (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
            (ccTensorBilinSymm (I := I) g₀ T) δ)
          (i : ℕ), i < 2 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
                (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
            C i * ∑ k ∈ Finset.range (i + 3),
              ∑ n ∈ Finset.range (k + 1),
                ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
                  ∏ m : Fin n,
                    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x) := by
  classical
  obtain ⟨CPT, hCPT_nn, hCPT⟩ := pair_trace_grid_uniform (I := I) (M := M) hδ₀
  obtain ⟨CX, hCX_nn, hCX⟩ := sym_grid_of_conn (I := I) (M := M) hδ₀ F hF
  let fr : ℝ := Module.finrank ℝ E
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨fun i => operatorFieldApplicationGdiag (E := E) i * ∑ i' ∈ Finset.range (i + 1),
      CPT i' * ∑ l ∈ Finset.range (i + 1 - i'),
        (fr * (fr * CX l)) * antidiagonalTuplePairCount (i' + 1) (l + 3),
    fun i => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
      (Finset.sum_nonneg fun i' _ => mul_nonneg (hCPT_nn i')
        (Finset.sum_nonneg fun l _ => mul_nonneg
          (mul_nonneg hfr_nn (mul_nonneg hfr_nn (hCX_nn l))) (antidiagonalTuplePairCount_nonneg _ _))), ?_⟩
  intro g₀ g_bg hfix g₁ T htie δ hδ_le hδ_nonneg hbound i hi x
  let b : ℕ → ℝ := fun l =>
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)
  have hb : ∀ l, 0 ≤ b l := fun l =>
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  let W : ℝ := antidiagonalTupleGridPartialSum b (i + 3)
  let N (r s j : ℕ) (A : SmoothCcTensor g₀ r s) : ℝ :=
    riemannianFiberNormSq (I := I) (M := M) g₀ r (s + j) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ r s j A).toSection x)
  let X : SmoothCcTensor g₀ 0 4 :=
    deTurckLieConnectionDifferenceDerivativeSym (I := I) (M := M) g₀ T g₁ g_bg
  let WX : SmoothCcTensor g₀ 2 6 :=
    DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 deTurckLieConnectionDifferenceDerivativeSigma
      (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 X)
  let PT : SmoothCcTensor g₀ 6 2 :=
    deTurckLieConnectionDifferenceDerivativePairTrace (I := I) (M := M) g₀ g₁
  have hXtower : ∀ l, l ≤ i → N 0 4 l X ≤
      CX l * antidiagonalTupleGridPartialSum b (l + 3) := by
    intro l hl
    exact hCX g₀ g_bg hfix g₁ T htie hδ_le hδ_nonneg hbound l (by omega) x
  have hWtower : ∀ l, l ≤ i → N 2 6 l WX ≤
      (fr * (fr * CX l)) * antidiagonalTupleGridPartialSum b (l + 3) := by
    intro l hl
    calc
      N 2 6 l WX = N 2 6 l (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 X) :=
        DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr
          (I := I) (M := M) g₀ 2 6 deTurckLieConnectionDifferenceDerivativeSigma
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 X) WX
          (fun y d => by rw [DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) l x
      _ ≤ fr * N 1 5 l (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 1 X) :=
        riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 5
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 1 X) l x
      _ ≤ fr * (fr * N 0 4 l X) :=
        mul_le_mul_of_nonneg_left
          (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 0 4 X l x) hfr_nn
      _ ≤ fr * (fr * (CX l * antidiagonalTupleGridPartialSum b (l + 3))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hXtower l hl) hfr_nn) hfr_nn
      _ = (fr * (fr * CX l)) * antidiagonalTupleGridPartialSum b (l + 3) := by
        simp only [mul_assoc]
  have hlift : N 2 2 i
      (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg) =
      N 2 2 i (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 PT WX) := by
    let Y : SmoothCcTensor g₀ 2 (2 + i) := CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 PT WX)
    dsimp only [N]
    rw [deTurckLieConnectionDifferenceDerivativeCoefficient_eq_pairTrace (I := I) (M := M) g₀ g_bg g₁ T htie]
    rw [DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul]
    rw [SmoothCcTensor.toSection_smul]
    change riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((-1 : ℝ) • (Y.toSection x)) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x (Y.toSection x)
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq_smul (I := I) (M := M) g₀ 2 (2 + i) x]
    norm_num
  change N 2 2 i
      (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg) ≤
    (operatorFieldApplicationGdiag (E := E) i * ∑ i' ∈ Finset.range (i + 1),
      CPT i' * ∑ l ∈ Finset.range (i + 1 - i'),
        (fr * (fr * CX l)) * antidiagonalTuplePairCount (i' + 1) (l + 3)) * W
  rw [hlift]
  refine (riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
    (I := I) (M := M) g₀ i 2 6 2 PT WX x).trans ?_
  have hconv := grid_convolution_le b (fun j => N 6 2 j PT) (fun l => N 2 6 l WX)
    CPT (fun l => fr * (fr * CX l)) hb hCPT_nn
    (fun l => mul_nonneg hfr_nn (mul_nonneg hfr_nn (hCX_nn l)))
    (fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (6 + l) x _)
    i 1 3 (i + 3) (by omega)
    (fun j hj => hCPT g₀ g₁ T htie hδ_le hδ_nonneg hbound j (by omega) x) hWtower
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left hconv (operatorFieldApplicationGdiag_nonneg (E := E) i)

end DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel

end

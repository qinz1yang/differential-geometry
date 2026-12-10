module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.LieCorrection.BackgroundDifferences
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.JetBounds

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem jet_add
    (g : SmoothRiemannianMetric I M) (r s n : ℕ)
    (A B : SmoothCcTensor g r s) (a b : ℝ)
    (hA : (∑ j ∈ Finset.range n,
      ‖CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ ^ 2) ≤ a ^ 2)
    (hB : (∑ j ∈ Finset.range n,
      ‖CovariantGradient.iteratedCovGrad (I := I) g r s j B‖ ^ 2) ≤ b ^ 2) :
    (∑ j ∈ Finset.range n,
      ‖CovariantGradient.iteratedCovGrad (I := I) g r s j (A + B)‖ ^ 2) ≤
      2 * (a ^ 2 + b ^ 2) := by
  classical
  have hper : ∀ j : ℕ,
      ‖CovariantGradient.iteratedCovGrad (I := I) g r s j (A + B)‖ ^ 2 ≤
        2 * (‖CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ ^ 2 +
          ‖CovariantGradient.iteratedCovGrad (I := I) g r s j B‖ ^ 2) := by
    intro j
    rw [iteratedCovGrad_add]
    have htri := norm_add_le (CovariantGradient.iteratedCovGrad (I := I) g r s j A)
      (CovariantGradient.iteratedCovGrad (I := I) g r s j B)
    have hsquare := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [hsquare,
      sq_nonneg (‖CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ -
        ‖CovariantGradient.iteratedCovGrad (I := I) g r s j B‖)]
  calc
    _ ≤ ∑ j ∈ Finset.range n,
        2 * (‖CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ ^ 2 +
          ‖CovariantGradient.iteratedCovGrad (I := I) g r s j B‖ ^ 2) :=
      Finset.sum_le_sum fun j _ => hper j
    _ = 2 * ((∑ j ∈ Finset.range n,
          ‖CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ ^ 2) +
        (∑ j ∈ Finset.range n,
          ‖CovariantGradient.iteratedCovGrad (I := I) g r s j B‖ ^ 2)) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 * (a ^ 2 + b ^ 2) := by gcongr

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem jet_sub
    (g : SmoothRiemannianMetric I M) (r s n : ℕ)
    (A B : SmoothCcTensor g r s) (a b : ℝ)
    (hA : (∑ j ∈ Finset.range n,
      ‖CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ ^ 2) ≤ a ^ 2)
    (hB : (∑ j ∈ Finset.range n,
      ‖CovariantGradient.iteratedCovGrad (I := I) g r s j B‖ ^ 2) ≤ b ^ 2) :
    (∑ j ∈ Finset.range n,
      ‖CovariantGradient.iteratedCovGrad (I := I) g r s j (A - B)‖ ^ 2) ≤
      2 * (a ^ 2 + b ^ 2) := by
  classical
  have hper : ∀ j : ℕ,
      ‖CovariantGradient.iteratedCovGrad (I := I) g r s j (A - B)‖ ^ 2 ≤
        2 * (‖CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ ^ 2 +
          ‖CovariantGradient.iteratedCovGrad (I := I) g r s j B‖ ^ 2) := by
    intro j
    rw [iteratedCovGrad_sub]
    have htri := norm_sub_le (CovariantGradient.iteratedCovGrad (I := I) g r s j A)
      (CovariantGradient.iteratedCovGrad (I := I) g r s j B)
    have hsquare := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [hsquare,
      sq_nonneg (‖CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ -
        ‖CovariantGradient.iteratedCovGrad (I := I) g r s j B‖)]
  calc
    _ ≤ ∑ j ∈ Finset.range n,
        2 * (‖CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ ^ 2 +
          ‖CovariantGradient.iteratedCovGrad (I := I) g r s j B‖ ^ 2) :=
      Finset.sum_le_sum fun j _ => hper j
    _ = 2 * ((∑ j ∈ Finset.range n,
          ‖CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ ^ 2) +
        (∑ j ∈ Finset.range n,
          ‖CovariantGradient.iteratedCovGrad (I := I) g r s j B‖ ^ 2)) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 * (a ^ 2 + b ^ 2) := by gcongr

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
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
          ((CovariantGradient.iteratedCovGrad (I := I) g r s i Φ).toSection x) ≤
        C i * ∑ k ∈ Finset.range (i + 2),
          Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k x) :
    (∑ i ∈ Finset.range 2,
      ‖CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤
      ∑ i ∈ Finset.range 2,
        C i * ∑ k ∈ Finset.range (i + 2), K k := by
  classical
  apply Finset.sum_le_sum
  intro i hi
  have hi2 : i < 2 := Finset.mem_range.mp hi
  have hsumInt : MeasureTheory.Integrable
      (fun x => ∑ k ∈ Finset.range (i + 2),
        Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k x)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    apply MeasureTheory.integrable_finsetSum
    intro k hk
    exact (hgrid k (by have := Finset.mem_range.mp hk; omega)).1
  have hscaled : MeasureTheory.Integrable
      (fun x => C i * ∑ k ∈ Finset.range (i + 2),
        Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k x)
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    hsumInt.const_mul (C i)
  have hnorm := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g r (s + i)
    (CovariantGradient.iteratedCovGrad (I := I) g r s i Φ)
    (fun x => C i * ∑ k ∈ Finset.range (i + 2),
      Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k x)
    hscaled (hΦ i hi2)
  refine hnorm.trans ?_
  rw [MeasureTheory.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hC i)
  rw [MeasureTheory.integral_finsetSum _
    (fun k hk => (hgrid k (by have := Finset.mem_range.mp hk; omega)).1)]
  exact Finset.sum_le_sum fun k hk =>
    (hgrid k (by have := Finset.mem_range.mp hk; omega)).2

theorem connSec_h1
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (R : ℝ), 0 ≤ R →
        (∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        (∑ i ∈ Finset.range 2,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i
            (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)‖ ^ 2) ≤ (B R) ^ 2 := by
  classical
  obtain ⟨C, hC, hpt⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_tgrid
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨K, hK, hgrid⟩ := h2_grid_int (I := I) (M := M) hDim g₀
  let Q : ℝ → ℝ := fun R => ∑ i ∈ Finset.range 2,
    C i * ∑ k ∈ Finset.range (i + 2), K R k
  let B : ℝ → ℝ := fun R => Real.sqrt (Q R)
  have hQ : ∀ R : ℝ, 0 ≤ R → 0 ≤ Q R := by
    intro R hR
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hC i)
      (Finset.sum_nonneg fun k _ => hK R hR k)
  refine ⟨B, fun R _ => Real.sqrt_nonneg _, ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R hR hP
  have hgr : ∀ k : ℕ, k ≤ 2 →
      MeasureTheory.Integrable (Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g₀ P k)
        (riemannianVolumeMeasure (I := I) (M := M) g₀) ∧
      (∫ x, Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g₀ P k x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤ K R k := by
    intro k hk
    have hlow : Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g₀ P k =
        fun x => ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x) := by
      rfl
    rw [hlow]
    exact hgrid P R hR hP k hk
  have hle := grid_h1_low (I := I) (M := M) g₀ P (K R) C
    hgr hC (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) (by
      intro i hi x
      simpa only [Parabolic.RicciLinearization.lowJetGrid, Combinatorics.compositionGrid] using
        hpt g₁ P htie hδ_le hδ_nonneg hbound i x)
  change _ ≤ (B R) ^ 2
  rw [show (B R) ^ 2 = Q R by
    simp only [B, Real.sq_sqrt (hQ R hR)]]
  exact hle

theorem kappaDiff_h2
    (hDim : Module.finrank ℝ E = 3)
    (g₀ gB : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        (R : ℝ), 0 ≤ R →
        (∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        (∑ i ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
            (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g₀ -
              TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ gB)‖ ^ 2) ≤
          (B R) ^ 2 := by
  classical
  obtain ⟨BP, hBP, hp⟩ := Parabolic.RicciLinearization.pbLow_h2 (I := I) (M := M) hDim g₀ gB
  let SF : ℝ := ∑ i ∈ Finset.range 3,
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
      (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gB)‖ ^ 2
  have hSF : 0 ≤ SF := Finset.sum_nonneg fun i _ => sq_nonneg _
  let AF : ℝ := Real.sqrt SF
  let Q : ℝ → ℝ := fun R => 2 * (SF + (BP R) ^ 2)
  let B : ℝ → ℝ := fun R => Real.sqrt (Q R)
  have hQ : ∀ R : ℝ, 0 ≤ Q R := by
    intro R
    exact mul_nonneg (by norm_num) (add_nonneg hSF (sq_nonneg _))
  refine ⟨B, fun R _ => Real.sqrt_nonneg _, ?_⟩
  intro g₁ P htie R hR hP
  have hfix : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
        (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gB)‖ ^ 2) ≤ AF ^ 2 := by
    change SF ≤ AF ^ 2
    rw [show AF ^ 2 = SF by simp only [AF, Real.sq_sqrt hSF]]
  have hp' := hp P R hR hP
  rw [lieCorrectionZeroKappa_self_sub_eq_connectionDifferenceLowered_sub_pbLow
    (I := I) (M := M) g₀ g₁ gB P htie]
  have hle := jet_sub (I := I) (M := M) g₀ 0 3 3
    (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gB)
    (lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₀ gB) AF (BP R) hfix hp'
  change _ ≤ (B R) ^ 2
  rw [show (B R) ^ 2 = Q R by
    simp only [B, Real.sq_sqrt (hQ R)]]
  simpa only [Q, AF, Real.sq_sqrt hSF] using hle

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [BoundarylessManifold I M] in
private theorem normSq_scaled
    (g : SmoothRiemannianMetric I M) (r₁ s₁ r₂ s₂ : ℕ)
    (X : SmoothCcTensor g r₁ s₁) (Y : SmoothCcTensor g r₂ s₂)
    (c : ℝ)
    (hpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g r₁ s₁ x (X.toSection x) ≤
        c * riemannianFiberNormSq (I := I) (M := M) g r₂ s₂ x
          (Y.toSection x)) :
    ‖X‖ ^ 2 ≤ c * ‖Y‖ ^ 2 := by
  rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs,
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_mono ?_ ?_ hpt
  · exact Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
      (I := I) (M := M) g r₁ s₁ X
  · exact (Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
      (I := I) (M := M) g r₂ s₂ Y).const_mul c

omit [I.Boundaryless] in
private theorem slotIns_h1
    (g₀ : SmoothRiemannianMetric I M)
    (N : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    (∑ i ∈ Finset.range 2,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 1 N)‖ ^ 2) ≤
      (Module.finrank ℝ E : ℝ) *
        ∑ i ∈ Finset.range 2,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 N)‖ ^ 2 := by
  calc
    _ ≤ ∑ i ∈ Finset.range 2, (Module.finrank ℝ E : ℝ) *
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 N)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      refine normSq_scaled (I := I) (M := M) g₀ 2 (2 + i) 1 (1 + i)
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 1 N))
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 N))
        (Module.finrank ℝ E : ℝ) ?_
      intro x
      have h := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo
        (I := I) (M := M) g₀ 1 N i x
      simpa only [pow_one] using h
    _ = _ := by rw [Finset.mul_sum]

theorem insert_h1
    (hDim : Module.finrank ℝ E = 3)
    (g₀ gB : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (R : ℝ), 0 ≤ R →
        (∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        (∑ i ∈ Finset.range 2,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (lieCorrectionZeroInsertion (I := I) (M := M) g₀ g₁ gB -
              lieCorrectionZeroInsertion (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2) ≤
          (B R) ^ 2 := by
  classical
  obtain ⟨Bt, hBt, htr⟩ := Parabolic.RicciLinearization.trace_h2 (I := I) (M := M) 1 hDim g₀ hδ₀
  obtain ⟨BK, hBK, hk⟩ := kappaDiff_h2 (I := I) (M := M) hDim g₀ gB
  obtain ⟨Cvv, hCvv, hvprod⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g₀ 0 3 1
  obtain ⟨Civ, hCiv, hiprod⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g₀ 2 3 1
  obtain ⟨BC, hBC, hc⟩ := connSec_h1 (I := I) (M := M) hDim g₀ hδ₀
  obtain ⟨Ccdv, hCcdv, hcdvprod⟩ :=
    Parabolic.RicciLinearization.ccOperatorFieldComp_covariantJet_bound_of_h2_h1 (I := I) (M := M) hDim g₀ 1 2 1
  let sf : ℕ → ℝ := fun w => Real.sqrt ((Module.finrank ℝ E : ℝ) ^ w)
  let BV : ℝ → ℝ := fun R => Cvv * Bt R * BK R
  let BI : ℝ → ℝ := fun R => Civ * Bt R * (sf 2 * BV R)
  let BD : ℝ → ℝ := fun R => Ccdv * BI R * BC R
  let B : ℝ → ℝ := fun R => 2 * sf 1 * BD R
  have hsf : ∀ w : ℕ, 0 ≤ sf w := fun w => Real.sqrt_nonneg _
  have hBV : ∀ R : ℝ, 0 ≤ R → 0 ≤ BV R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hCvv (hBt R hR)) (hBK R hR)
  have hBI : ∀ R : ℝ, 0 ≤ R → 0 ≤ BI R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hCiv (hBt R hR))
      (mul_nonneg (hsf 2) (hBV R hR))
  have hBD : ∀ R : ℝ, 0 ≤ R → 0 ≤ BD R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hCcdv (hBI R hR)) (hBC R hR)
  refine ⟨B, fun R hR => mul_nonneg (mul_nonneg (by norm_num) (hsf 1))
    (hBD R hR), ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R hR hP
  let T : SmoothCcTensor g₀ 3 1 :=
    lieCorrectionZeroTr (I := I) (M := M) g₀ g₁ 1 (Equiv.refl _)
  let Ti : SmoothCcTensor g₀ 3 1 :=
    lieCorrectionZeroTr (I := I) (M := M) g₀ g₁ 1 lieCorrectionZeroIVPerm
  let KD : SmoothCcTensor g₀ 0 3 :=
    TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g₀ -
      TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ gB
  let VD : SmoothCcTensor g₀ 0 1 :=
    lieCorrectionZeroVFlat (I := I) (M := M) g₀ g₁ g₀ -
      lieCorrectionZeroVFlat (I := I) (M := M) g₀ g₁ gB
  let VDs : SmoothCcTensor g₀ 2 3 :=
    Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 1 2 VD
  let ID : SmoothCcTensor g₀ 2 1 :=
    lieCorrectionZeroIVField (I := I) (M := M) g₀ g₁ g₀ -
      lieCorrectionZeroIVField (I := I) (M := M) g₀ g₁ gB
  let CD : SmoothCcTensor g₀ 1 1 :=
    lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ g₀ -
      lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ gB
  let ND := lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ gB -
    lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g₀
  let S : SmoothCcTensor g₀ 2 2 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 1 ND
  let SS : SmoothCcTensor g₀ 2 2 :=
    DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
      (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 2
        (Equiv.swap (0 : Fin 2) 1) S)
      (Equiv.swap (0 : Fin 2) 1)
  have hT : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i T‖ ^ 2) ≤ (Bt R) ^ 2 := by
    simpa only [T] using htr g₁ P htie hδ_le hδ_nonneg hbound
      (Equiv.refl _) R hR hP
  have hTi : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i Ti‖ ^ 2) ≤ (Bt R) ^ 2 := by
    simpa only [Ti] using htr g₁ P htie hδ_le hδ_nonneg hbound
      lieCorrectionZeroIVPerm R hR hP
  have hKD : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i KD‖ ^ 2) ≤ (BK R) ^ 2 := by
    simpa only [KD] using hk g₁ P htie R hR hP
  have hT_pure : T =
      cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ 1 := by
    rfl
  have hVD : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 1 i VD‖ ^ 2) ≤ (BV R) ^ 2 := by
    dsimp only [VD]
    rw [lieCorrectionZeroVFlat_sub_eq_trace_comp_kappa_sub (I := I) (M := M) g₀ g₁ gB]
    rw [← hT_pure]
    simpa only [T, KD, BV] using
      hvprod T KD (Bt R) (BK R) (hBt R hR) (hBK R hR) hT hKD
  have hVDs : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 3 i VDs‖ ^ 2) ≤
        (sf 2 * BV R) ^ 2 := by
    simpa only [VDs] using Parabolic.RicciLinearization.slotIter_h2b (I := I) (M := M)
      g₀ 0 1 2 VD (BV R) hVD
  have hID : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 1 i ID‖ ^ 2) ≤ (BI R) ^ 2 := by
    dsimp only [ID]
    rw [lieCorrectionZeroIVField_sub_eq_trace_comp_slotExtend_vflat_sub
      (I := I) (M := M) g₀ g₁ gB]
    simpa only [Ti, VDs, BI] using
      hiprod Ti VDs (Bt R) (sf 2 * BV R) (hBt R hR)
        (mul_nonneg (hsf 2) (hBV R hR)) hTi hVDs
  have hCsec : (∑ i ∈ Finset.range 2,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i
        (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)‖ ^ 2) ≤ (BC R) ^ 2 :=
    hc g₁ P htie hδ_le hδ_nonneg hbound R hR hP
  have hCD : (∑ i ∈ Finset.range 2,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i CD‖ ^ 2) ≤ (BD R) ^ 2 := by
    dsimp only [CD]
    rw [lieCorrectionZeroCdVField_sub_eq_comp_connectionDifference (I := I) (M := M) g₀ g₁ gB]
    simpa only [ID, BD] using
      hcdvprod ID (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) (BI R) (BC R)
        (hBI R hR) (hBC R hR) hID hCsec
  have hN0 : (∑ i ∈ Finset.range 2,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 ND)‖ ^ 2) ≤
        (BD R) ^ 2 := by
    rw [lieCorrectionZeroNEndoSec_sub_insert_eq_lieCorrectionZeroCdVField_sub
      (I := I) (M := M) g₀ g₁ gB]
    simpa only [CD] using hCD
  have hSraw : (∑ i ∈ Finset.range 2,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i S‖ ^ 2) ≤
      (Module.finrank ℝ E : ℝ) * (BD R) ^ 2 := by
    calc
      _ ≤ (Module.finrank ℝ E : ℝ) *
          ∑ i ∈ Finset.range 2,
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 ND)‖ ^ 2 := by
        simpa only [S] using slotIns_h1 (I := I) (M := M) g₀ ND
      _ ≤ (Module.finrank ℝ E : ℝ) * (BD R) ^ 2 :=
        mul_le_mul_of_nonneg_left hN0 (Nat.cast_nonneg _)
  have hS : (∑ i ∈ Finset.range 2,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i S‖ ^ 2) ≤
        (sf 1 * BD R) ^ 2 := by
    refine hSraw.trans_eq ?_
    dsimp only [sf]
    have hsqrt :
        Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 1) ^ 2 =
          (Module.finrank ℝ E : ℝ) ^ 1 :=
      Real.sq_sqrt (pow_nonneg (Nat.cast_nonneg _) 1)
    calc
      _ = Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 1) ^ 2 *
          (BD R) ^ 2 := by rw [hsqrt]; simp only [pow_one]
      _ = _ := by ring
  have hSS_eq : (∑ i ∈ Finset.range 2,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i SS‖ ^ 2) =
      ∑ i ∈ Finset.range 2,
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i S‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs,
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
    exact MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun x => by
        simpa only [SS] using
          riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongr_both_eq
            (I := I) (M := M) g₀ 2 2
            (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1) S i x)
  have hSS : (∑ i ∈ Finset.range 2,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i SS‖ ^ 2) ≤
        (sf 1 * BD R) ^ 2 := by
    rw [hSS_eq]
    exact hS
  rw [lieCorrectionZeroInsertion_eq_lieCorrectionZeroInsertionField (I := I) (M := M) g₀ g₁ gB,
    lieCorrectionZeroInsertion_eq_lieCorrectionZeroInsertionField (I := I) (M := M) g₀ g₁ g₀,
    lieCorrectionZeroInsertionField_sub_eq_nEndoInsert (I := I) (M := M) g₀ g₁ gB]
  change (∑ i ∈ Finset.range 2,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i (S + SS)‖ ^ 2) ≤ _
  have hout := jet_add (I := I) (M := M) g₀ 2 2 2 S SS
    (sf 1 * BD R) (sf 1 * BD R) hS hSS
  change _ ≤ (B R) ^ 2
  exact hout.trans_eq (by
    dsimp only [B]
    ring)

end DifferentialGeometry.Analysis.Spectral

end

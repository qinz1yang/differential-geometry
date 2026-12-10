module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.L2JetBound.PieceL2JetBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.PointwiseIdentity
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.JetBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.LieCorrection.TameBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.Coefficient.L2JetMoser
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.EmptyNorm

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Spectral

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Geometry.TensorField
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.RicciFlow
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath (metricPerturbationPath convexPerturbation
  convexPerturbation_gFibreOpBound metricPerturbationPath_inner_of_mem Icc_subset_metricPerturbationPathDomain)
open DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism (g0FlatCLM metricComparisonDifferenceEndomorphism)
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert (metricComparisonEndomorphism metricComparisonEndomorphism_apply metricComparisonEndomorphism_eq_diff_add_id)
open DifferentialGeometry.Geometry.Metric (cotangentToDual_g0FlatCLM inverseMetricSharpFib_g0FlatCLM)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

abbrev lieFirstOrderPiece := @deTurckLieTraceCoeffPiece

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lieFirstOrder_riemannianFiberNormSq_block6_le (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (b1 b2 b3 b4 b5 b6 : TensorRSSpace r s I x) :
    riemannianFiberNormSq (I := I) (M := M) g r s x (b1 - b2 - b3 - b4 - b5 - b6) ≤
      32 * riemannianFiberNormSq (I := I) (M := M) g r s x b1 +
        32 * riemannianFiberNormSq (I := I) (M := M) g r s x b2 +
        16 * riemannianFiberNormSq (I := I) (M := M) g r s x b3 +
        8 * riemannianFiberNormSq (I := I) (M := M) g r s x b4 +
        4 * riemannianFiberNormSq (I := I) (M := M) g r s x b5 +
        2 * riemannianFiberNormSq (I := I) (M := M) g r s x b6 := by
  have h6 := TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition.riemannianFiberNormSq_sub_le_pt (I := I) (M := M) g r s x (b1 - b2 - b3 - b4 - b5) b6
  have h5 := TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition.riemannianFiberNormSq_sub_le_pt (I := I) (M := M) g r s x (b1 - b2 - b3 - b4) b5
  have h4 := TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition.riemannianFiberNormSq_sub_le_pt (I := I) (M := M) g r s x (b1 - b2 - b3) b4
  have h3 := TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition.riemannianFiberNormSq_sub_le_pt (I := I) (M := M) g r s x (b1 - b2) b3
  have h2 := TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition.riemannianFiberNormSq_sub_le_pt (I := I) (M := M) g r s x b1 b2
  have hn5 := riemannianFiberNormSq_nonneg (I := I) (M := M) g r s x b5
  have hn6 := riemannianFiberNormSq_nonneg (I := I) (M := M) g r s x b6
  linarith

end DifferentialGeometry.Analysis.Sobolev

end

noncomputable section

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Analysis.Sobolev

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private abbrev jet
    (g : SmoothRiemannianMetric I M) (r s n : ℕ)
    (W : SmoothCcTensor g r s) : ℝ :=
  ∑ i ∈ Finset.range n,
    ‖CovariantGradient.iteratedCovGrad (I := I) g r s i W‖ ^ 2

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem low_grid_nonneg
    (g : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
    (k : ℕ) (x : M) :
    0 ≤ Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g P k x := by
  unfold Parabolic.RicciLinearization.lowJetGrid
  exact Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun e _ =>
    Finset.prod_nonneg fun m _ =>
      riemannianFiberNormSq_nonneg (I := I) (M := M) g
        0 (2 + e m) x _

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem jet_add
    (g : SmoothRiemannianMetric I M) (r s n : ℕ)
    (A B : SmoothCcTensor g r s) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : jet (I := I) (M := M) g r s n A ≤ a ^ 2)
    (hB : jet (I := I) (M := M) g r s n B ≤ b ^ 2) :
    jet (I := I) (M := M) g r s n (A + B) ≤
      (2 * (a + b)) ^ 2 := by
  have hterm : ∀ i ∈ Finset.range n,
      ‖CovariantGradient.iteratedCovGrad (I := I) g r s i (A + B)‖ ^ 2 ≤
        2 * (‖CovariantGradient.iteratedCovGrad (I := I) g r s i A‖ ^ 2 +
          ‖CovariantGradient.iteratedCovGrad (I := I) g r s i B‖ ^ 2) := by
    intro i hi
    rw [iteratedCovGrad_add]
    have htri := norm_add_le
      (CovariantGradient.iteratedCovGrad (I := I) g r s i A)
      (CovariantGradient.iteratedCovGrad (I := I) g r s i B)
    nlinarith [norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g r s i A),
      norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g r s i B),
      norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g r s i A +
        CovariantGradient.iteratedCovGrad (I := I) g r s i B),
      sq_nonneg (‖CovariantGradient.iteratedCovGrad (I := I) g r s i A‖ -
        ‖CovariantGradient.iteratedCovGrad (I := I) g r s i B‖)]
  have hsum := Finset.sum_le_sum hterm
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  calc
    _ ≤ 2 * (jet (I := I) (M := M) g r s n A +
          jet (I := I) (M := M) g r s n B) := by
      simpa only [mul_add] using hsum
    _ ≤ 2 * (a ^ 2 + b ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hA hB) (by norm_num)
    _ ≤ (2 * (a + b)) ^ 2 := by
      nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem jet_sub
    (g : SmoothRiemannianMetric I M) (r s n : ℕ)
    (A B : SmoothCcTensor g r s) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : jet (I := I) (M := M) g r s n A ≤ a ^ 2)
    (hB : jet (I := I) (M := M) g r s n B ≤ b ^ 2) :
    jet (I := I) (M := M) g r s n (A - B) ≤
      (2 * (a + b)) ^ 2 := by
  have hterm : ∀ i ∈ Finset.range n,
      ‖CovariantGradient.iteratedCovGrad (I := I) g r s i (A - B)‖ ^ 2 ≤
        2 * (‖CovariantGradient.iteratedCovGrad (I := I) g r s i A‖ ^ 2 +
          ‖CovariantGradient.iteratedCovGrad (I := I) g r s i B‖ ^ 2) := by
    intro i hi
    rw [iteratedCovGrad_sub]
    have htri := norm_sub_le
      (CovariantGradient.iteratedCovGrad (I := I) g r s i A)
      (CovariantGradient.iteratedCovGrad (I := I) g r s i B)
    nlinarith [norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g r s i A),
      norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g r s i B),
      norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g r s i A -
        CovariantGradient.iteratedCovGrad (I := I) g r s i B),
      sq_nonneg (‖CovariantGradient.iteratedCovGrad (I := I) g r s i A‖ -
        ‖CovariantGradient.iteratedCovGrad (I := I) g r s i B‖)]
  have hsum := Finset.sum_le_sum hterm
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  calc
    _ ≤ 2 * (jet (I := I) (M := M) g r s n A +
          jet (I := I) (M := M) g r s n B) := by
      simpa only [mul_add] using hsum
    _ ≤ 2 * (a ^ 2 + b ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hA hB) (by norm_num)
    _ ≤ (2 * (a + b)) ^ 2 := by
      nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]

omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] in
private theorem conn_norm_eq
    (g₀ g₁ : SmoothRiemannianMetric I M) (i : ℕ) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i
        (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)‖ =
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
        (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ := by
  refine eq_of_nonneg_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _) ?_
  rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g₀ 1 (2 + i),
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g₀ 0 (3 + i)]
  exact MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun x =>
      (metricLoweredConnectionDifferenceCoefficient_fiber_norm_sq_eq (I := I) (M := M) g₀ g₁ i x).symm)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem raise_dom_normSq
    (g : SmoothRiemannianMetric I M) (σ : Equiv.Perm (Fin 3))
    (W : SmoothCcTensor g 0 3) (i : ℕ) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g 1 2 i
        (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 1
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g σ W))‖ ^ 2 =
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 3 i W‖ ^ 2 := by
  rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs,
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
  refine MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun x => ?_)
  change riemannianFiberNormSq (I := I) (M := M) g 1 (2 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g 1 2 i
        (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 1
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g σ W))).toSection x) =
    riemannianFiberNormSq (I := I) (M := M) g 0 (3 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g 0 3 i W).toSection x)
  have hraise :=
    riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq
      (I := I) (M := M) g 1
      (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g σ W) i x
  rw [show riemannianFiberNormSq (I := I) (M := M) g 1 (2 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g 1 2 i
        (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 1
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g σ W))).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g 0 (3 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g 0 3 i
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g σ W)).toSection x) by
    simpa only [Nat.reduceAdd] using hraise]
  exact Tensor.CovGrad.RicciDeTurck.riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection
    (I := I) (M := M) g σ W i x

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem sharp_split
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    sharpFlatEndoCc (I := I) g₀ g₁ =
      Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) +
        Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) := by
  rw [sharpFlatEndoCc_eq_endoSlotZeroCcTensor (I := I) (M := M) g₀ g₁,
    metricComparisonEndomorphismField_diff_split (I := I) (M := M) g₀ g₁,
    slotInsertEndoCc_add_local (I := I) (M := M) g₀ 0]

private theorem exists_sharpFlatEndoCc_covariantJetNormSq_two_bound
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
        jet (I := I) (M := M) g₀ 0 2 3 P ≤ R ^ 2 →
        jet (I := I) (M := M) g₀ 1 1 3
          (sharpFlatEndoCc (I := I) g₀ g₁) ≤ (B R) ^ 2 := by
  classical
  obtain ⟨C, hC, hgrid⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨BD, hBD, hdiff⟩ :=
    Parabolic.RicciLinearization.h2_of_grid_low (I := I) (M := M) (r := 1) (s := 1)
      hDim g₀ C hC
  let Fix : SmoothCcTensor g₀ 1 1 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)
  let QF : ℝ := jet (I := I) (M := M) g₀ 1 1 3 Fix
  have hQF : 0 ≤ QF := Finset.sum_nonneg fun i _ => sq_nonneg _
  let AF : ℝ := Real.sqrt QF
  have hAF : 0 ≤ AF := Real.sqrt_nonneg _
  have hFix : jet (I := I) (M := M) g₀ 1 1 3 Fix ≤ AF ^ 2 := by
    change QF ≤ AF ^ 2
    rw [show AF ^ 2 = QF by simp only [AF, Real.sq_sqrt hQF]]
  let B : ℝ → ℝ := fun R => 2 * (BD R + AF)
  refine ⟨B, fun R hR =>
    mul_nonneg (by norm_num) (add_nonneg (hBD R hR) hAF), ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R hR hP
  let Diff : SmoothCcTensor g₀ 1 1 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
      (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)
  have hDiff : jet (I := I) (M := M) g₀ 1 1 3 Diff ≤
      (BD R) ^ 2 := by
    refine hdiff P Diff R hR hP ?_
    intro i hi x
    have hraw := hgrid g₁ P htie hδ_le hδ_nonneg hbound i x
    have himem : i ∈ Finset.range (i + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_self i)
    have hsingle : Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g₀ P i x ≤
        ∑ k ∈ Finset.range (i + 1),
          Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g₀ P k x :=
      Finset.single_le_sum
        (f := fun k => Parabolic.RicciLinearization.lowJetGrid (I := I) (M := M) g₀ P k x)
        (fun k _ => low_grid_nonneg (I := I) (M := M) g₀ P k x) himem
    exact hraw.trans (mul_le_mul_of_nonneg_left hsingle (hC i))
  rw [sharp_split (I := I) (M := M) g₀ g₁]
  simpa only [B, Diff, Fix] using
    jet_add (I := I) (M := M) g₀ 1 1 3 Diff Fix
      (BD R) AF (hBD R hR) hAF hDiff hFix


private theorem psi_h2_tame
    (hDim : Module.finrank ℝ E = 3)
    (g₀ gB : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        jet (I := I) (M := M) g₀ 0 2 3 P ≤ R ^ 2 →
        jet (I := I) (M := M) g₀ 0 2 4 P ≤ A ^ 2 →
        jet (I := I) (M := M) g₀ 1 2 3
          (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ gB) ≤
            (B0 R + B1 R * A) ^ 2 := by
  classical
  obtain ⟨BP, hBP, hpb⟩ :=
    Parabolic.RicciLinearization.pbLow_h2 (I := I) (M := M) hDim g₀ gB
  obtain ⟨BS, hBS, hsharp⟩ :=
    exists_sharpFlatEndoCc_covariantJetNormSq_two_bound (I := I) (M := M) hDim g₀ hδ₀
  obtain ⟨C, hC, happ⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g₀ 1 1 2
  let Fix : SmoothCcTensor g₀ 0 3 :=
    metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gB
  let QF : ℝ := jet (I := I) (M := M) g₀ 0 3 3 Fix
  have hQF : 0 ≤ QF := Finset.sum_nonneg fun i _ => sq_nonneg _
  let AF : ℝ := Real.sqrt QF
  have hAF : 0 ≤ AF := Real.sqrt_nonneg _
  have hFix : jet (I := I) (M := M) g₀ 0 3 3 Fix ≤ AF ^ 2 := by
    change QF ≤ AF ^ 2
    rw [show AF ^ 2 = QF by simp only [AF, Real.sq_sqrt hQF]]
  let K0 : ℝ → ℝ := fun R => 4 * AF + 2 * BP R
  let K1 : ℝ → ℝ := fun _ => 16
  have hK0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K0 R := by
    intro R hR
    exact add_nonneg (mul_nonneg (by norm_num) hAF)
      (mul_nonneg (by norm_num) (hBP R hR))
  have hK1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K1 R := by
    intro R hR
    norm_num [K1]
  let B0 : ℝ → ℝ := fun R => C * K0 R * BS R
  let B1 : ℝ → ℝ := fun R => C * K1 R * BS R
  refine ⟨B0, B1, fun R hR =>
    mul_nonneg (mul_nonneg hC (hK0 R hR)) (hBS R hR),
    fun R hR => mul_nonneg (mul_nonneg hC (hK1 R hR)) (hBS R hR), ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R A hR hA hP2 hP3
  let Self : SmoothCcTensor g₀ 0 3 :=
    DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g₀
  let Pb : SmoothCcTensor g₀ 0 3 :=
    lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₀ gB
  have hSelf : jet (I := I) (M := M) g₀ 0 3 3 Self ≤
      (4 * A) ^ 2 := by
    simpa only [Self] using
      Parabolic.RicciLinearization.kappaSelf_h2 (I := I) (M := M) g₀ g₁ P htie A hP3
  have hPb : jet (I := I) (M := M) g₀ 0 3 3 Pb ≤
      (BP R) ^ 2 := by
    simpa only [Pb] using hpb P R hR hP2
  have hSub := jet_sub (I := I) (M := M) g₀ 0 3 3 Self Fix
    (4 * A) AF (mul_nonneg (by norm_num) hA) hAF hSelf hFix
  have hKapRaw := jet_add (I := I) (M := M) g₀ 0 3 3
    (Self - Fix) Pb (2 * (4 * A + AF)) (BP R)
    (mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (by norm_num) hA) hAF))
    (hBP R hR) hSub hPb
  have hKap : jet (I := I) (M := M) g₀ 0 3 3
      (DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ gB) ≤
      (K0 R + K1 R * A) ^ 2 := by
    rw [lieCorrectionZeroKappa_eq_self_sub_connectionDifferenceLowered_add_pbLow
      (I := I) (M := M) g₀ g₁ gB P htie]
    convert hKapRaw using 1 ;
      simp only [K0, K1] ; ring
  let Raised : SmoothCcTensor g₀ 1 2 :=
    DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
      (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
        (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ gB))
  have hRaised : jet (I := I) (M := M) g₀ 1 2 3 Raised ≤
      (K0 R + K1 R * A) ^ 2 := by
    calc
      _ = jet (I := I) (M := M) g₀ 0 3 3
          (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ gB) := by
        apply Finset.sum_congr rfl
        intro i hi
        simpa only [Raised] using
          raise_dom_normSq (I := I) (M := M) g₀ RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
            (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ gB) i
      _ = jet (I := I) (M := M) g₀ 0 3 3
          (DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ gB) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [deTurckLieFirstOrderBackgroundLoweredConnectionDifference_eq_neg_lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ gB,
          iteratedCovGrad_neg, norm_neg]
      _ ≤ (K0 R + K1 R * A) ^ 2 := hKap
  have hSharp := hsharp g₁ P htie hδ_le hδ_nonneg hbound R hR hP2
  have hOut := happ Raised (sharpFlatEndoCc (I := I) g₀ g₁)
    (K0 R + K1 R * A) (BS R)
    (add_nonneg (hK0 R hR) (mul_nonneg (hK1 R hR) hA))
    (hBS R hR) hRaised hSharp
  have hdef : deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ gB =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2 Raised
        (sharpFlatEndoCc (I := I) g₀ g₁) := by
    rfl
  rw [hdef]
  have hfactor : C * (K0 R + K1 R * A) * BS R =
      B0 R + B1 R * A := by
    simp only [B0, B1]
    ring
  rw [← hfactor]
  exact hOut


omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem traceHessian_eq
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g₀ g₁ =
      lieCorrectionZeroTr (I := I) (M := M) g₀ g₁ 2 Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff_toSection, lieCorrectionZeroTr,
    DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots_toSection]
  apply ContinuousLinearMap.ext
  intro D
  rw [DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlotsFiber_apply, Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianFib,
    ContinuousLinearMap.comp_apply, Parabolic.RicciLinearization.CovariantJetDecomposition.domDomCongrFib_apply]
  rfl

private theorem piece_h2_const
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3))
        (Ψ : SmoothCcTensor g₀ 1 2) (T Q : ℝ),
        0 ≤ T → 0 ≤ Q →
        jet (I := I) (M := M) g₀ 4 2 3
          (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ) ≤ T ^ 2 →
        jet (I := I) (M := M) g₀ 1 2 3 Ψ ≤ Q ^ 2 →
        jet (I := I) (M := M) g₀ 3 2 3
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ σ ρ Ψ) ≤
            (C * T *
              (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2) * Q)) ^ 2 := by
  classical
  obtain ⟨C, hC, happ⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g₀ 3 4 2
  refine ⟨C, hC, ?_⟩
  intro g₁ σ ρ Ψ T Q hT hQ hTrace hΨ
  let S : ℝ := Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hSlot : jet (I := I) (M := M) g₀ 3 4 3
      (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 Ψ)) ≤
      (S * Q) ^ 2 := by
    simpa only [S, Calculus.CovariantDerivative.OperatorApplication.slotExtendIter, Nat.reduceAdd] using
      Parabolic.RicciLinearization.slotIter_h2b (I := I) (M := M) g₀ 1 2 2 Ψ Q hΨ
  have hApp := happ
    (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ)
    (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
      (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 Ψ))
    T (S * Q) hT (mul_nonneg hS hQ) hTrace hSlot
  calc
    _ = jet (I := I) (M := M) g₀ 3 2 3
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 2
          (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ)
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 Ψ))) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [deTurckLieTraceCoeffPiece, Tensor.CovGrad.Permutation.iteratedCovGrad_reindexCoefficientInputSlots,
        Tensor.CovGrad.Permutation.norm_reindexCoefficientInputSlots_eq]
    _ ≤ (C * T * (S * Q)) ^ 2 := hApp
    _ = (C * T *
        (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2) * Q)) ^ 2 := by
      rfl

theorem deTurckLieFirstOrder_h2_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ gB : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        (∑ j ∈ Finset.range 4,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
            (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) (M := M) g₀ g₁ gB)‖ ^ 2) ≤
          (B0 R + B1 R * A) ^ 2 := by
  classical
  obtain ⟨Bt, hBt, htrace⟩ :=
    Parabolic.RicciLinearization.trace2_h2 (I := I) (M := M) hDim g₀ hδ₀
  obtain ⟨Bc0, Bc1, hBc0, hBc1, hconn⟩ :=
    Parabolic.RicciLinearization.connLow_tame (I := I) (M := M) hDim g₀ hδ₀
  obtain ⟨Bp0, Bp1, hBp0, hBp1, hpsi⟩ :=
    psi_h2_tame (I := I) (M := M) hDim g₀ gB hδ₀
  obtain ⟨C, hC, hpiece⟩ :=
    piece_h2_const (I := I) (M := M) hDim g₀
  let S : ℝ := Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  let FixCd : SmoothCcTensor g₀ 1 2 :=
    lieFirstOrderFixCd (I := I) (M := M) g₀ gB
  let QF : ℝ := jet (I := I) (M := M) g₀ 1 2 3 FixCd
  have hQF : 0 ≤ QF := Finset.sum_nonneg fun i _ => sq_nonneg _
  let AF : ℝ := Real.sqrt QF
  have hAF : 0 ≤ AF := Real.sqrt_nonneg _
  have hFix : jet (I := I) (M := M) g₀ 1 2 3 FixCd ≤ AF ^ 2 := by
    change QF ≤ AF ^ 2
    rw [show AF ^ 2 = QF by simp only [AF, Real.sq_sqrt hQF]]
  let D0 : ℝ → ℝ := fun R => 2 * (Bc0 R + AF)
  let D1 : ℝ → ℝ := fun R => 2 * Bc1 R
  have hD0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ D0 R := by
    intro R hR
    exact mul_nonneg (by norm_num) (add_nonneg (hBc0 R hR) hAF)
  have hD1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ D1 R := by
    intro R hR
    exact mul_nonneg (by norm_num) (hBc1 R hR)
  let C0 : ℝ → ℝ := fun R => C * Bt R * (S * Bc0 R)
  let C1 : ℝ → ℝ := fun R => C * Bt R * (S * Bc1 R)
  let P0 : ℝ → ℝ := fun R => C * Bt R * (S * Bp0 R)
  let P1 : ℝ → ℝ := fun R => C * Bt R * (S * Bp1 R)
  let G0 : ℝ → ℝ := fun R => C * Bt R * (S * D0 R)
  let G1 : ℝ → ℝ := fun R => C * Bt R * (S * D1 R)
  have hC0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ C0 R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hC (hBt R hR))
      (mul_nonneg hS (hBc0 R hR))
  have hC1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ C1 R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hC (hBt R hR))
      (mul_nonneg hS (hBc1 R hR))
  have hP0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ P0 R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hC (hBt R hR))
      (mul_nonneg hS (hBp0 R hR))
  have hP1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ P1 R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hC (hBt R hR))
      (mul_nonneg hS (hBp1 R hR))
  have hG0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ G0 R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hC (hBt R hR))
      (mul_nonneg hS (hD0 R hR))
  have hG1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ G1 R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hC (hBt R hR))
      (mul_nonneg hS (hD1 R hR))
  let B0 : ℝ → ℝ := fun R => 8 * G0 R + 746 * C0 R + 384 * P0 R
  let B1 : ℝ → ℝ := fun R => 8 * G1 R + 746 * C1 R + 384 * P1 R
  refine ⟨B0, B1, fun R hR => by
    exact add_nonneg
      (add_nonneg (mul_nonneg (by norm_num) (hG0 R hR))
        (mul_nonneg (by norm_num) (hC0 R hR)))
      (mul_nonneg (by norm_num) (hP0 R hR)), fun R hR => by
    exact add_nonneg
      (add_nonneg (mul_nonneg (by norm_num) (hG1 R hR))
        (mul_nonneg (by norm_num) (hC1 R hR)))
      (mul_nonneg (by norm_num) (hP1 R hR)), ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R A hR hA hP2 hP3
  have hTraceH : jet (I := I) (M := M) g₀ 4 2 3
      (Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g₀ g₁) ≤ (Bt R) ^ 2 := by
    rw [traceHessian_eq (I := I) (M := M) g₀ g₁]
    exact htrace g₁ P htie hδ_le hδ_nonneg hbound
      Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm R hR hP2
  have hTrace : ∀ σ : Equiv.Perm (Fin 4),
      jet (I := I) (M := M) g₀ 4 2 3
        (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ) ≤
          (Bt R) ^ 2 := by
    intro σ
    calc
      _ = jet (I := I) (M := M) g₀ 4 2 3
          (Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g₀ g₁) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact lieFirstOrder_normSq_iteratedCovGrad_deTurckLieTraceCoeff_eq
          (I := I) (M := M) g₀ g₁ σ i
      _ ≤ (Bt R) ^ 2 := hTraceH
  let Qc : ℝ := Bc0 R + Bc1 R * A
  have hQc : 0 ≤ Qc :=
    add_nonneg (hBc0 R hR) (mul_nonneg (hBc1 R hR) hA)
  have hConnLow := hconn g₁ P htie hδ_le hδ_nonneg hbound
    R A hR hA hP2 hP3
  have hConn : jet (I := I) (M := M) g₀ 1 2 3
      (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) ≤ Qc ^ 2 := by
    calc
      _ = jet (I := I) (M := M) g₀ 0 3 3
          (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [conn_norm_eq (I := I) (M := M) g₀ g₁ i]
      _ ≤ Qc ^ 2 := hConnLow
  let Qp : ℝ := Bp0 R + Bp1 R * A
  have hQp : 0 ≤ Qp :=
    add_nonneg (hBp0 R hR) (mul_nonneg (hBp1 R hR) hA)
  have hPsi : jet (I := I) (M := M) g₀ 1 2 3
      (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ gB) ≤ Qp ^ 2 :=
    hpsi g₁ P htie hδ_le hδ_nonneg hbound R A hR hA hP2 hP3
  let Qg : ℝ := D0 R + D1 R * A
  have hQg : 0 ≤ Qg :=
    add_nonneg (hD0 R hR) (mul_nonneg (hD1 R hR) hA)
  have hBackgroundRaw := jet_add (I := I) (M := M) g₀ 1 2 3
    (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) FixCd Qc AF
    hQc hAF hConn hFix
  have hBackground : jet (I := I) (M := M) g₀ 1 2 3
      (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ gB) ≤ Qg ^ 2 := by
    rw [lieFirstOrder_connectionDifferenceBackground_decomp (I := I) (M := M) g₀ g₁ gB]
    convert hBackgroundRaw using 1 ; simp only [Qg, D0, D1, Qc] ; ring
  let Ac : ℝ := C0 R + C1 R * A
  let Ap : ℝ := P0 R + P1 R * A
  let Ag : ℝ := G0 R + G1 R * A
  have hAc : 0 ≤ Ac :=
    add_nonneg (hC0 R hR) (mul_nonneg (hC1 R hR) hA)
  have hAp : 0 ≤ Ap :=
    add_nonneg (hP0 R hR) (mul_nonneg (hP1 R hR) hA)
  have hAg : 0 ≤ Ag :=
    add_nonneg (hG0 R hR) (mul_nonneg (hG1 R hR) hA)
  have hPc : ∀ (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)),
      jet (I := I) (M := M) g₀ 3 2 3
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ σ ρ
          (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)) ≤ Ac ^ 2 := by
    intro σ ρ
    have h := hpiece g₁ σ ρ (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
      (Bt R) Qc (hBt R hR) hQc (hTrace σ) hConn
    convert h using 1 ; simp only [Ac, C0, C1, S, Qc] ; ring
  have hPp : ∀ (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)),
      jet (I := I) (M := M) g₀ 3 2 3
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ σ ρ
          (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ gB)) ≤ Ap ^ 2 := by
    intro σ ρ
    have h := hpiece g₁ σ ρ
      (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ gB)
      (Bt R) Qp (hBt R hR) hQp (hTrace σ) hPsi
    convert h using 1 ; simp only [Ap, P0, P1, S, Qp] ; ring
  have hPg : ∀ (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)),
      jet (I := I) (M := M) g₀ 3 2 3
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ σ ρ
          (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ gB)) ≤ Ag ^ 2 := by
    intro σ ρ
    have h := hpiece g₁ σ ρ
      (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ gB)
      (Bt R) Qg (hBt R hR) hQg (hTrace σ) hBackground
    convert h using 1 ; simp only [Ag, G0, G1, S, Qg] ; ring
  let Z0 : SmoothCcTensor g₀ 3 2 :=
    deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
      (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ gB)
  let Z1 : SmoothCcTensor g₀ 3 2 :=
    deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA
      (Equiv.refl (Fin 3)) (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
  let Z2 : SmoothCcTensor g₀ 3 2 :=
    deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA
      (Equiv.refl (Fin 3))
      (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ gB)
  let Z3 : SmoothCcTensor g₀ 3 2 :=
    deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks
      (Equiv.refl (Fin 3)) (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
  let Z4 : SmoothCcTensor g₀ 3 2 :=
    deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaD RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
      (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
  let Z5 : SmoothCcTensor g₀ 3 2 :=
    deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ (Equiv.refl (Fin 4))
      Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderKoszulMidPerm (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
  let Z6 : SmoothCcTensor g₀ 3 2 :=
    deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ RicciDeTurck.ConnectionDifference.OrderOne.fourTraceSwap13Perm
      (Equiv.refl (Fin 3)) (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
  let Z7 : SmoothCcTensor g₀ 3 2 :=
    deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaASwap
      (Equiv.refl (Fin 3)) (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
  let Z8 : SmoothCcTensor g₀ 3 2 :=
    deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaASwap
      (Equiv.refl (Fin 3))
      (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ gB)
  let Z9 : SmoothCcTensor g₀ 3 2 :=
    deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Analysis.Spectral.ricciQuadraticPermutationCycleZeroThreeOneTwo
      (Equiv.refl (Fin 3)) (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
  let Z10 : SmoothCcTensor g₀ 3 2 :=
    deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaDSwap RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
      (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
  let Z11 : SmoothCcTensor g₀ 3 2 :=
    deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderKoszulMidPerm
      (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
  let Z12 : SmoothCcTensor g₀ 3 2 :=
    deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ RicciDeTurck.ConnectionDifference.OrderOne.fourTraceCyclePerm123
      (Equiv.refl (Fin 3)) (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
  let Z13 : SmoothCcTensor g₀ 3 2 :=
    deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ (Equiv.refl (Fin 4))
      RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
  have hZ0 : jet (I := I) (M := M) g₀ 3 2 3 Z0 ≤ Ag ^ 2 :=
    hPg RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
  have hZ1 : jet (I := I) (M := M) g₀ 3 2 3 Z1 ≤ Ac ^ 2 :=
    hPc lieFirstOrderSigmaA (Equiv.refl (Fin 3))
  have hZ2 : jet (I := I) (M := M) g₀ 3 2 3 Z2 ≤ Ap ^ 2 :=
    hPp lieFirstOrderSigmaA (Equiv.refl (Fin 3))
  have hZ3 : jet (I := I) (M := M) g₀ 3 2 3 Z3 ≤ Ac ^ 2 :=
    hPc RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks (Equiv.refl (Fin 3))
  have hZ4 : jet (I := I) (M := M) g₀ 3 2 3 Z4 ≤ Ac ^ 2 :=
    hPc lieFirstOrderSigmaD RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
  have hZ5 : jet (I := I) (M := M) g₀ 3 2 3 Z5 ≤ Ac ^ 2 :=
    hPc (Equiv.refl (Fin 4)) Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderKoszulMidPerm
  have hZ6 : jet (I := I) (M := M) g₀ 3 2 3 Z6 ≤ Ac ^ 2 :=
    hPc RicciDeTurck.ConnectionDifference.OrderOne.fourTraceSwap13Perm (Equiv.refl (Fin 3))
  have hZ7 : jet (I := I) (M := M) g₀ 3 2 3 Z7 ≤ Ac ^ 2 :=
    hPc lieFirstOrderSigmaASwap (Equiv.refl (Fin 3))
  have hZ8 : jet (I := I) (M := M) g₀ 3 2 3 Z8 ≤ Ap ^ 2 :=
    hPp lieFirstOrderSigmaASwap (Equiv.refl (Fin 3))
  have hZ9 : jet (I := I) (M := M) g₀ 3 2 3 Z9 ≤ Ac ^ 2 :=
    hPc Analysis.Spectral.ricciQuadraticPermutationCycleZeroThreeOneTwo (Equiv.refl (Fin 3))
  have hZ10 : jet (I := I) (M := M) g₀ 3 2 3 Z10 ≤ Ac ^ 2 :=
    hPc lieFirstOrderSigmaDSwap RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
  have hZ11 : jet (I := I) (M := M) g₀ 3 2 3 Z11 ≤ Ac ^ 2 :=
    hPc lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderKoszulMidPerm
  have hZ12 : jet (I := I) (M := M) g₀ 3 2 3 Z12 ≤ Ac ^ 2 :=
    hPc RicciDeTurck.ConnectionDifference.OrderOne.fourTraceCyclePerm123 (Equiv.refl (Fin 3))
  have hZ13 : jet (I := I) (M := M) g₀ 3 2 3 Z13 ≤ Ac ^ 2 :=
    hPc (Equiv.refl (Fin 4)) RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
  let Q2 : ℝ := 2 * (Ac + Ap)
  let Q3 : ℝ := 2 * (Q2 + Ac)
  let Q4 : ℝ := 2 * (Q3 + Ac)
  let Q5 : ℝ := 2 * (Q4 + Ac)
  let Q6 : ℝ := 2 * (Q5 + Ac)
  have hQ2 : 0 ≤ Q2 := mul_nonneg (by norm_num) (add_nonneg hAc hAp)
  have hQ3 : 0 ≤ Q3 := mul_nonneg (by norm_num) (add_nonneg hQ2 hAc)
  have hQ4 : 0 ≤ Q4 := mul_nonneg (by norm_num) (add_nonneg hQ3 hAc)
  have hQ5 : 0 ≤ Q5 := mul_nonneg (by norm_num) (add_nonneg hQ4 hAc)
  have hQ6 : 0 ≤ Q6 := mul_nonneg (by norm_num) (add_nonneg hQ5 hAc)
  have hB12 := jet_add (I := I) (M := M) g₀ 3 2 3 Z1 Z2
    Ac Ap hAc hAp hZ1 hZ2
  have hB123 := jet_sub (I := I) (M := M) g₀ 3 2 3 (Z1 + Z2) Z3
    Q2 Ac hQ2 hAc (by simpa only [Q2] using hB12) hZ3
  have hB1234 := jet_sub (I := I) (M := M) g₀ 3 2 3
    (Z1 + Z2 - Z3) Z4 Q3 Ac hQ3 hAc
    (by simpa only [Q3] using hB123) hZ4
  have hB12345 := jet_sub (I := I) (M := M) g₀ 3 2 3
    (Z1 + Z2 - Z3 - Z4) Z5 Q4 Ac hQ4 hAc
    (by simpa only [Q4] using hB1234) hZ5
  have hBlock1 := jet_sub (I := I) (M := M) g₀ 3 2 3
    (Z1 + Z2 - Z3 - Z4 - Z5) Z6 Q5 Ac hQ5 hAc
    (by simpa only [Q5] using hB12345) hZ6
  have hB78 := jet_add (I := I) (M := M) g₀ 3 2 3 Z7 Z8
    Ac Ap hAc hAp hZ7 hZ8
  have hB789 := jet_sub (I := I) (M := M) g₀ 3 2 3 (Z7 + Z8) Z9
    Q2 Ac hQ2 hAc (by simpa only [Q2] using hB78) hZ9
  have hB78910 := jet_sub (I := I) (M := M) g₀ 3 2 3
    (Z7 + Z8 - Z9) Z10 Q3 Ac hQ3 hAc
    (by simpa only [Q3] using hB789) hZ10
  have hB7891011 := jet_sub (I := I) (M := M) g₀ 3 2 3
    (Z7 + Z8 - Z9 - Z10) Z11 Q4 Ac hQ4 hAc
    (by simpa only [Q4] using hB78910) hZ11
  have hBlock2 := jet_sub (I := I) (M := M) g₀ 3 2 3
    (Z7 + Z8 - Z9 - Z10 - Z11) Z12 Q5 Ac hQ5 hAc
    (by simpa only [Q5] using hB7891011) hZ12
  let Q7 : ℝ := 2 * (Ag + Q6)
  let Q8 : ℝ := 2 * (Q7 + Q6)
  let Q9 : ℝ := 2 * (Q8 + Ac)
  have hQ7 : 0 ≤ Q7 := mul_nonneg (by norm_num) (add_nonneg hAg hQ6)
  have hQ8 : 0 ≤ Q8 := mul_nonneg (by norm_num) (add_nonneg hQ7 hQ6)
  have hQ9 : 0 ≤ Q9 := mul_nonneg (by norm_num) (add_nonneg hQ8 hAc)
  have hOuter1 := jet_add (I := I) (M := M) g₀ 3 2 3 Z0
    (Z1 + Z2 - Z3 - Z4 - Z5 - Z6) Ag Q6 hAg hQ6 hZ0
    (by simpa only [Q6] using hBlock1)
  have hOuter2 := jet_add (I := I) (M := M) g₀ 3 2 3
    (Z0 + (Z1 + Z2 - Z3 - Z4 - Z5 - Z6))
    (Z7 + Z8 - Z9 - Z10 - Z11 - Z12) Q7 Q6 hQ7 hQ6
    (by simpa only [Q7] using hOuter1)
    (by simpa only [Q6] using hBlock2)
  have hAll := jet_add (I := I) (M := M) g₀ 3 2 3
    (Z0 + (Z1 + Z2 - Z3 - Z4 - Z5 - Z6) +
      (Z7 + Z8 - Z9 - Z10 - Z11 - Z12)) Z13
    Q8 Ac hQ8 hAc (by simpa only [Q8] using hOuter2) hZ13
  rw [deTurckLieFirstOrderCoeff_eq_lieFirstOrderPiece_sum
    (I := I) (M := M) g₀ g₁ gB]
  change jet (I := I) (M := M) g₀ 3 2 3
      (Z0 + (Z1 + Z2 - Z3 - Z4 - Z5 - Z6) +
        (Z7 + Z8 - Z9 - Z10 - Z11 - Z12) + Z13) ≤
    (B0 R + B1 R * A) ^ 2
  have hfactor : Q9 = B0 R + B1 R * A := by
    simp only [Q9, Q8, Q7, Q6, Q5, Q4, Q3, Q2,
      Ac, Ap, Ag, B0, B1]
    ring
  rw [← hfactor]
  simpa only [Q9] using hAll


theorem deTurckLieFirstOrder_h2_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ gB : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ A : ℝ, 0 ≤ A → 0 ≤ B A) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (A : ℝ), 0 ≤ A →
        (∑ j ∈ Finset.range 4,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
            (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) (M := M) g₀ g₁ gB)‖ ^ 2) ≤
          (B A) ^ 2 := by
  obtain ⟨B0, B1, hB0, hB1, htame⟩ :=
    deTurckLieFirstOrder_h2_tame_bound (I := I) (M := M) hDim g₀ gB hδ₀
  let B : ℝ → ℝ := fun A => B0 A + B1 A * A
  refine ⟨B, fun A hA =>
    add_nonneg (hB0 A hA) (mul_nonneg (hB1 A hA) hA), ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound A hA hP3
  have hP2 : (∑ j ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (by omega))
      (fun j _ _ => sq_nonneg _)).trans hP3
  simpa only [B] using htame g₁ P htie hδ_le hδ_nonneg hbound
    A A hA hA hP2 hP3
end DifferentialGeometry.Analysis.Sobolev

end

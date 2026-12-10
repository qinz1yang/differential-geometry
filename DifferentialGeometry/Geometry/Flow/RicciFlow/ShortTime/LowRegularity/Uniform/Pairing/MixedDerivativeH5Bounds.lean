module

public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.SecondDerivativePairing.FirstOrderCoefficient
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Pairing.MixedDerivativeH4Bounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Order.First
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.UniformProduct

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Uniform.Pairing

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Analysis.Integration.L2.Tensor
  (integrable_riemannianFiberNormSq_toSection)
open DifferentialGeometry.Geometry.Connection.CovariantGradient (iteratedCovGrad iteratedCovGrad_succ iteratedCovGrad_zero)
open DifferentialGeometry.Analysis.Sobolev (iteratedCovGrad_comp_normSq_eq riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongr_both_eq)
open DifferentialGeometry.Analysis.Integration.L2.Tensor (normSq_le_integral_of_pointwise_fiberNormSq_le_rs tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs)
open DifferentialGeometry.Geometry.Operator.Tensor (rsDomDomCongrSection rsDomDomCongrSection_toSection)
open DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral (operatorFieldApply slotExtend)
open DifferentialGeometry.Geometry.Connection.OperatorField (operatorFieldComposition_zero_eq_operatorFieldApply)
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet (ccTensorToHs ccTensorToHs_smul)
open DifferentialGeometry.Analysis.Spectral (cc_h1_jet_sq deTurckMetricPrincipalDefectTotal norm_ccHs_eq_smoothHs oneMinusConnLapSmooth one_minus_connection_laplacian_squared_pairing_h3_h1_bound pureTrace pureTrace_toSection riemannianFiberNormSq_iteratedCovGrad_slotExtend_le smoothCcToTensorHs_add_two_norm_eq_oneMinusConnLap)
open DifferentialGeometry.Analysis.Calculus.CovariantDerivative (riemannianFiberNormSq_iteratedCovGrad_comp)
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet (iteratedCovGrad_sum_le_spectralNorm)
open DifferentialGeometry.Analysis.Sobolev
  (h1_norm_sq_jet operatorFieldComposition_h1_uniform_bound operatorFieldComposition_h2_uniform_bound)

open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower
  (covGrad_slotExtend_toSection_rsDomDomCongr_b)
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [BoundarylessManifold I M] in
private theorem slot_extend_sq_h5
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (A : SmoothCcTensor g r s) (j : ℕ) :
    ‖iteratedCovGrad (I := I) g (r + 1) (s + 1) j
        (slotExtend (I := I) (M := M) g r s A)‖ ^ 2 ≤
      (Module.finrank ℝ E : ℝ) *
        ‖iteratedCovGrad (I := I) g r s j A‖ ^ 2 := by
  classical
  let F : M → ℝ := fun x => (Module.finrank ℝ E : ℝ) *
    riemannianFiberNormSq (I := I) (M := M) g r (s + j) x
      ((iteratedCovGrad (I := I) g r s j A).toSection x)
  have hFint : Integrable F (riemannianVolumeMeasure (I := I) (M := M) g) := by
    dsimp only [F]
    exact (integrable_riemannianFiberNormSq_toSection
      (I := I) (M := M) g r (s + j)
        (iteratedCovGrad (I := I) g r s j A)).const_mul _
  have hsq := normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g (r + 1) ((s + 1) + j)
      (iteratedCovGrad (I := I) g (r + 1) (s + 1) j
        (slotExtend (I := I) (M := M) g r s A)) F hFint
      (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le
        (I := I) (M := M) g r s A j)
  have hint :
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g r (s + j) x
          ((iteratedCovGrad (I := I) g r s j A).toSection x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        ‖iteratedCovGrad (I := I) g r s j A‖ ^ 2 := by
    rw [SmoothCcTensor.norm_def,
      tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
        (I := I) (M := M) g r (s + j)]
  dsimp only [F] at hsq
  rw [MeasureTheory.integral_const_mul, hint] at hsq
  exact hsq

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem iter_two_jet_two_le_four_h5
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) :
    (∑ j ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g r (s + 2) j
        (iteratedCovGrad (I := I) g r s 2 S)‖ ^ 2) ≤
      ∑ j ∈ Finset.range 4,
        ‖iteratedCovGrad (I := I) g r s j S‖ ^ 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    iteratedCovGrad_zero]
  rw [show ‖iteratedCovGrad (I := I) g r (s + 2) 1
      (iteratedCovGrad (I := I) g r s 2 S)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g r s 3 S‖ ^ 2 by
        exact iteratedCovGrad_comp_normSq_eq
          (I := I) (M := M) g r s 2 1 S]
  nlinarith [sq_nonneg ‖S‖,
    sq_nonneg ‖iteratedCovGrad (I := I) g r s 1 S‖]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem iter_two_jet_three_le_five_h5
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) :
    (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g r (s + 2) j
        (iteratedCovGrad (I := I) g r s 2 S)‖ ^ 2) ≤
      (∑ j ∈ Finset.range 5,
        ‖iteratedCovGrad (I := I) g r s j S‖) ^ 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    iteratedCovGrad_zero]
  rw [show ‖iteratedCovGrad (I := I) g r (s + 2) 1
      (iteratedCovGrad (I := I) g r s 2 S)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g r s 3 S‖ ^ 2 by
        exact iteratedCovGrad_comp_normSq_eq
          (I := I) (M := M) g r s 2 1 S,
    show ‖iteratedCovGrad (I := I) g r (s + 2) 2
      (iteratedCovGrad (I := I) g r s 2 S)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g r s 4 S‖ ^ 2 by
        exact iteratedCovGrad_comp_normSq_eq
          (I := I) (M := M) g r s 2 2 S]
  nlinarith [norm_nonneg S,
    norm_nonneg (iteratedCovGrad (I := I) g r s 1 S),
    norm_nonneg (iteratedCovGrad (I := I) g r s 2 S),
    norm_nonneg (iteratedCovGrad (I := I) g r s 3 S),
    norm_nonneg (iteratedCovGrad (I := I) g r s 4 S)]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem iter_three_jet_two_le_five_h5
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) :
    (∑ j ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g r (s + 3) j
        (iteratedCovGrad (I := I) g r s 3 S)‖ ^ 2) ≤
      (∑ j ∈ Finset.range 5,
        ‖iteratedCovGrad (I := I) g r s j S‖) ^ 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    iteratedCovGrad_zero]
  rw [show ‖iteratedCovGrad (I := I) g r (s + 3) 1
      (iteratedCovGrad (I := I) g r s 3 S)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g r s 4 S‖ ^ 2 by
        exact iteratedCovGrad_comp_normSq_eq
          (I := I) (M := M) g r s 3 1 S]
  nlinarith [norm_nonneg S,
    norm_nonneg (iteratedCovGrad (I := I) g r s 1 S),
    norm_nonneg (iteratedCovGrad (I := I) g r s 2 S),
    norm_nonneg (iteratedCovGrad (I := I) g r s 3 S),
    norm_nonneg (iteratedCovGrad (I := I) g r s 4 S)]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
private theorem covgrad_slot_extend_eq_reindex_h5
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) :
    covGrad (I := I) (M := M) g (r + 1) (s + 1)
        (slotExtend (I := I) (M := M) g r s S) =
      rsDomDomCongrSection (I := I) (M := M) g (r + 1) (s + 1 + 1)
        (Equiv.swap (0 : Fin (s + 1 + 1)) 1)
        (slotExtend (I := I) (M := M) g r (s + 1)
          (covGrad (I := I) (M := M) g r s S)) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [covGrad_slotExtend_toSection_rsDomDomCongr_b
      (I := I) (M := M) g r s S x,
    rsDomDomCongrSection_toSection]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [SigmaCompactSpace M]
    [BoundarylessManifold I M] in
private theorem reindexCoefficientInputSlots_refl_h5 (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (R : SmoothCcTensor g r s) :
    DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g r s R (Equiv.refl _) = R := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  rw [DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots_toSection, DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlotsFiber_apply]
  congr 1

omit [BoundarylessManifold I M] in
private theorem rs_dom_iterated_norm_sq_h5
    (g : SmoothRiemannianMetric I M) (r s i : ℕ)
    (σ : Equiv.Perm (Fin s)) (S : SmoothCcTensor g r s) :
    ‖iteratedCovGrad (I := I) g r s i
        (rsDomDomCongrSection (I := I) (M := M) g r s σ S)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g r s i S‖ ^ 2 := by
  simp only [SmoothCcTensor.norm_def]
  rw [tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g r (s + i),
    tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g r (s + i)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  have h := riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongr_both_eq
    (I := I) (M := M) g r s (Equiv.refl (Fin r)) σ S i x
  rw [reindexCoefficientInputSlots_refl_h5 (I := I) (M := M)] at h
  exact h

omit [BoundarylessManifold I M] in
private theorem slot_covgrad_jet_three_le_four_h5
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) :
    (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g (r + 1) (s + 2) j
        (slotExtend (I := I) (M := M) g r (s + 1)
          (covGrad (I := I) (M := M) g r s S))‖ ^ 2) ≤
      (Module.finrank ℝ E : ℝ) *
        ∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g r s j S‖ ^ 2 := by
  let DS : SmoothCcTensor g r (s + 1) :=
    covGrad (I := I) (M := M) g r s S
  have h0 := slot_extend_sq_h5 (I := I) (M := M) g DS 0
  have h1 := slot_extend_sq_h5 (I := I) (M := M) g DS 1
  have h2 := slot_extend_sq_h5 (I := I) (M := M) g DS 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    iteratedCovGrad_zero]
  dsimp only [DS] at h0 h1 h2 ⊢
  rw [show ‖iteratedCovGrad (I := I) g r (s + 1) 1
      (covGrad (I := I) (M := M) g r s S)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g r s 2 S‖ ^ 2 by
        exact iteratedCovGrad_comp_normSq_eq
          (I := I) (M := M) g r s 1 1 S] at h1
  rw [show ‖iteratedCovGrad (I := I) g r (s + 1) 2
      (covGrad (I := I) (M := M) g r s S)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g r s 3 S‖ ^ 2 by
        exact iteratedCovGrad_comp_normSq_eq
          (I := I) (M := M) g r s 1 2 S] at h2
  simp only [iteratedCovGrad_zero] at h0
  have h0' :
      ‖slotExtend (I := I) (M := M) g r (s + 1)
          (covGrad (I := I) (M := M) g r s S)‖ ^ 2 ≤
        (Module.finrank ℝ E : ℝ) *
          ‖iteratedCovGrad (I := I) g r s 1 S‖ ^ 2 := by
    simpa only [iteratedCovGrad_succ, iteratedCovGrad_zero, Nat.zero_add,
      Nat.add_zero] using h0
  nlinarith [h0', sq_nonneg ‖S‖,
    (Nat.cast_nonneg (Module.finrank ℝ E) :
      0 ≤ (Module.finrank ℝ E : ℝ))]

omit [BoundarylessManifold I M] in
private theorem covgrad_slot_jet_three_le_four_h5
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) :
    (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g (r + 1) (s + 2) j
        (covGrad (I := I) (M := M) g (r + 1) (s + 1)
          (slotExtend (I := I) (M := M) g r s S))‖ ^ 2) ≤
      (Module.finrank ℝ E : ℝ) *
        ∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g r s j S‖ ^ 2 := by
  rw [covgrad_slot_extend_eq_reindex_h5
    (I := I) (M := M) g r s S]
  simpa only [rs_dom_iterated_norm_sq_h5 (I := I) (M := M)] using
    slot_covgrad_jet_three_le_four_h5
      (I := I) (M := M) g r s S

set_option backward.isDefEq.respectTransparency false in
private theorem edge_corner_inner_h1_of_jets_h5
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (g : SmoothRiemannianMetric I M)
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ)
    (hjet : ∀ b : ℕ, b ≤ 3 →
      MetricCovDerivOrderBoundOn (I := I) Set.univ b g gBase Λ)
    (CB : ℝ) (hCB : 0 ≤ CB) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T : SmoothCcTensor g 0 2) (B : SmoothCcTensor g 4 2),
        (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 4 2 j B‖ ^ 2) ≤
            (CB * ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖) ^ 2 →
        let HT : SmoothCcTensor g 0 4 :=
          iteratedCovGrad (I := I) g 0 2 2 T
        let D3T : SmoothCcTensor g 0 5 :=
          covGrad (I := I) (M := M) g 0 4 HT
        let A20 : SmoothCcTensor g 4 4 :=
          covGrad (I := I) (M := M) g 4 3
            (covGrad (I := I) (M := M) g 4 2 B)
        let A11L : SmoothCcTensor g 5 4 :=
          slotExtend (I := I) (M := M) g 4 3
            (covGrad (I := I) (M := M) g 4 2 B)
        let A11R : SmoothCcTensor g 5 4 :=
          covGrad (I := I) (M := M) g 5 3
            (slotExtend (I := I) (M := M) g 4 2 B)
        let Q20 : SmoothCcTensor g 0 4 :=
          operatorFieldApply (I := I) (M := M) g 4 4 A20 HT
        let Q11L : SmoothCcTensor g 0 4 :=
          operatorFieldApply (I := I) (M := M) g 5 4 A11L D3T
        let Q11R : SmoothCcTensor g 0 4 :=
          operatorFieldApply (I := I) (M := M) g 5 4 A11R D3T
        ‖(⟨Q20⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 4)‖ +
            ‖(⟨Q11L⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 4)‖ +
            ‖(⟨Q11R⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 4)‖ ≤
          K * ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ *
            ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ := by
  classical
  obtain ⟨C20, hC20, happ20⟩ :=
    operatorFieldComposition_h1_uniform_bound (I := I) (M := M) hDim gBase hΛ 0 4 4
  obtain ⟨C11, hC11, happ11⟩ :=
    operatorFieldComposition_h2_uniform_bound (I := I) (M := M) hDim gBase hΛ 0 5 4
  obtain ⟨CJ, hCJ, hjet4⟩ := Analysis.Sobolev.TensorHilbert.CovariantJet.iteratedCovGrad_sum_le_spectralNorm (I := I) (M := M) g 2 4
  let n : ℝ := Module.finrank ℝ E
  let Kn : ℝ := Real.sqrt n
  let K : ℝ := C20 * CB * CJ + 2 * (C11 * Kn * CB * CJ)
  have hn : 0 ≤ n := by dsimp only [n]; positivity
  have hKn : 0 ≤ Kn := by dsimp only [Kn]; positivity
  have hKnSq : Kn ^ 2 = n := by
    dsimp only [Kn]
    exact Real.sq_sqrt hn
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro T B hBjet
  let HT : SmoothCcTensor g 0 4 :=
    iteratedCovGrad (I := I) g 0 2 2 T
  let D3T : SmoothCcTensor g 0 5 :=
    covGrad (I := I) (M := M) g 0 4 HT
  let A20 : SmoothCcTensor g 4 4 :=
    covGrad (I := I) (M := M) g 4 3
      (covGrad (I := I) (M := M) g 4 2 B)
  let A11L : SmoothCcTensor g 5 4 :=
    slotExtend (I := I) (M := M) g 4 3
      (covGrad (I := I) (M := M) g 4 2 B)
  let A11R : SmoothCcTensor g 5 4 :=
    covGrad (I := I) (M := M) g 5 3
      (slotExtend (I := I) (M := M) g 4 2 B)
  let Q20 : SmoothCcTensor g 0 4 :=
    operatorFieldApply (I := I) (M := M) g 4 4 A20 HT
  let Q11L : SmoothCcTensor g 0 4 :=
    operatorFieldApply (I := I) (M := M) g 5 4 A11L D3T
  let Q11R : SmoothCcTensor g 0 4 :=
    operatorFieldApply (I := I) (M := M) g 5 4 A11R D3T
  let y : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let q : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖
  have hy : 0 ≤ y := norm_nonneg _
  have hq : 0 ≤ q := norm_nonneg _
  have hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g gBase Λ :=
    hjet 1 (by norm_num)
  have hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g gBase Λ :=
    hjet 2 (by norm_num)
  have hTjetSum :
      ∑ j ∈ Finset.range 5,
        ‖iteratedCovGrad (I := I) g 0 2 j T‖ ≤ CJ * q := by
    have h := hjet4 T
    have hfour : ((4 : ℕ) : ℝ) = (4 : ℝ) := by norm_num
    rw [hfour] at h
    simpa only [q] using h
  have hHTjet :
      (∑ j ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 0 4 j HT‖ ^ 2) ≤
          (CJ * q) ^ 2 := by
    have hshift := iter_two_jet_three_le_five_h5
      (I := I) (M := M) g 0 2 T
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range 5,
        ‖iteratedCovGrad (I := I) g 0 2 j T‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    simpa only [HT] using hshift.trans
      (pow_le_pow_left₀ hsum0 hTjetSum 2)
  have hD3jet :
      (∑ j ∈ Finset.range 2,
        ‖iteratedCovGrad (I := I) g 0 5 j D3T‖ ^ 2) ≤
          (CJ * q) ^ 2 := by
    have hshift := iter_three_jet_two_le_five_h5
      (I := I) (M := M) g 0 2 T
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range 5,
        ‖iteratedCovGrad (I := I) g 0 2 j T‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    simpa only [D3T, HT, iteratedCovGrad_succ, Nat.zero_add] using
      hshift.trans (pow_le_pow_left₀ hsum0 hTjetSum 2)
  have hA20jet :
      (∑ j ∈ Finset.range 2,
        ‖iteratedCovGrad (I := I) g 4 4 j A20‖ ^ 2) ≤
          (CB * y) ^ 2 := by
    have hshift := iter_two_jet_two_le_four_h5
      (I := I) (M := M) g 4 2 B
    simpa only [A20, y, iteratedCovGrad_succ, iteratedCovGrad_zero,
      Nat.zero_add] using hshift.trans hBjet
  have hA11Ljet :
      (∑ j ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 5 4 j A11L‖ ^ 2) ≤
          (Kn * CB * y) ^ 2 := by
    have hshift := slot_covgrad_jet_three_le_four_h5
      (I := I) (M := M) g 4 2 B
    calc
      _ ≤ n * ∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 4 2 j B‖ ^ 2 := by
        simpa only [A11L, n, Nat.reduceAdd] using hshift
      _ ≤ n * (CB * y) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hn
        simpa only [y] using hBjet
      _ = (Kn * CB * y) ^ 2 := by rw [← hKnSq]; ring
  have hA11Rjet :
      (∑ j ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 5 4 j A11R‖ ^ 2) ≤
          (Kn * CB * y) ^ 2 := by
    have hshift := covgrad_slot_jet_three_le_four_h5
      (I := I) (M := M) g 4 2 B
    calc
      _ ≤ n * ∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 4 2 j B‖ ^ 2 := by
        simpa only [A11R, n, Nat.reduceAdd] using hshift
      _ ≤ n * (CB * y) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hn
        simpa only [y] using hBjet
      _ = (Kn * CB * y) ^ 2 := by rw [← hKnSq]; ring
  have hQ20 :
      ‖(⟨Q20⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 4)‖ ≤
        C20 * (CB * y) * (CJ * q) := by
    simpa only [Q20, operatorFieldComposition_zero_eq_operatorFieldApply] using
      happ20 g hEq hjet1 hjet2 A20 HT (CB * y) (CJ * q)
        (mul_nonneg hCB hy) (mul_nonneg hCJ hq) hA20jet hHTjet
  have hQ11L :
      ‖(⟨Q11L⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 4)‖ ≤
        C11 * (Kn * CB * y) * (CJ * q) := by
    simpa only [Q11L, operatorFieldComposition_zero_eq_operatorFieldApply] using
      happ11 g hEq hjet1 hjet2 A11L D3T (Kn * CB * y) (CJ * q)
        (mul_nonneg (mul_nonneg hKn hCB) hy) (mul_nonneg hCJ hq)
        hA11Ljet hD3jet
  have hQ11R :
      ‖(⟨Q11R⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 4)‖ ≤
        C11 * (Kn * CB * y) * (CJ * q) := by
    simpa only [Q11R, operatorFieldComposition_zero_eq_operatorFieldApply] using
      happ11 g hEq hjet1 hjet2 A11R D3T (Kn * CB * y) (CJ * q)
        (mul_nonneg (mul_nonneg hKn hCB) hy) (mul_nonneg hCJ hq)
        hA11Rjet hD3jet
  dsimp only [Q20, Q11L, Q11R, A20, A11L, A11R, D3T, HT,
    K, y, q] at hQ20 hQ11L hQ11R ⊢
  nlinarith

private theorem trace_three_app_h1_h5
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (g : SmoothRiemannianMetric I M)
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g gBase Λ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Cj : ℝ), 0 ≤ Cj →
      ∀ (Tr : SmoothCcTensor g 4 2),
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 4 2 j Tr‖ ^ 2) ≤ Cj ^ 2 →
      ∀ Q20 Q11L Q11R : SmoothCcTensor g 0 4,
        let P20 : SmoothCcTensor g 0 2 :=
          operatorFieldApply (I := I) (M := M) g 4 2 Tr Q20
        let P11L : SmoothCcTensor g 0 2 :=
          operatorFieldApply (I := I) (M := M) g 4 2 Tr Q11L
        let P11R : SmoothCcTensor g 0 2 :=
          operatorFieldApply (I := I) (M := M) g 4 2 Tr Q11R
        ‖(⟨P20⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 2)‖ +
            ‖(⟨P11L⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 2)‖ +
            ‖(⟨P11R⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 2)‖ ≤
          C * Cj * (‖(⟨Q20⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 4)‖ +
            ‖(⟨Q11L⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 4)‖ +
            ‖(⟨Q11R⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 4)‖) := by
  classical
  obtain ⟨C, hC, happ⟩ :=
    operatorFieldComposition_h2_uniform_bound (I := I) (M := M) hDim gBase hΛ 0 4 2
  refine ⟨C, hC, ?_⟩
  intro Cj hCj Tr hTrjet Q20 Q11L Q11R
  have outer (Q : SmoothCcTensor g 0 4) :
      ‖(⟨operatorFieldApply (I := I) (M := M) g 4 2 Tr Q⟩ :
          Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 2)‖ ≤
        C * Cj * ‖(⟨Q⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 4)‖ := by
    have hQjet :
        (∑ j ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g 0 4 j Q‖ ^ 2) ≤
            ‖(⟨Q⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 4)‖ ^ 2 := by
      calc
        _ = ‖(⟨Q⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 4)‖ ^ 2 := by
          simpa only [Finset.sum_range_succ, Finset.sum_range_zero,
            zero_add, iteratedCovGrad_zero, iteratedCovGrad_succ,
            Nat.zero_add, Nat.add_zero] using
              (Analysis.Sobolev.h1_norm_sq_jet (I := I) (M := M) g 0 4 Q).symm
        _ ≤ _ := le_rfl
    simpa only [operatorFieldComposition_zero_eq_operatorFieldApply] using
      happ g hEq hjet1 hjet2 Tr Q Cj
        ‖(⟨Q⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 4)‖ hCj
        (norm_nonneg _) hTrjet hQjet
  have h20 := outer Q20
  have h11L := outer Q11L
  have h11R := outer Q11R
  nlinarith

omit [BoundarylessManifold I M] in
private theorem three_corner_pair_h5_le
    (g : SmoothRiemannianMetric I M)
    (T P20 P11L P11R : SmoothCcTensor g 0 2) :
    let W := oneMinusConnLapSmooth (I := I) g 0 2 T
    let V := oneMinusConnLapSmooth (I := I) g 0 2
      (oneMinusConnLapSmooth (I := I) g 0 2 W)
    |Analysis.Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P20.toFun| +
        |Analysis.Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11L.toFun| +
        |Analysis.Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11R.toFun| ≤
      ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ *
        (‖(⟨P20⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 2)‖ +
          ‖(⟨P11L⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 2)‖ +
          ‖(⟨P11R⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 2)‖) := by
  let W := oneMinusConnLapSmooth (I := I) g 0 2 T
  let V := oneMinusConnLapSmooth (I := I) g 0 2
    (oneMinusConnLapSmooth (I := I) g 0 2 W)
  let z := ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖
  have hspec (P : SmoothCcTensor g 0 2) :
      ‖ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ) P‖ =
        ‖(⟨P⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 2)‖ := by
    have hspectral := cc_h1_jet_sq (I := I) (M := M) g P
    have hintrinsic := Analysis.Sobolev.h1_norm_sq_jet (I := I) (M := M) g 0 2 P
    nlinarith [norm_nonneg
      (ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ) P),
      norm_nonneg (⟨P⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 2)]
  have hshift :
      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) W‖ = z := by
    dsimp only [z]
    rw [norm_ccHs_eq_smoothHs, norm_ccHs_eq_smoothHs]
    have h := (smoothCcToTensorHs_add_two_norm_eq_oneMinusConnLap
      (I := I) (M := M) g 3 T).symm
    have hthree : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
    have hfive : (((3 + 2 : ℕ) : ℝ)) = (5 : ℝ) := by norm_num
    rw [hthree, hfive] at h
    simpa only [W] using h
  have h20 := one_minus_connection_laplacian_squared_pairing_h3_h1_bound
    (I := I) (M := M) g W P20
  have h11L := one_minus_connection_laplacian_squared_pairing_h3_h1_bound
    (I := I) (M := M) g W P11L
  have h11R := one_minus_connection_laplacian_squared_pairing_h3_h1_bound
    (I := I) (M := M) g W P11R
  change |Analysis.Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P20.toFun| ≤ _ at h20
  change |Analysis.Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11L.toFun| ≤ _ at h11L
  change |Analysis.Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11R.toFun| ≤ _ at h11R
  rw [hshift, hspec P20] at h20
  rw [hshift, hspec P11L] at h11L
  rw [hshift, hspec P11R] at h11R
  dsimp only [V, W, z]
  nlinarith

theorem mixed_derivative_action_h1_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ rho : ℝ, 0 < rho ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ b : ℕ, b ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ b g gBase Λ) →
        ∃ G : ℝ, 0 ≤ G ∧
          ∀ (T : SmoothCcTensor g 0 2)
            (_hTsymm : ∀ (x : M) (u v : TangentSpace I x),
              ccTensorBilin (I := I) g T x u v =
                ccTensorBilin (I := I) g T x v u)
            {delta : ℝ}, delta ≤ 1 / 3 → 0 ≤ delta →
            ∀ (hdelta : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
                (ccTensorBilinSymm (I := I) g T) delta)
              (hdeltaZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
                (ccTensorBilinSymm (I := I) g
                  (0 : SmoothCcTensor g 0 2)) delta),
            ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ rho →
            ∀ {a : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 →
            let gm := DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.metricPerturbationPath
              (I := I) g T 0 hdelta hdeltaZ a
            let B : SmoothCcTensor g 4 2 :=
              Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.lieDecomposition2 (I := I) (M := M) g T hdelta hdeltaZ a +
                (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gm -
                  deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g) +
                (-2 * a : ℝ) •
                  DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T
            let HT : SmoothCcTensor g 0 4 :=
              iteratedCovGrad (I := I) g 0 2 2 T
            let Tr : SmoothCcTensor g 4 2 :=
              DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g 2
            let P20 : SmoothCcTensor g 0 2 :=
              operatorFieldApply (I := I) (M := M) g 4 2 Tr
                (operatorFieldApply (I := I) (M := M) g 4 4
                  (covGrad (I := I) (M := M) g 4 3
                    (covGrad (I := I) (M := M) g 4 2 B)) HT)
            let P11L : SmoothCcTensor g 0 2 :=
              operatorFieldApply (I := I) (M := M) g 4 2 Tr
                (operatorFieldApply (I := I) (M := M) g 5 4
                  (slotExtend (I := I) (M := M) g 4 3
                    (covGrad (I := I) (M := M) g 4 2 B))
                  (covGrad (I := I) (M := M) g 0 4 HT))
            let P11R : SmoothCcTensor g 0 2 :=
              operatorFieldApply (I := I) (M := M) g 4 2 Tr
                (operatorFieldApply (I := I) (M := M) g 5 4
                  (covGrad (I := I) (M := M) g 5 3
                    (slotExtend (I := I) (M := M) g 4 2 B))
                  (covGrad (I := I) (M := M) g 0 4 HT))
            ‖(⟨P20⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 2)‖ +
                ‖(⟨P11L⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 2)‖ +
                ‖(⟨P11R⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 2)‖ ≤
              G * ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ *
                ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ := by
  classical
  obtain ⟨rhoB, CB, hrhoB, hCB, hedge⟩ :=
    Coefficients.ricciDeTurckTopOrderCoefficient_h3_uniform_bound (I := I) (M := M) hDim gBase hΛ
  obtain ⟨rhoTr, _, Cj, hrhoTr, _, hCj, hpure⟩ :=
    DifferentialGeometry.Analysis.Spectral.exists_uniform_pureTrace_metricComparisonEndomorphismField_bound (I := I) (M := M) hDim gBase hΛ
  refine ⟨min rhoB rhoTr, lt_min hrhoB hrhoTr, ?_⟩
  intro g hEq hjet
  obtain ⟨K, hK, hinner⟩ := edge_corner_inner_h1_of_jets_h5
    (I := I) (M := M) hDim gBase hΛ g hEq hjet CB hCB
  have hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g gBase Λ :=
    hjet 1 (by norm_num)
  have hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g gBase Λ :=
    hjet 2 (by norm_num)
  obtain ⟨C, hC, houter⟩ := trace_three_app_h1_h5
    (I := I) (M := M) hDim gBase hΛ g hEq hjet1 hjet2
  let G : ℝ := C * Cj * K
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  refine ⟨G, hG, ?_⟩
  intro T hTsymm delta hdelta_le hdelta0 hdelta hdeltaZ hT2 a ha
  let gm : SmoothRiemannianMetric I M :=
    DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.metricPerturbationPath
      (I := I) g T 0 hdelta hdeltaZ a
  let B : SmoothCcTensor g 4 2 :=
    Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.lieDecomposition2 (I := I) (M := M) g T hdelta hdeltaZ a +
      (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gm -
        deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g) +
      (-2 * a : ℝ) • DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient
        (I := I) (M := M) g gm T
  let HT : SmoothCcTensor g 0 4 :=
    iteratedCovGrad (I := I) g 0 2 2 T
  let D3T : SmoothCcTensor g 0 5 :=
    covGrad (I := I) (M := M) g 0 4 HT
  let A20 : SmoothCcTensor g 4 4 :=
    covGrad (I := I) (M := M) g 4 3
      (covGrad (I := I) (M := M) g 4 2 B)
  let A11L : SmoothCcTensor g 5 4 :=
    slotExtend (I := I) (M := M) g 4 3
      (covGrad (I := I) (M := M) g 4 2 B)
  let A11R : SmoothCcTensor g 5 4 :=
    covGrad (I := I) (M := M) g 5 3
      (slotExtend (I := I) (M := M) g 4 2 B)
  let Tr : SmoothCcTensor g 4 2 :=
    DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g 2
  let Q20 : SmoothCcTensor g 0 4 :=
    operatorFieldApply (I := I) (M := M) g 4 4 A20 HT
  let Q11L : SmoothCcTensor g 0 4 :=
    operatorFieldApply (I := I) (M := M) g 5 4 A11L D3T
  let Q11R : SmoothCcTensor g 0 4 :=
    operatorFieldApply (I := I) (M := M) g 5 4 A11R D3T
  let P20 : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 4 2 Tr Q20
  let P11L : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 4 2 Tr Q11L
  let P11R : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 4 2 Tr Q11R
  let y : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let q : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖
  have hT2B :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ rhoB :=
    hT2.trans (min_le_left _ _)
  have hBjet :
      (∑ j ∈ Finset.range 4,
        ‖iteratedCovGrad (I := I) g 4 2 j B‖ ^ 2) ≤
          (CB * y) ^ 2 := by
    simpa only [B, gm, y] using
      hedge g hEq hjet T hTsymm hdelta_le hdelta0 hdelta hdeltaZ hT2B ha
  have hzero2 :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
        (0 : SmoothCcTensor g 0 2)‖ ≤ rhoTr := by
    rw [show (0 : SmoothCcTensor g 0 2) =
        (0 : ℝ) • (0 : SmoothCcTensor g 0 2) by simp,
      ccTensorToHs_smul, zero_smul, norm_zero]
    exact le_of_lt hrhoTr
  have hzeroTie : ∀ (p : M) (u v : TangentSpace I p),
      g.inner p u v = g.inner p u v +
        ccTensorBilinSymm (I := I) g
          (0 : SmoothCcTensor g 0 2) p u v := by
    intro p u v
    rw [ccTensorBilinSymm_apply, Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero,
      Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero]
    ring
  have hTrpure : Tr = pureTrace (I := I) (M := M) g g 2 := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    rw [pureTrace_toSection,
      DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField_toSection]
  have hTrjet :
      (∑ j ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 4 2 j Tr‖ ^ 2) ≤ Cj ^ 2 := by
    have hp := hpure g hEq hjet (0 : SmoothCcTensor g 0 2) g
      hdelta_le hdelta0 hdeltaZ hzero2 hzeroTie
    have hj := hp.2.1
    have hzero3 :
        ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ)
          (0 : SmoothCcTensor g 0 2)‖ = 0 := by
      rw [show (0 : SmoothCcTensor g 0 2) =
          (0 : ℝ) • (0 : SmoothCcTensor g 0 2) by simp,
        ccTensorToHs_smul, zero_smul, norm_zero]
    have hj' :
        (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 4 2 j Tr‖ ^ 2) ≤ Cj ^ 2 := by
      rw [hTrpure]
      simpa only [hzero3, add_zero, mul_one] using hj
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      iteratedCovGrad_zero] at hj' ⊢
    nlinarith [hj', sq_nonneg
      ‖iteratedCovGrad (I := I) g 4 2 3 Tr‖]
  have hIn := hinner T B hBjet
  have hOut := houter Cj hCj Tr hTrjet Q20 Q11L Q11R
  have hscale : 0 ≤ C * Cj := mul_nonneg hC hCj
  calc
    ‖(⟨P20⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 2)‖ +
          ‖(⟨P11L⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 2)‖ +
          ‖(⟨P11R⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 2)‖
        ≤ C * Cj * (‖(⟨Q20⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 4)‖ +
          ‖(⟨Q11L⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 4)‖ +
          ‖(⟨Q11R⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 4)‖) := hOut
    _ ≤ C * Cj * (K * y * q) :=
      mul_le_mul_of_nonneg_left (by simpa only [Q20, Q11L, Q11R,
        A20, A11L, A11R, D3T, HT, y, q] using hIn) hscale
    _ = G * y * q := by dsimp only [G]; ring

set_option backward.isDefEq.respectTransparency false in
theorem mixed_derivative_action_pairing_h5_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ rho : ℝ, 0 < rho ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ b : ℕ, b ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ b g gBase Λ) →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ (T : SmoothCcTensor g 0 2)
            (_hTsymm : ∀ (x : M) (u v : TangentSpace I x),
              ccTensorBilin (I := I) g T x u v =
                ccTensorBilin (I := I) g T x v u)
            {delta : ℝ}, delta ≤ 1 / 3 → 0 ≤ delta →
            ∀ (hdelta : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
                (ccTensorBilinSymm (I := I) g T) delta)
              (hdeltaZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
                (ccTensorBilinSymm (I := I) g
                  (0 : SmoothCcTensor g 0 2)) delta),
            ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ rho →
            ∀ {a : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 →
            let gm := DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.metricPerturbationPath
              (I := I) g T 0 hdelta hdeltaZ a
            let B : SmoothCcTensor g 4 2 :=
              Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.lieDecomposition2 (I := I) (M := M) g T hdelta hdeltaZ a +
                (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gm -
                  deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g) +
                (-2 * a : ℝ) •
                  DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T
            let HT : SmoothCcTensor g 0 4 :=
              iteratedCovGrad (I := I) g 0 2 2 T
            let Tr : SmoothCcTensor g 4 2 :=
              DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g 2
            let P20 : SmoothCcTensor g 0 2 :=
              operatorFieldApply (I := I) (M := M) g 4 2 Tr
                (operatorFieldApply (I := I) (M := M) g 4 4
                  (covGrad (I := I) (M := M) g 4 3
                    (covGrad (I := I) (M := M) g 4 2 B)) HT)
            let P11L : SmoothCcTensor g 0 2 :=
              operatorFieldApply (I := I) (M := M) g 4 2 Tr
                (operatorFieldApply (I := I) (M := M) g 5 4
                  (slotExtend (I := I) (M := M) g 4 3
                    (covGrad (I := I) (M := M) g 4 2 B))
                  (covGrad (I := I) (M := M) g 0 4 HT))
            let P11R : SmoothCcTensor g 0 2 :=
              operatorFieldApply (I := I) (M := M) g 4 2 Tr
                (operatorFieldApply (I := I) (M := M) g 5 4
                  (covGrad (I := I) (M := M) g 5 3
                    (slotExtend (I := I) (M := M) g 4 2 B))
                  (covGrad (I := I) (M := M) g 0 4 HT))
            let V : SmoothCcTensor g 0 2 :=
              oneMinusConnLapSmooth (I := I) g 0 2
                (oneMinusConnLapSmooth (I := I) g 0 2
                  (oneMinusConnLapSmooth (I := I) g 0 2 T))
            2 * (|Analysis.Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P20.toFun| +
                |Analysis.Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11L.toFun| +
                |Analysis.Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11R.toFun|) ≤
              C * ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ *
                ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ *
                ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ := by
  classical
  obtain ⟨rho, hrho, hcorner⟩ :=
    mixed_derivative_action_h1_uniform_bound (I := I) (M := M) hDim gBase hΛ
  refine ⟨rho, hrho, ?_⟩
  intro g hEq hjet
  obtain ⟨G, hG, hH1⟩ := hcorner g hEq hjet
  refine ⟨2 * G, mul_nonneg (by norm_num) hG, ?_⟩
  intro T hTsymm delta hdelta_le hdelta0 hdelta hdeltaZ hT2 a ha
  let gm : SmoothRiemannianMetric I M :=
    DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.metricPerturbationPath
      (I := I) g T 0 hdelta hdeltaZ a
  let B : SmoothCcTensor g 4 2 :=
    Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.lieDecomposition2 (I := I) (M := M) g T hdelta hdeltaZ a +
      (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gm -
        deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g) +
      (-2 * a : ℝ) • DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient
        (I := I) (M := M) g gm T
  let HT : SmoothCcTensor g 0 4 :=
    iteratedCovGrad (I := I) g 0 2 2 T
  let Tr : SmoothCcTensor g 4 2 :=
    DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g 2
  let P20 : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 4 2 Tr
      (operatorFieldApply (I := I) (M := M) g 4 4
        (covGrad (I := I) (M := M) g 4 3
          (covGrad (I := I) (M := M) g 4 2 B)) HT)
  let P11L : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 4 2 Tr
      (operatorFieldApply (I := I) (M := M) g 5 4
        (slotExtend (I := I) (M := M) g 4 3
          (covGrad (I := I) (M := M) g 4 2 B))
        (covGrad (I := I) (M := M) g 0 4 HT))
  let P11R : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 4 2 Tr
      (operatorFieldApply (I := I) (M := M) g 5 4
        (covGrad (I := I) (M := M) g 5 3
          (slotExtend (I := I) (M := M) g 4 2 B))
        (covGrad (I := I) (M := M) g 0 4 HT))
  let y : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let q : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖
  let z : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖
  have hz : 0 ≤ z := norm_nonneg _
  have hp := three_corner_pair_h5_le
    (I := I) (M := M) g T P20 P11L P11R
  have hh1 := hH1 T hTsymm hdelta_le hdelta0 hdelta hdeltaZ hT2 ha
  have hscaled :
      z * (‖(⟨P20⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 2)‖ +
          ‖(⟨P11L⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 2)‖ +
          ‖(⟨P11R⟩ : Analysis.Spectral.Tensor.Variational.SmoothCcTensorH1 g 0 2)‖) ≤
        z * (G * y * q) := by
    apply mul_le_mul_of_nonneg_left _ hz
    simpa only [P20, P11L, P11R, Tr, HT, B, gm, y, q] using hh1
  dsimp only [P20, P11L, P11R, Tr, HT, B, gm, y, q, z] at hp hscaled ⊢
  nlinarith

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Uniform.Pairing

end

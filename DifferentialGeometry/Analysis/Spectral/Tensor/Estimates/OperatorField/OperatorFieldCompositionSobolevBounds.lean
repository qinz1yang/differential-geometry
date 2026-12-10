module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormProduct.Defs
public import DifferentialGeometry.Analysis.Sobolev.OperatorField.Composition
import all DifferentialGeometry.Analysis.Sobolev.OperatorField.Composition

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Sobolev (fiber_rs_cont fiber_rs_nonneg fiber_rs_lp2 rsFiber_slotExtend rsFiber3_le_6 rs_l6_l3_l2)

local notation "general_rsFiberFun" => DifferentialGeometry.Analysis.Sobolev.rsFiberFun

local notation "general_fiber_rs_cont" => fiber_rs_cont

local notation "general_fiber_rs_nonneg" => fiber_rs_nonneg

local notation "general_fiber_rs_lp2" => fiber_rs_lp2

local notation "general_rsFiber_slotExtend" => rsFiber_slotExtend

local notation "general_rsFiber3_le_6" => rsFiber3_le_6

local notation "general_rs_l6_l3_l2" => rs_l6_l3_l2

open scoped ContDiff _root_.Manifold _root_.Topology BigOperators ENNReal
open MeasureTheory
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

open DifferentialGeometry.Analysis.Spectral.Tensor.Variational

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem fiberLpFun_eq_general
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) :
    Integration.L2.Tensor.FiberNormProduct.fiberLpFun g r s S = general_rsFiberFun g r s S := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] in
private theorem fiber_rs_cont
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) : Continuous (Integration.L2.Tensor.FiberNormProduct.fiberLpFun g r s S) :=
  general_fiber_rs_cont g r s S

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] in
private theorem fiber_rs_nonneg
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (x : M) : 0 ≤ Integration.L2.Tensor.FiberNormProduct.fiberLpFun g r s S x :=
  general_fiber_rs_nonneg g r s S x

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] in
private theorem fiber_rs_lp2
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) :
    lpNorm (Integration.L2.Tensor.FiberNormProduct.fiberLpFun g r s S) 2
        (riemannianVolumeMeasure (I := I) (M := M) g) = ‖S‖ :=
  general_fiber_rs_lp2 g r s S

omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem rsFiber_slotExtend
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (q : ℝ≥0∞) :
    lpNorm (Integration.L2.Tensor.FiberNormProduct.fiberLpFun g (r + 1) (s + 1)
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s S)) q
        (riemannianVolumeMeasure (I := I) (M := M) g) =
      Real.sqrt (Module.finrank ℝ E) *
        lpNorm (Integration.L2.Tensor.FiberNormProduct.fiberLpFun g r s S) q
          (riemannianVolumeMeasure (I := I) (M := M) g) :=
  general_rsFiber_slotExtend g r s S q

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem rsFiber3_le_6
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : SmoothCcTensor g r s,
      lpNorm (Integration.L2.Tensor.FiberNormProduct.fiberLpFun g r s S) 3
          (riemannianVolumeMeasure (I := I) (M := M) g) ≤
        C * lpNorm (Integration.L2.Tensor.FiberNormProduct.fiberLpFun g r s S) 6
          (riemannianVolumeMeasure (I := I) (M := M) g) :=
  general_rsFiber3_le_6 g r s

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem rs_l6_l3_l2
    (g : SmoothRiemannianMetric I M) (p r c : ℕ)
    (Φ : SmoothCcTensor g r c) (W : SmoothCcTensor g p r) :
    ‖DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W‖ ≤
      lpNorm (Integration.L2.Tensor.FiberNormProduct.fiberLpFun g r c Φ) 6
          (riemannianVolumeMeasure (I := I) (M := M) g) *
        lpNorm (Integration.L2.Tensor.FiberNormProduct.fiberLpFun g p r W) 3
          (riemannianVolumeMeasure (I := I) (M := M) g) :=
  general_rs_l6_l3_l2 g p r c Φ W

omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem operator_field_composition_h1_bound_of_embedding_bounds
    (g : SmoothRiemannianMetric I M) (p r c : ℕ)
    (Cpt CΦ CG : ℝ) (hCpt : 0 ≤ Cpt) (hCΦ : 0 ≤ CΦ) (hCG : 0 ≤ CG)
    (hpt : ∀ (W : SmoothCcTensor g p r) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g p r x
          (W.toSection x) ≤
        Cpt ^ 2 * (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p r j W‖ ^ 2))
    (hΦ6 : ∀ S : SmoothCcTensorH1 g r c,
      lpNorm (Integration.L2.Tensor.FiberNormProduct.fiberLpFun g r c S.toCcTensor) 6
          (riemannianVolumeMeasure (I := I) (M := M) g) ≤ CΦ * ‖S‖)
    (hG3 : ∀ S : SmoothCcTensorH1 g p (r + 1),
      lpNorm (Integration.L2.Tensor.FiberNormProduct.fiberLpFun g p (r + 1) S.toCcTensor) 3
          (riemannianVolumeMeasure (I := I) (M := M) g) ≤ CG * ‖S‖) :
    ∀ (Φ : SmoothCcTensor g r c) (W : SmoothCcTensor g p r) (A B : ℝ),
      0 ≤ A → 0 ≤ B →
      (∑ j ∈ Finset.range 2,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r c j Φ‖ ^ 2) ≤ A ^ 2 →
      (∑ j ∈ Finset.range 3,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p r j W‖ ^ 2) ≤ B ^ 2 →
      ‖(⟨DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W⟩ :
          SmoothCcTensorH1 g p c)‖ ≤
        (Cpt + (Cpt + Real.sqrt (Module.finrank ℝ E) * CΦ * CG)) * A * B := by
  classical
  let sd : ℝ := Real.sqrt (Module.finrank ℝ E)
  let Ks : ℝ := sd * CΦ * CG
  let K : ℝ := Cpt + (Cpt + Ks)
  intro Φ W A B hA hB hΦjet hWjet
  let G : SmoothCcTensor g p (r + 1) :=
    DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g p r W
  let Y : SmoothCcTensor g p c :=
    DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W
  have hΦsq :
      ‖Φ‖ ^ 2 + ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r c Φ‖ ^ 2 ≤ A ^ 2 := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero, DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_succ, Nat.zero_add, Nat.add_zero] using hΦjet
  have hΦ0 : ‖Φ‖ ≤ A := by
    nlinarith only [hΦsq, hA, sq_nonneg ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r c Φ‖,
      norm_nonneg Φ]
  have hΦ1 : ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r c Φ‖ ≤ A := by
    nlinarith only [hΦsq, hA, sq_nonneg ‖Φ‖,
      norm_nonneg (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r c Φ)]
  have hΦH1 : ‖(⟨Φ⟩ : SmoothCcTensorH1 g r c)‖ ≤ A := by
    have hsq : ‖(⟨Φ⟩ : SmoothCcTensorH1 g r c)‖ ^ 2 ≤ A ^ 2 := by
      rw [h1_norm_sq_jet (I := I) (M := M) g r c Φ]
      exact hΦsq
    nlinarith only [hsq, hA, norm_nonneg (⟨Φ⟩ : SmoothCcTensorH1 g r c)]
  have hWsup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g p r x
          (W.toSection x) ≤ (Cpt * B) ^ 2 := by
    intro x
    calc
      _ ≤ Cpt ^ 2 * (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p r j W‖ ^ 2) := hpt W x
      _ ≤ Cpt ^ 2 * B ^ 2 :=
        mul_le_mul_of_nonneg_left hWjet (sq_nonneg Cpt)
      _ = (Cpt * B) ^ 2 := by ring
  have hGsq :
      ‖G‖ ^ 2 + ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g p (r + 1) G‖ ^ 2 ≤ B ^ 2 := by
    calc
      _ ≤ ∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p r j W‖ ^ 2 := by
        dsimp [G]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero, DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_succ, Nat.add_zero]
        nlinarith only [sq_nonneg ‖W‖]
      _ ≤ B ^ 2 := hWjet
  have hGH1 : ‖(⟨G⟩ : SmoothCcTensorH1 g p (r + 1))‖ ≤ B := by
    have hsq : ‖(⟨G⟩ : SmoothCcTensorH1 g p (r + 1))‖ ^ 2 ≤ B ^ 2 := by
      rw [h1_norm_sq_jet (I := I) (M := M) g p (r + 1) G]
      exact hGsq
    nlinarith only [hsq, hB, norm_nonneg (⟨G⟩ : SmoothCcTensorH1 g p (r + 1))]
  have hΦ6' :
      lpNorm (Integration.L2.Tensor.FiberNormProduct.fiberLpFun g r c Φ) 6
          (riemannianVolumeMeasure (I := I) (M := M) g) ≤ CΦ * A := by
    calc
      _ ≤ CΦ * ‖(⟨Φ⟩ : SmoothCcTensorH1 g r c)‖ := by
        simpa only [fiberLpFun_eq_general] using
          hΦ6 (⟨Φ⟩ : SmoothCcTensorH1 g r c)
      _ ≤ CΦ * A := mul_le_mul_of_nonneg_left hΦH1 hCΦ
  have hG3' :
      lpNorm (Integration.L2.Tensor.FiberNormProduct.fiberLpFun g p (r + 1) G) 3
          (riemannianVolumeMeasure (I := I) (M := M) g) ≤ CG * B := by
    calc
      _ ≤ CG * ‖(⟨G⟩ : SmoothCcTensorH1 g p (r + 1))‖ := by
        simpa only [fiberLpFun_eq_general] using
          hG3 (⟨G⟩ : SmoothCcTensorH1 g p (r + 1))
      _ ≤ CG * B := mul_le_mul_of_nonneg_left hGH1 hCG
  have hslot6 :
      lpNorm (Integration.L2.Tensor.FiberNormProduct.fiberLpFun g (r + 1) (c + 1)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r c Φ)) 6
          (riemannianVolumeMeasure (I := I) (M := M) g) ≤
        sd * (CΦ * A) := by
    rw [rsFiber_slotExtend (I := I) (M := M) g r c Φ 6]
    exact mul_le_mul_of_nonneg_left hΦ6' (Real.sqrt_nonneg _)
  have hY0 : ‖Y‖ ≤ Cpt * A * B := by
    have h0 := operatorFieldCompose_l2_le_of_pointwise_fiberNormSq_bound_right
      (I := I) (M := M) g p r c Φ W
      (Cpt * B) (mul_nonneg hCpt hB) hWsup
    dsimp [Y]
    calc
      _ ≤ ‖Φ‖ * (Cpt * B) := h0
      _ ≤ A * (Cpt * B) :=
        mul_le_mul_of_nonneg_right hΦ0 (mul_nonneg hCpt hB)
      _ = Cpt * A * B := by ring
  have hcross :
      ‖DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r (c + 1)
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r c Φ) W‖ ≤ Cpt * A * B := by
    have hc := operatorFieldCompose_l2_le_of_pointwise_fiberNormSq_bound_right
      (I := I) (M := M) g p r (c + 1)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r c Φ) W
      (Cpt * B) (mul_nonneg hCpt hB) hWsup
    calc
      _ ≤ ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r c Φ‖ * (Cpt * B) := hc
      _ ≤ A * (Cpt * B) :=
        mul_le_mul_of_nonneg_right hΦ1 (mul_nonneg hCpt hB)
      _ = Cpt * A * B := by ring
  have hslot :
      ‖DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p (r + 1) (c + 1)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r c Φ) G‖ ≤ Ks * A * B := by
    have hp := rs_l6_l3_l2 (I := I) (M := M) g p (r + 1) (c + 1)
      (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r c Φ) G
    calc
      _ ≤ lpNorm (Integration.L2.Tensor.FiberNormProduct.fiberLpFun g (r + 1) (c + 1)
              (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r c Φ)) 6
              (riemannianVolumeMeasure (I := I) (M := M) g) *
            lpNorm (Integration.L2.Tensor.FiberNormProduct.fiberLpFun g p (r + 1) G) 3
              (riemannianVolumeMeasure (I := I) (M := M) g) := hp
      _ ≤ (sd * (CΦ * A)) * (CG * B) :=
        mul_le_mul hslot6 hG3' lpNorm_nonneg
          (mul_nonneg (Real.sqrt_nonneg _)
            (mul_nonneg hCΦ hA))
      _ = Ks * A * B := by dsimp [Ks, sd]; ring
  have hY1 :
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g p c Y‖ ≤
        (Cpt + Ks) * A * B := by
    rw [show DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g p c Y =
        DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r (c + 1)
            (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r c Φ) W +
          DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p (r + 1) (c + 1)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r c Φ) G by
      dsimp [Y, G]
      exact DifferentialGeometry.Geometry.Connection.OperatorField.covGrad_operatorFieldComposition_eq (I := I) (M := M) g p r c Φ W]
    calc
      _ ≤ ‖DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r (c + 1)
              (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r c Φ) W‖ +
            ‖DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p (r + 1) (c + 1)
              (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r c Φ) G‖ := norm_add_le _ _
      _ ≤ Cpt * A * B + Ks * A * B := add_le_add hcross hslot
      _ = (Cpt + Ks) * A * B := by ring
  have hYH1 : ‖(⟨Y⟩ : SmoothCcTensorH1 g p c)‖ ≤ ‖Y‖ +
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g p c Y‖ := by
    have hsq : ‖(⟨Y⟩ : SmoothCcTensorH1 g p c)‖ ^ 2 =
        ‖Y‖ ^ 2 + ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g p c Y‖ ^ 2 :=
      h1_norm_sq_jet (I := I) (M := M) g p c Y
    have hprod : 0 ≤ ‖Y‖ * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g p c Y‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    refine le_of_sq_le_sq ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [hsq]
    nlinarith only [hprod]
  change ‖(⟨Y⟩ : SmoothCcTensorH1 g p c)‖ ≤ _
  calc
    _ ≤ ‖Y‖ + ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g p c Y‖ := hYH1
    _ ≤ Cpt * A * B + (Cpt + Ks) * A * B := add_le_add hY0 hY1
    _ = K * A * B := by dsimp [K, Ks, sd]; ring

omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem operator_field_composition_h2_bound_of_embedding_bounds
    (g : SmoothRiemannianMetric I M) (p r c : ℕ)
    (Cpt CG CW : ℝ) (hCpt : 0 ≤ Cpt) (hCG : 0 ≤ CG) (hCW : 0 ≤ CW)
    (hpt : ∀ (Φ : SmoothCcTensor g r c) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g r c x
          (Φ.toSection x) ≤
        Cpt ^ 2 * (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r c j Φ‖ ^ 2))
    (hG6 : ∀ S : SmoothCcTensorH1 g r (c + 1),
      lpNorm (Integration.L2.Tensor.FiberNormProduct.fiberLpFun g r (c + 1) S.toCcTensor) 6
          (riemannianVolumeMeasure (I := I) (M := M) g) ≤ CG * ‖S‖)
    (hW3 : ∀ S : SmoothCcTensorH1 g p r,
      lpNorm (Integration.L2.Tensor.FiberNormProduct.fiberLpFun g p r S.toCcTensor) 3
          (riemannianVolumeMeasure (I := I) (M := M) g) ≤ CW * ‖S‖) :
    ∀ (Φ : SmoothCcTensor g r c) (W : SmoothCcTensor g p r) (A B : ℝ),
      0 ≤ A → 0 ≤ B →
      (∑ j ∈ Finset.range 3,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r c j Φ‖ ^ 2) ≤ A ^ 2 →
      (∑ j ∈ Finset.range 2,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p r j W‖ ^ 2) ≤ B ^ 2 →
      ‖(⟨DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W⟩ :
          SmoothCcTensorH1 g p c)‖ ≤
        (Cpt + (CG * CW + Real.sqrt (Module.finrank ℝ E) * Cpt)) * A * B := by
  classical
  let sd : ℝ := Real.sqrt (Module.finrank ℝ E)
  let Kcross : ℝ := CG * CW
  let Kslot : ℝ := sd * Cpt
  intro Φ W A B hA hB hΦjet hWjet
  let GΦ : SmoothCcTensor g r (c + 1) :=
    DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r c Φ
  let GW : SmoothCcTensor g p (r + 1) :=
    DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g p r W
  let Y : SmoothCcTensor g p c :=
    DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W
  have hΦsup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g r c x
          (Φ.toSection x) ≤ (Cpt * A) ^ 2 := by
    intro x
    calc
      _ ≤ Cpt ^ 2 * (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r c j Φ‖ ^ 2) := hpt Φ x
      _ ≤ Cpt ^ 2 * A ^ 2 :=
        mul_le_mul_of_nonneg_left hΦjet (sq_nonneg Cpt)
      _ = (Cpt * A) ^ 2 := by ring
  have hW0 : ‖W‖ ≤ B := by
    have h0 : ‖W‖ ^ 2 ≤ B ^ 2 := by
      calc
        _ ≤ ∑ j ∈ Finset.range 2,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p r j W‖ ^ 2 := by
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
            DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero, DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_succ]
          exact le_add_of_nonneg_right (sq_nonneg _)
        _ ≤ B ^ 2 := hWjet
    nlinarith only [h0, hB, norm_nonneg W]
  have hGW0 : ‖GW‖ ≤ B := by
    have h0 : ‖GW‖ ^ 2 ≤ B ^ 2 := by
      calc
        _ ≤ ∑ j ∈ Finset.range 2,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p r j W‖ ^ 2 := by
          dsimp only [GW]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
            DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero, DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_succ]
          exact le_add_of_nonneg_left (sq_nonneg _)
        _ ≤ B ^ 2 := hWjet
    nlinarith only [h0, hB, norm_nonneg GW]
  have hGΦsq :
      ‖GΦ‖ ^ 2 + ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r (c + 1) GΦ‖ ^ 2 ≤
        A ^ 2 := by
    calc
      _ ≤ ∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r c j Φ‖ ^ 2 := by
        dsimp only [GΦ]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero, DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_succ, Nat.add_zero]
        nlinarith only [sq_nonneg ‖Φ‖]
      _ ≤ A ^ 2 := hΦjet
  have hGΦH1 : ‖(⟨GΦ⟩ : SmoothCcTensorH1 g r (c + 1))‖ ≤ A := by
    have hsq : ‖(⟨GΦ⟩ : SmoothCcTensorH1 g r (c + 1))‖ ^ 2 ≤ A ^ 2 := by
      rw [h1_norm_sq_jet (I := I) (M := M) g r (c + 1) GΦ]
      exact hGΦsq
    nlinarith only [hsq, hA, norm_nonneg (⟨GΦ⟩ : SmoothCcTensorH1 g r (c + 1))]
  have hWsq :
      ‖W‖ ^ 2 + ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g p r W‖ ^ 2 ≤ B ^ 2 := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero, DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_succ, Nat.zero_add, Nat.add_zero] using hWjet
  have hWH1 : ‖(⟨W⟩ : SmoothCcTensorH1 g p r)‖ ≤ B := by
    have hsq : ‖(⟨W⟩ : SmoothCcTensorH1 g p r)‖ ^ 2 ≤ B ^ 2 := by
      rw [h1_norm_sq_jet (I := I) (M := M) g p r W]
      exact hWsq
    nlinarith only [hsq, hB, norm_nonneg (⟨W⟩ : SmoothCcTensorH1 g p r)]
  have hGΦ6' :
      lpNorm (Integration.L2.Tensor.FiberNormProduct.fiberLpFun g r (c + 1) GΦ) 6
          (riemannianVolumeMeasure (I := I) (M := M) g) ≤ CG * A := by
    calc
      _ ≤ CG * ‖(⟨GΦ⟩ : SmoothCcTensorH1 g r (c + 1))‖ := by
        simpa only [fiberLpFun_eq_general] using
          hG6 (⟨GΦ⟩ : SmoothCcTensorH1 g r (c + 1))
      _ ≤ CG * A := mul_le_mul_of_nonneg_left hGΦH1 hCG
  have hW3' :
      lpNorm (Integration.L2.Tensor.FiberNormProduct.fiberLpFun g p r W) 3
          (riemannianVolumeMeasure (I := I) (M := M) g) ≤ CW * B := by
    calc
      _ ≤ CW * ‖(⟨W⟩ : SmoothCcTensorH1 g p r)‖ := by
        simpa only [fiberLpFun_eq_general] using
          hW3 (⟨W⟩ : SmoothCcTensorH1 g p r)
      _ ≤ CW * B := mul_le_mul_of_nonneg_left hWH1 hCW
  have hslotSup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g (r + 1) (c + 1) x
          ((DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r c Φ).toSection x) ≤
        (sd * (Cpt * A)) ^ 2 := by
    intro x
    rw [riemannianFiberNormSq_slotExtend_eq (I := I) (M := M) g r c Φ x]
    have hfr : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
    calc
      (Module.finrank ℝ E : ℝ) *
          riemannianFiberNormSq (I := I) (M := M) g r c x
            (Φ.toSection x)
          ≤ (Module.finrank ℝ E : ℝ) * (Cpt * A) ^ 2 :=
        mul_le_mul_of_nonneg_left (hΦsup x) hfr
      _ = (sd * (Cpt * A)) ^ 2 := by
        rw [show (Module.finrank ℝ E : ℝ) = sd ^ 2 by
          symm
          simp only [sd, Real.sq_sqrt hfr]]
        ring
  have hY0 : ‖Y‖ ≤ Cpt * A * B := by
    have h0 := operatorFieldCompose_l2_le_of_pointwise_fiberNormSq_bound_left
      (I := I) (M := M) g p r c Φ W
      (Cpt * A) (mul_nonneg hCpt hA) hΦsup
    dsimp only [Y]
    calc
      _ ≤ (Cpt * A) * ‖W‖ := h0
      _ ≤ (Cpt * A) * B :=
        mul_le_mul_of_nonneg_left hW0 (mul_nonneg hCpt hA)
      _ = Cpt * A * B := by ring
  have hcross :
      ‖DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r (c + 1) GΦ W‖ ≤
        Kcross * A * B := by
    have hp := rs_l6_l3_l2 (I := I) (M := M) g p r (c + 1) GΦ W
    calc
      _ ≤ lpNorm (Integration.L2.Tensor.FiberNormProduct.fiberLpFun g r (c + 1) GΦ) 6
            (riemannianVolumeMeasure (I := I) (M := M) g) *
          lpNorm (Integration.L2.Tensor.FiberNormProduct.fiberLpFun g p r W) 3
            (riemannianVolumeMeasure (I := I) (M := M) g) := hp
      _ ≤ (CG * A) * (CW * B) :=
        mul_le_mul hGΦ6' hW3' lpNorm_nonneg (mul_nonneg hCG hA)
      _ = Kcross * A * B := by dsimp only [Kcross]; ring
  have hslot :
      ‖DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p (r + 1) (c + 1)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r c Φ) GW‖ ≤
        Kslot * A * B := by
    have hs := operatorFieldCompose_l2_le_of_pointwise_fiberNormSq_bound_left
      (I := I) (M := M) g p (r + 1) (c + 1)
      (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r c Φ) GW
      (sd * (Cpt * A))
      (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hCpt hA)) hslotSup
    calc
      _ ≤ (sd * (Cpt * A)) * ‖GW‖ := hs
      _ ≤ (sd * (Cpt * A)) * B :=
        mul_le_mul_of_nonneg_left hGW0
          (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hCpt hA))
      _ = Kslot * A * B := by dsimp only [Kslot, sd]; ring
  have hY1 :
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g p c Y‖ ≤
        (Kcross + Kslot) * A * B := by
    rw [show DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g p c Y =
        DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r (c + 1) GΦ W +
          DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p (r + 1) (c + 1)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r c Φ) GW by
      dsimp only [Y, GΦ, GW]
      exact DifferentialGeometry.Geometry.Connection.OperatorField.covGrad_operatorFieldComposition_eq (I := I) (M := M) g p r c Φ W]
    calc
      _ ≤ ‖DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r (c + 1) GΦ W‖ +
          ‖DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p (r + 1) (c + 1)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r c Φ) GW‖ := norm_add_le _ _
      _ ≤ Kcross * A * B + Kslot * A * B := add_le_add hcross hslot
      _ = (Kcross + Kslot) * A * B := by ring
  have hYH1 : ‖(⟨Y⟩ : SmoothCcTensorH1 g p c)‖ ≤
      ‖Y‖ + ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g p c Y‖ := by
    have hsq : ‖(⟨Y⟩ : SmoothCcTensorH1 g p c)‖ ^ 2 =
        ‖Y‖ ^ 2 + ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g p c Y‖ ^ 2 :=
      h1_norm_sq_jet (I := I) (M := M) g p c Y
    refine le_of_sq_le_sq ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [hsq]
    nlinarith only [mul_nonneg (norm_nonneg Y)
      (norm_nonneg (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g p c Y))]
  change ‖(⟨Y⟩ : SmoothCcTensorH1 g p c)‖ ≤ _
  calc
    _ ≤ ‖Y‖ + ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g p c Y‖ := hYH1
    _ ≤ Cpt * A * B + (Kcross + Kslot) * A * B := add_le_add hY0 hY1
    _ = (Cpt + (CG * CW + Real.sqrt (Module.finrank ℝ E) * Cpt)) * A * B := by
      dsimp only [Kcross, Kslot, sd]
      ring

theorem operator_field_composition_h2_h2_to_h2_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (p r c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g r c) (W : SmoothCcTensor g p r) (A B : ℝ),
        0 ≤ A → 0 ≤ B →
        (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r c j Φ‖ ^ 2) ≤ A ^ 2 →
        (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p r j W‖ ^ 2) ≤ B ^ 2 →
        (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p c j
            (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W)‖ ^ 2) ≤
          (C * A * B) ^ 2 := by
  classical
  obtain ⟨CΦ, hCΦ, hΦpt⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
      (I := I) (M := M) g r c
  obtain ⟨CW, hCW, hWpt⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
      (I := I) (M := M) g p r
  let G : ℕ → ℝ := fun i =>
    (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
      (I := I) (M := M) g r p c r i).choose
  have hG : ∀ i, 0 ≤ G i := fun i =>
    (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
      (I := I) (M := M) g r p c r i).choose_spec.1
  let K : ℝ := ∑ i ∈ Finset.range 3,
    diagonalGridGrowthFactor (E := E) i * G i * (CW ^ 2 + CΦ ^ 2)
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg
        (mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i) (hG i))
        (add_nonneg (sq_nonneg CW) (sq_nonneg CΦ))
  let C : ℝ := Real.sqrt K
  refine ⟨C, Real.sqrt_nonneg _, ?_⟩
  intro Φ W A B hA hB hΦ hW
  have hrange : Finset.range (Module.finrank ℝ E / 2 + 2) =
      Finset.range 3 := by
    rw [hDim]
  have hΦsup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g r c x
          (Φ.toSection x) ≤ (CΦ * A) ^ 2 := by
    intro x
    calc
      _ ≤ CΦ ^ 2 * (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r c j Φ‖ ^ 2) := by
        simpa only [hrange] using hΦpt Φ x
      _ ≤ CΦ ^ 2 * A ^ 2 :=
        mul_le_mul_of_nonneg_left hΦ (sq_nonneg CΦ)
      _ = (CΦ * A) ^ 2 := by ring
  have hWsup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g p r x
          (W.toSection x) ≤ (CW * B) ^ 2 := by
    intro x
    calc
      _ ≤ CW ^ 2 * (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p r j W‖ ^ 2) := by
        simpa only [hrange] using hWpt W x
      _ ≤ CW ^ 2 * B ^ 2 :=
        mul_le_mul_of_nonneg_left hW (sq_nonneg CW)
      _ = (CW * B) ^ 2 := by ring
  have hterm : ∀ i : ℕ, i < 3 →
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p c i
          (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W)‖ ^ 2 ≤
        diagonalGridGrowthFactor (E := E) i * G i * (CW ^ 2 + CΦ ^ 2) *
          A ^ 2 * B ^ 2 := by
    intro i hi
    let grid : M → ℝ := fun x =>
      ∑ n ∈ Finset.range (i + 1),
        riemannianFiberNormSq (I := I) (M := M) g r (c + n) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r c n Φ).toSection x) *
          ∑ l ∈ Finset.range (i + 1 - n),
            riemannianFiberNormSq (I := I) (M := M) g p (r + l) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p r l W).toSection x)
    obtain ⟨hgridInt, hgridBound⟩ :=
      (exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
        (I := I) (M := M) g r p c r i).choose_spec.2
        Φ W (CΦ * A) (CW * B) (mul_nonneg hCΦ hA)
          (mul_nonneg hCW hB) hΦsup hWsup
    have hgridInt' : Integrable grid
        (riemannianVolumeMeasure (I := I) (M := M) g) := by
      simpa only [grid] using hgridInt
    have hgridBound' :
        (∫ x, grid x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
          G i * ((CW * B) ^ 2 *
              (∑ n ∈ Finset.range (i + 1),
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r c n Φ‖ ^ 2) +
            (CΦ * A) ^ 2 *
              (∑ l ∈ Finset.range (i + 1),
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p r l W‖ ^ 2)) := by
      simpa only [grid, G] using hgridBound
    have hΦwin : (∑ n ∈ Finset.range (i + 1),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r c n Φ‖ ^ 2) ≤ A ^ 2 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega)) ?_).trans hΦ
      intro n _ _
      exact sq_nonneg _
    have hWwin : (∑ l ∈ Finset.range (i + 1),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p r l W‖ ^ 2) ≤ B ^ 2 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega)) ?_).trans hW
      intro l _ _
      exact sq_nonneg _
    have hgridFinal :
        (∫ x, grid x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
          G i * (CW ^ 2 + CΦ ^ 2) * A ^ 2 * B ^ 2 := by
      calc
        _ ≤ G i * ((CW * B) ^ 2 *
              (∑ n ∈ Finset.range (i + 1),
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r c n Φ‖ ^ 2) +
            (CΦ * A) ^ 2 *
              (∑ l ∈ Finset.range (i + 1),
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p r l W‖ ^ 2)) := hgridBound'
        _ ≤ G i * ((CW * B) ^ 2 * A ^ 2 +
            (CΦ * A) ^ 2 * B ^ 2) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (hG i)
          · exact mul_le_mul_of_nonneg_left hΦwin (sq_nonneg (CW * B))
          · exact mul_le_mul_of_nonneg_left hWwin (sq_nonneg (CΦ * A))
        _ = G i * (CW ^ 2 + CΦ ^ 2) * A ^ 2 * B ^ 2 := by ring
    have key := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
      (I := I) (M := M) g p (c + i)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p c i
        (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W))
      (fun x => diagonalGridGrowthFactor (E := E) i * grid x)
      (hgridInt'.const_mul (diagonalGridGrowthFactor (E := E) i))
      (fun x => by
        simpa only [grid] using
          (riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
            (I := I) (M := M) g i p r c Φ W x))
    calc
      _ ≤ ∫ x, diagonalGridGrowthFactor (E := E) i * grid x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := key
      _ = diagonalGridGrowthFactor (E := E) i *
          ∫ x, grid x ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
        rw [MeasureTheory.integral_const_mul]
      _ ≤ diagonalGridGrowthFactor (E := E) i *
          (G i * (CW ^ 2 + CΦ ^ 2) * A ^ 2 * B ^ 2) :=
        mul_le_mul_of_nonneg_left hgridFinal
          (operatorFieldApplicationGdiag_nonneg (E := E) i)
      _ = diagonalGridGrowthFactor (E := E) i * G i * (CW ^ 2 + CΦ ^ 2) *
          A ^ 2 * B ^ 2 := by ring
  calc
    (∑ i ∈ Finset.range 3,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p c i
          (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W)‖ ^ 2)
        ≤ ∑ i ∈ Finset.range 3,
          (diagonalGridGrowthFactor (E := E) i * G i * (CW ^ 2 + CΦ ^ 2) *
            A ^ 2 * B ^ 2) :=
      Finset.sum_le_sum fun i hi => hterm i (Finset.mem_range.mp hi)
    _ = K * A ^ 2 * B ^ 2 := by
      dsimp only [K]
      rw [Finset.sum_mul, Finset.sum_mul]
    _ = (C * A * B) ^ 2 := by
      rw [mul_pow, mul_pow, show C ^ 2 = K by
        simp only [C, Real.sq_sqrt hK]]

end DifferentialGeometry.Analysis.Spectral

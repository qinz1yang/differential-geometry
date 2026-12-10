module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Garding.AllOrder
public import DifferentialGeometry.Analysis.Sobolev.Tensor.PartitionOfUnity.WeightedNorm
public import DifferentialGeometry.Analysis.Sobolev.Tensor.PartitionOfUnity.WeightedSobolevNorm
public import DifferentialGeometry.Analysis.Sobolev.HebeyBlock.NablaTensor.NablaTensorFormula
public import Mathlib.Analysis.Normed.Operator.Extend
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.CompactResolvent
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Basic.FractionalPower
public import DifferentialGeometry.Analysis.Sobolev.Embedding.CovariantDerivative.OrderReduction

@[expose] public section

section


namespace DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Equivalence

open _root_.Bundle
open scoped _root_.Manifold ContDiff
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem fibrewise_gram_twist_estimate
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ T : SmoothCcTensor g r s,
        c * (tensorPouSobolevNorm (I := I) (M := M) g 0 T).toReal ≤
            (tensorPouSobolevHsNorm (I := I) (M := M) g 0 T).toReal ∧
          (tensorPouSobolevHsNorm (I := I) (M := M) g 0 T).toReal ≤
            C * (tensorPouSobolevNorm (I := I) (M := M) g 0 T).toReal := by
  refine ⟨1, 1, by norm_num, le_refl 1, fun T => ?_⟩
  have hEq :
      tensorPouSobolevHsNorm (I := I) (M := M) g 0 T =
        tensorPouSobolevNorm (I := I) (M := M) g 0 T := by
    rw [tensorPouSobolevHsNorm_eq, tensorPouSobolevNorm_eq]
    congr 1
    refine tsum_congr (fun α => ?_)
    refine Finset.sum_congr rfl (fun IJ _ => ?_)
    refine Finset.sum_congr rfl (fun j hj => ?_)
    simp only [Finset.mem_range, Nat.mul_zero, Nat.zero_add] at hj
    interval_cases j
    rw [Finset.univ_unique, Finset.sum_singleton]
    refine MeasureTheory.lintegral_congr (fun y => ?_)
    congr 2
    rw [iteratedFDeriv_zero_apply, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    rfl
  rw [hEq]
  refine ⟨?_, ?_⟩
  · simp
  · simp

end DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Equivalence

end

section

namespace DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Equivalence

open _root_.Bundle
open scoped _root_.Manifold ContDiff
open DifferentialGeometry.Analysis.Sobolev.HebeyBlock
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem tensorPouSobolevHsNorm_equiv_tensorPouSobolevNorm
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (r s k : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ T : SmoothCcTensor g r s,
        c * (Sobolev.Tensor.tensorPouSobolevNorm (I := I) (M := M) g k T).toReal ≤
            (Sobolev.Tensor.tensorPouSobolevHsNorm (I := I) (M := M) g k T).toReal ∧
          (Sobolev.Tensor.tensorPouSobolevHsNorm (I := I) (M := M) g k T).toReal ≤
            C * (Sobolev.Tensor.tensorPouSobolevNorm (I := I) (M := M) g k T).toReal := by
  match k with
  | 0 =>
    exact fibrewise_gram_twist_estimate (I := I) (M := M) g r s
  | k' + 1 =>
    obtain ⟨Cfwd, hCfwd_nn, hCfwd_bound⟩ :=
      exists_tensorPouSobolevHsNorm_le_mul_tensorPouSobolevNorm (I := I) (M := M) g r s (k' + 1)
    obtain ⟨Crev, hCrev_nn, hCrev_bound⟩ :=
      uniform_chart_bounds_from_compactness (I := I) (M := M) g r s (k' + 1)
    set Mc : ℝ := max 1 Crev with hMc_def
    have hMc_ge_one : (1 : ℝ) ≤ Mc := le_max_left _ _
    have hMc_pos : (0 : ℝ) < Mc := lt_of_lt_of_le one_pos hMc_ge_one
    have hCrev_le_Mc : Crev ≤ Mc := le_max_right _ _
    set c : ℝ := 1 / Mc with hc_def
    set C : ℝ := max Cfwd Mc with hC_def
    have hc_pos : (0 : ℝ) < c := by
      rw [hc_def]; exact one_div_pos.mpr hMc_pos
    have hc_le_one : c ≤ 1 := by
      rw [hc_def]; exact (div_le_one hMc_pos).mpr hMc_ge_one
    have hMc_le_C : Mc ≤ C := le_max_right _ _
    have hc_le_C : c ≤ C := le_trans hc_le_one (le_trans hMc_ge_one hMc_le_C)
    refine ⟨c, C, hc_pos, hc_le_C, ?_⟩
    intro T
    set P : ℝ := (Sobolev.Tensor.tensorPouSobolevNorm (I := I) (M := M) g (k' + 1) T).toReal
      with hP_def
    set Hs : ℝ := (Sobolev.Tensor.tensorPouSobolevHsNorm (I := I) (M := M) g (k' + 1) T).toReal
      with hHs_def
    have hP_nn : 0 ≤ P := by rw [hP_def]; exact ENNReal.toReal_nonneg
    have hHs_nn : 0 ≤ Hs := by rw [hHs_def]; exact ENNReal.toReal_nonneg
    have hfwd : Hs ≤ Cfwd * P := hCfwd_bound T
    have hrev : P ≤ Crev * Hs := hCrev_bound T
    have hP_le_Mc_Hs : P ≤ Mc * Hs := by
      calc P ≤ Crev * Hs := hrev
        _ ≤ Mc * Hs := mul_le_mul_of_nonneg_right hCrev_le_Mc hHs_nn
    have hc_P_le_Hs : c * P ≤ Hs := by
      rw [hc_def]
      have h_div_mul : (1 / Mc) * P ≤ (1 / Mc) * (Mc * Hs) :=
        mul_le_mul_of_nonneg_left hP_le_Mc_Hs
          (le_of_lt (one_div_pos.mpr hMc_pos))
      have h_simp : (1 / Mc) * (Mc * Hs) = Hs := by
        rw [← mul_assoc]
        rw [one_div_mul_cancel (ne_of_gt hMc_pos)]
        rw [one_mul]
      rw [h_simp] at h_div_mul
      exact h_div_mul
    have hCfwd_le_C : Cfwd ≤ C := le_max_left _ _
    have hHs_le_C_P : Hs ≤ C * P := by
      calc Hs ≤ Cfwd * P := hfwd
        _ ≤ C * P := mul_le_mul_of_nonneg_right hCfwd_le_C hP_nn
    exact ⟨hc_P_le_Hs, hHs_le_C_P⟩

omit [I.Boundaryless] [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
theorem tensorPouSobolevHsNorm_one_equiv_tensorPouSobolevNorm
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ T : SmoothCcTensor g r s,
        c * (Sobolev.Tensor.tensorPouSobolevNorm (I := I) (M := M) g 1 T).toReal ≤
            (Sobolev.Tensor.tensorPouSobolevHsNorm (I := I) (M := M) g 1 T).toReal ∧
          (Sobolev.Tensor.tensorPouSobolevHsNorm (I := I) (M := M) g 1 T).toReal ≤
            C * (Sobolev.Tensor.tensorPouSobolevNorm (I := I) (M := M) g 1 T).toReal :=
  tensorPouSobolevHsNorm_equiv_tensorPouSobolevNorm (I := I) (M := M) g r s 1

end DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Equivalence

end

section

open DifferentialGeometry.Analysis.Sobolev.HebeyBlock
    DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert
noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Equivalence





open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert
open DifferentialGeometry.Analysis.Sobolev.HebeyBlock

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorPouSobolevHs_order2_equiv_pouSobolev
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ T : SmoothCcTensor g r s,
        c * (tensorPouSobolevNorm (I := I) (M := M) g 2 T).toReal ≤
            (tensorPouSobolevHsNorm (I := I) (M := M) g 2 T).toReal ∧
          (tensorPouSobolevHsNorm (I := I) (M := M) g 2 T).toReal ≤
            C * (tensorPouSobolevNorm (I := I) (M := M) g 2 T).toReal :=
  tensorPouSobolevHsNorm_equiv_tensorPouSobolevNorm
    (I := I) (M := M) g r s 2

def tensorHsOrder2IsometryEquivTensorL2
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    TensorHs (I := I) (M := M) g r s 2 ≃ₗᵢ[ℝ] Integration.L2.Hilbert.TensorL2 r s g :=
  (Basic.tensorHsEquivOfFractionalPower (I := I) (M := M)
      (g := g) (r := r) (s := s) 2 0).trans
    (tensorHsZeroEquivL2 (I := I) (M := M)
      (DifferentialGeometry.Analysis.Spectral.tensorResolventL2_isCompactOperator
        (I := I) (M := M) g r s))

def Order2NormEquivOnSmooth
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Nspec : SmoothCcTensor g r s → ℝ) (C₁ C₂ : ℝ) : Prop :=
  (∀ T : SmoothCcTensor g r s,
      Nspec T ≤ C₁ * (tensorPouSobolevHsNorm (I := I) (M := M) g 2 T).toReal) ∧
    (∀ T : SmoothCcTensor g r s,
      (tensorPouSobolevHsNorm (I := I) (M := M) g 2 T).toReal ≤ C₂ * Nspec T)

noncomputable def smoothCcTensorHs2LinearEquiv
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    SmoothCcTensorHs g r s 2 ≃ₗ[ℝ] SmoothCcTensor g r s where
  toFun := SmoothCcTensorHs.toCcTensor
  invFun := fun T => ⟨T⟩
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl
  map_add' S T := SmoothCcTensorHs.toCcTensor_add S T
  map_smul' c S := SmoothCcTensorHs.toCcTensor_smul c S

omit [NeZero (Module.finrank ℝ E)] in
private lemma smoothCcTensorHs2_norm_eq
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (S : SmoothCcTensorHs g r s 2) :
    ‖S‖ = (tensorPouSobolevHsNorm (I := I) (M := M) g 2 S.toCcTensor).toReal := by
  rcases S with ⟨T⟩
  have h1 := tensorPouSobolevHilbert_norm_eq (I := I) (M := M) g (k := 2) T
  have h2 : ‖((⟨T⟩ : SmoothCcTensorHs g r s 2) :
        TensorPouSobolevHilbert g r s 2)‖ =
      ‖(⟨T⟩ : SmoothCcTensorHs g r s 2)‖ :=
    UniformSpace.Completion.norm_coe (⟨T⟩ : SmoothCcTensorHs g r s 2)
  have h_eq : Sobolev.TensorHilbert.Hilbert.toHs (g := g) (r := r) (s := s) 2 T =
      ((⟨T⟩ : SmoothCcTensorHs g r s 2) :
        TensorPouSobolevHilbert g r s 2) := rfl
  rw [h_eq] at h1
  linarith

noncomputable def tensorPouSobolevHilbertOrder2ContinuousLinearEquivOfNormEquiv
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (e₂ : SmoothCcTensor g r s →ₗ[ℝ] F)
    (he₂_dense : DenseRange e₂)
    (Nspec : SmoothCcTensor g r s → ℝ)
    (he₂_norm : ∀ T : SmoothCcTensor g r s, ‖e₂ T‖ = Nspec T)
    (C₁ C₂ : ℝ)
    (h_equiv : Order2NormEquivOnSmooth (I := I) (M := M) g r s Nspec C₁ C₂) :
    TensorPouSobolevHilbert g r s 2 ≃L[ℝ] F :=
  let f : SmoothCcTensorHs g r s 2 ≃ₗ[ℝ] SmoothCcTensor g r s :=
    smoothCcTensorHs2LinearEquiv (I := I) (M := M) g r s
  let e₁ : SmoothCcTensorHs g r s 2 →ₗ[ℝ] TensorPouSobolevHilbert g r s 2 :=
    (UniformSpace.Completion.toComplL :
      SmoothCcTensorHs g r s 2 →L[ℝ]
        UniformSpace.Completion (SmoothCcTensorHs g r s 2)).toLinearMap
  f.extend e₁ e₂
    (by
      change DenseRange (UniformSpace.Completion.toComplL :
        SmoothCcTensorHs g r s 2 →L[ℝ]
          UniformSpace.Completion (SmoothCcTensorHs g r s 2))
      rw [show (UniformSpace.Completion.toComplL :
          SmoothCcTensorHs g r s 2 →
            UniformSpace.Completion (SmoothCcTensorHs g r s 2)) =
          ((↑) : SmoothCcTensorHs g r s 2 →
            UniformSpace.Completion (SmoothCcTensorHs g r s 2)) from
        UniformSpace.Completion.coe_toComplL]
      exact UniformSpace.Completion.denseRange_coe)
    ⟨C₁, by
      intro S
      have hfS : f S = S.toCcTensor := rfl
      have he₂T : ‖e₂ (f S)‖ = Nspec S.toCcTensor := by
        rw [hfS]; exact he₂_norm S.toCcTensor
      have he₁S : ‖e₁ S‖ = ‖S‖ := by
        change ‖((S : SmoothCcTensorHs g r s 2) :
          UniformSpace.Completion (SmoothCcTensorHs g r s 2))‖ = ‖S‖
        exact UniformSpace.Completion.norm_coe S
      rw [he₂T, he₁S]
      have hS_norm : ‖S‖ =
          (tensorPouSobolevHsNorm (I := I) (M := M) g 2 S.toCcTensor).toReal :=
        smoothCcTensorHs2_norm_eq (I := I) (M := M) g S
      rw [hS_norm]
      exact h_equiv.1 S.toCcTensor⟩
    he₂_dense
    ⟨C₂, by
      intro T
      have hfsymmT : f.symm T = ⟨T⟩ := rfl
      have he₁ST : ‖e₁ (f.symm T)‖ = ‖(⟨T⟩ : SmoothCcTensorHs g r s 2)‖ := by
        rw [hfsymmT]
        change ‖((⟨T⟩ : SmoothCcTensorHs g r s 2) :
          UniformSpace.Completion (SmoothCcTensorHs g r s 2))‖ =
          ‖(⟨T⟩ : SmoothCcTensorHs g r s 2)‖
        exact UniformSpace.Completion.norm_coe
          (⟨T⟩ : SmoothCcTensorHs g r s 2)
      have he₂T : ‖e₂ T‖ = Nspec T := he₂_norm T
      rw [he₁ST, he₂T]
      have hT_norm : ‖(⟨T⟩ : SmoothCcTensorHs g r s 2)‖ =
          (tensorPouSobolevHsNorm (I := I) (M := M) g 2 T).toReal := by
        have := smoothCcTensorHs2_norm_eq (I := I) (M := M) g
          (⟨T⟩ : SmoothCcTensorHs g r s 2)
        simpa using this
      rw [hT_norm]
      exact h_equiv.2 T⟩





end DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Equivalence

end

end


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Equivalence





open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

def order2ConnLapIterateL2Sum (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) : ℝ :=
  ∑ j ∈ Finset.range (2 + 1),
    ‖SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 j T)‖

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem order2IterateNspec_nonneg (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) :
    0 ≤ order2ConnLapIterateL2Sum (I := I) (M := M) g T :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

omit [BoundarylessManifold I M] in
theorem exists_order2IterateNspec_le_tensorPouSobolevHsNorm
    (g : SmoothRiemannianMetric I M) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ T : SmoothCcTensor g 0 2,
        order2ConnLapIterateL2Sum (I := I) (M := M) g T ≤
          C₁ * (tensorPouSobolevHsNorm (I := I) (M := M) g 2 T).toReal := by
  classical
  obtain ⟨Cl2, hCl2_nn, hCl2⟩ :=
    exists_l2Norm_le_toHs_zero (I := I) (M := M) g
  set Cdrop : ℕ → ℝ := fun j =>
    (exists_rawConnLapIter_toHs_le_toHs (I := I) (M := M) g j 0).choose with hCdrop_def
  have hCdrop_nn : ∀ j : ℕ, 0 ≤ Cdrop j := fun j =>
    (exists_rawConnLapIter_toHs_le_toHs (I := I) (M := M) g j 0).choose_spec.1
  have hCdrop_spec : ∀ (j : ℕ) (T : SmoothCcTensor g 0 2),
      ‖TensorHilbert.Hilbert.toHs (g := g) (r := 0) (s := 2) 0
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 j T)‖ ≤
        Cdrop j * ‖TensorHilbert.Hilbert.toHs (g := g) (r := 0) (s := 2) (0 + j) T‖ := fun j T =>
    (exists_rawConnLapIter_toHs_le_toHs (I := I) (M := M) g j 0).choose_spec.2 T
  set Cj : ℕ → ℝ := fun j => Cl2 * Cdrop j with hCj_def
  have hCj_nn : ∀ j : ℕ, 0 ≤ Cj j := fun j => mul_nonneg hCl2_nn (hCdrop_nn j)
  have hterm : ∀ (j : ℕ), j ≤ 2 → ∀ T : SmoothCcTensor g 0 2,
      ‖SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 j T)‖ ≤
        Cj j * (tensorPouSobolevHsNorm (I := I) (M := M) g 2 T).toReal := by
    intro j hj T
    set N2 : ℝ := (tensorPouSobolevHsNorm (I := I) (M := M) g 2 T).toReal with hN2_def
    have hN2_nn : 0 ≤ N2 := ENNReal.toReal_nonneg
    have hstep2 :
        ‖SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 j T)‖ ≤
          Cl2 * ‖TensorHilbert.Hilbert.toHs (g := g) (r := 0) (s := 2) 0
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 j T)‖ :=
      hCl2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 j T)
    have hstep3 :
        ‖TensorHilbert.Hilbert.toHs (g := g) (r := 0) (s := 2) 0
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 j T)‖ ≤
          Cdrop j * ‖TensorHilbert.Hilbert.toHs (g := g) (r := 0) (s := 2) (0 + j) T‖ :=
      hCdrop_spec j T
    have hstep4 :
        ‖TensorHilbert.Hilbert.toHs (g := g) (r := 0) (s := 2) (0 + j) T‖ ≤ N2 := by
      rw [hN2_def, ← tensorPouSobolevHilbert_norm_eq (I := I) (M := M) g 2 T]
      have h0j : (0 + j) ≤ 2 := by omega
      exact DifferentialGeometry.Analysis.Sobolev.toHs_norm_mono_order (I := I) (M := M) (g := g) (r := 0) (s := 2) h0j T
    calc ‖SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 j T)‖
        ≤ Cl2 * ‖TensorHilbert.Hilbert.toHs (g := g) (r := 0) (s := 2) 0
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 j T)‖ := hstep2
      _ ≤ Cl2 * (Cdrop j * ‖TensorHilbert.Hilbert.toHs (g := g) (r := 0) (s := 2) (0 + j) T‖) :=
            mul_le_mul_of_nonneg_left hstep3 hCl2_nn
      _ ≤ Cl2 * (Cdrop j * N2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hstep4 (hCdrop_nn j)) hCl2_nn
      _ = (Cl2 * Cdrop j) * N2 := by ring
      _ = Cj j * N2 := by rw [hCj_def]
  refine ⟨∑ j ∈ Finset.range (2 + 1), Cj j,
    Finset.sum_nonneg (fun j _ => hCj_nn j), fun T => ?_⟩
  set N2 : ℝ := (tensorPouSobolevHsNorm (I := I) (M := M) g 2 T).toReal with hN2_def
  have hN2_nn : 0 ≤ N2 := ENNReal.toReal_nonneg
  calc order2ConnLapIterateL2Sum (I := I) (M := M) g T
      = ∑ j ∈ Finset.range (2 + 1),
          ‖SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 j T)‖ := rfl
    _ ≤ ∑ j ∈ Finset.range (2 + 1), Cj j * N2 := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        exact hterm j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) T
    _ = (∑ j ∈ Finset.range (2 + 1), Cj j) * N2 := by
        rw [Finset.sum_mul]

theorem exists_tensorPouSobolevHsNorm_le_order2IterateNspec
    (g : SmoothRiemannianMetric I M) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ T : SmoothCcTensor g 0 2,
        (tensorPouSobolevHsNorm (I := I) (M := M) g 2 T).toReal ≤
          C₂ * order2ConnLapIterateL2Sum (I := I) (M := M) g T := by
  obtain ⟨C₂, hC₂_nn, hC₂⟩ :=
    DifferentialGeometry.Analysis.Elliptic.exists_tensorPouSobolevHsNorm_k_le_sum_rawConnLapIter
      (I := I) (M := M) g 2 2
  exact ⟨C₂, hC₂_nn, fun T => hC₂ T⟩

theorem exists_Order2NormEquivOnSmooth (g : SmoothRiemannianMetric I M) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      Order2NormEquivOnSmooth (I := I) (M := M) g 0 2
        (order2ConnLapIterateL2Sum (I := I) (M := M) g) C₁ C₂ := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ :=
    exists_order2IterateNspec_le_tensorPouSobolevHsNorm (I := I) (M := M) g
  obtain ⟨C₂, hC₂_nn, hC₂⟩ :=
    exists_tensorPouSobolevHsNorm_le_order2IterateNspec (I := I) (M := M) g
  exact ⟨C₁, C₂, hC₁_nn, hC₂_nn, hC₁, hC₂⟩





end DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Equivalence

end

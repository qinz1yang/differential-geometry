module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.Spectral.SmoothRepresentativeRealization
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Order.Filter.AtTopBot.Finset
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.MeasureTheory.Function.L2Space
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Neighborhoods

@[expose] public section
section

noncomputable section

open Filter
open scoped BigOperators InnerProductSpace Topology

namespace HilbertBasis

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def finsetProjection (b : HilbertBasis ι ℝ H) (S : Finset ι) : H →L[ℝ] H :=
  ∑ i ∈ S, (innerSL ℝ (b i)).smulRight (b i)

theorem finsetProjection_apply (b : HilbertBasis ι ℝ H) (S : Finset ι) (x : H) :
    b.finsetProjection S x = ∑ i ∈ S, inner ℝ (b i) x • b i := by
  simp only [finsetProjection, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]

theorem finsetProjection_repr_apply [DecidableEq ι] (b : HilbertBasis ι ℝ H)
    (S : Finset ι) (x : H) (i : ι) :
    b.repr (b.finsetProjection S x) i = if i ∈ S then b.repr x i else 0 := by
  classical
  have horth : ∀ i j : ι, inner ℝ (b i) (b j) = if i = j then (1 : ℝ) else 0 :=
    (orthonormal_iff_ite.mp b.orthonormal)
  rw [b.repr_apply_apply, finsetProjection_apply, inner_sum]
  have hterm (j : ι) :
      inner ℝ (b i) (inner ℝ (b j) x • b j) =
        if i = j then inner ℝ (b i) x else 0 := by
    rw [inner_smul_right, horth i j]
    split_ifs with h
    · rw [mul_one, h]
    · rw [mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, ite_eq_left hi]
    exact (b.repr_apply_apply x i).symm
  · rw [ite_eq_right hi, ite_eq_right hi]

theorem inner_finsetProjection_self (b : HilbertBasis ι ℝ H) (S : Finset ι) (x : H) :
    inner ℝ (b.finsetProjection S x) (b.finsetProjection S x) =
      ∑ i ∈ S, (inner ℝ (b i) x) ^ 2 := by
  classical
  have horth : ∀ i j : ι, inner ℝ (b i) (b j) = if i = j then (1 : ℝ) else 0 :=
    (orthonormal_iff_ite.mp b.orthonormal)
  rw [finsetProjection_apply, sum_inner]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [inner_smul_left, inner_sum]
  simp_rw [inner_smul_right]
  rw [Finset.sum_eq_single i]
  · rw [horth i i, ite_eq_left rfl, mul_one]
    simp only [starRingEnd_apply, star_trivial]
    ring
  · intro j hj hji
    rw [horth i j]
    rw [ite_eq_right (fun h => hji h.symm), mul_zero]
  · intro hi'
    exact absurd hi hi'

theorem norm_finsetProjection_apply_le (b : HilbertBasis ι ℝ H) (S : Finset ι) (x : H) :
    ‖b.finsetProjection S x‖ ≤ ‖x‖ := by
  classical
  have hnorm : ‖b.finsetProjection S x‖ ^ 2 =
      ∑ i ∈ S, (inner ℝ (b i) x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, b.inner_finsetProjection_self]
  have hbessel : ∑ i ∈ S, (inner ℝ (b i) x) ^ 2 ≤ ‖x‖ ^ 2 := by
    have h := Orthonormal.sum_inner_products_le (𝕜 := ℝ) x b.orthonormal (s := S)
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hnonneg : 0 ≤ ‖b.finsetProjection S x‖ := norm_nonneg _
  have hxnonneg : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith [hnorm, hbessel]

theorem norm_finsetProjection_le_one (b : HilbertBasis ι ℝ H) (S : Finset ι) :
    ‖b.finsetProjection S‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun x => ?_)
  rw [one_mul]
  exact b.norm_finsetProjection_apply_le S x

theorem finsetProjection_idempotent (b : HilbertBasis ι ℝ H) (S : Finset ι) :
    (b.finsetProjection S).comp (b.finsetProjection S) = b.finsetProjection S := by
  classical
  ext x
  apply b.repr.injective
  ext i
  simp only [ContinuousLinearMap.comp_apply, b.finsetProjection_repr_apply]
  by_cases hi : i ∈ S <;> simp [hi]

theorem finrank_range_finsetProjection_le (b : HilbertBasis ι ℝ H) (S : Finset ι) :
    Module.finrank ℝ (LinearMap.range (b.finsetProjection S).toLinearMap) ≤ S.card := by
  classical
  have hrange : LinearMap.range (b.finsetProjection S).toLinearMap ≤
      Submodule.span ℝ ((S.image b : Finset H) : Set H) := by
    rintro y ⟨x, rfl⟩
    change b.finsetProjection S x ∈ Submodule.span ℝ ((S.image b : Finset H) : Set H)
    rw [finsetProjection_apply]
    refine Submodule.sum_mem _ (fun i hi => ?_)
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨i, hi, rfl⟩))
  calc
    Module.finrank ℝ (LinearMap.range (b.finsetProjection S).toLinearMap)
        ≤ Module.finrank ℝ (Submodule.span ℝ ((S.image b : Finset H) : Set H)) :=
      Submodule.finrank_mono hrange
    _ ≤ (S.image b).card := finrank_span_finset_le_card (S.image b)
    _ ≤ S.card := Finset.card_image_le

theorem tendsto_finsetProjection {b : HilbertBasis ι ℝ H} {S : ℕ → Finset ι}
    (hmono : Monotone S) (hcover : ∀ i, ∃ N, i ∈ S N) (x : H) :
    Tendsto (fun N => b.finsetProjection (S N) x) atTop (𝓝 x) := by
  have hsum : HasSum (fun i => b.repr x i • b i) x := b.hasSum_repr x
  have hexh : Tendsto S atTop atTop := tendsto_atTop_finset_of_monotone hmono hcover
  have hcomp := hsum.comp hexh
  refine hcomp.congr (fun N => ?_)
  rw [finsetProjection_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change b.repr x i • b i = inner ℝ (b i) x • b i
  rw [b.repr_apply_apply]

end HilbertBasis

namespace DifferentialGeometry.Analysis

theorem exists_contractive_finiteRank_projection_tendsto {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) (S : ℕ → Finset ι) (hmono : Monotone S)
    (hcover : ∀ i, ∃ N, i ∈ S N) :
    ∃ P : ℕ → H →L[ℝ] H,
      (∀ N, ‖P N‖ ≤ 1) ∧
      (∀ N, (P N).comp (P N) = P N) ∧
      (∀ N, Module.finrank ℝ (LinearMap.range (P N).toLinearMap) ≤ (S N).card) ∧
      ∀ x, Tendsto (fun N => P N x) atTop (𝓝 x) := by
  refine ⟨fun N => b.finsetProjection (S N), ?_, ?_, ?_, ?_⟩
  · exact fun N => b.norm_finsetProjection_le_one (S N)
  · exact fun N => b.finsetProjection_idempotent (S N)
  · exact fun N => b.finrank_range_finsetProjection_le (S N)
  · exact fun x => b.tendsto_finsetProjection hmono hcover x

end DifferentialGeometry.Analysis
end
end


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators NNReal
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : SmoothRiemannianMetric I M)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma norm_finiteEigenComboHs_self_le (σ : ℝ)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
    (W : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ) :
    ‖finiteEigenComboHs (I := I) (M := M) g F W.coeff σ‖ ≤ ‖W‖ := by
  classical
  have hle_sq :
      ‖finiteEigenComboHs (I := I) (M := M) g F W.coeff σ‖ ^ 2 ≤ ‖W‖ ^ 2 := by
    rw [Tensor.SobolevScale.TensorHs.norm_sq_eq_tsum (I := I) (M := M)
        (finiteEigenComboHs (I := I) (M := M) g F W.coeff σ),
      Tensor.SobolevScale.TensorHs.norm_sq_eq_tsum (I := I) (M := M) W]
    refine Summable.tsum_le_tsum (fun i => ?_)
      (finiteEigenComboHs (I := I) (M := M) g F W.coeff σ).weighted_summable
      W.weighted_summable
    refine mul_le_mul_of_nonneg_left ?_ (Tensor.SobolevScale.tensorSobolevWeight_nonneg (I := I) (M := M) i σ)
    simp only [finiteEigenComboHs_coeff]
    split_ifs with hi
    · exact le_refl _
    · simpa using sq_nonneg (W.coeff i)
  calc ‖finiteEigenComboHs (I := I) (M := M) g F W.coeff σ‖
      = Real.sqrt (‖finiteEigenComboHs (I := I) (M := M) g F W.coeff σ‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖W‖ ^ 2) := Real.sqrt_le_sqrt hle_sq
    _ = ‖W‖ := Real.sqrt_sq (norm_nonneg _)

def spatialEigenProjectionLinearMap (σ : ℝ) (N : ℕ) :
    Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ →ₗ[ℝ] Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ where
  toFun W :=
    finiteEigenComboHs (I := I) (M := M) g (eigenIdxFinset (I := I) (M := M) g N) W.coeff σ
  map_add' W₁ W₂ := by
    refine Tensor.SobolevScale.TensorHs.ext (funext fun i => ?_)
    simp only [Tensor.SobolevScale.TensorHs.add_coeff, finiteEigenComboHs_coeff]
    by_cases hi : i ∈ eigenIdxFinset (I := I) (M := M) g N <;> simp [hi]
  map_smul' c W := by
    refine Tensor.SobolevScale.TensorHs.ext (funext fun i => ?_)
    simp only [Tensor.SobolevScale.TensorHs.smul_coeff, finiteEigenComboHs_coeff, RingHom.id_apply]
    by_cases hi : i ∈ eigenIdxFinset (I := I) (M := M) g N <;> simp [hi]

def spatialEigenProj (σ : ℝ) (N : ℕ) :
    Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ →L[ℝ] Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ :=
  LinearMap.mkContinuous (spatialEigenProjectionLinearMap (I := I) (M := M) g σ N) 1 (fun W => by
    rw [one_mul]
    exact norm_finiteEigenComboHs_self_le (I := I) (M := M) g σ
      (eigenIdxFinset (I := I) (M := M) g N) W)

omit [BoundarylessManifold I M] in
@[simp] lemma spatialEigenProj_apply (σ : ℝ) (N : ℕ) (W : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ) :
    spatialEigenProj (I := I) (M := M) g σ N W =
      finiteEigenComboHs (I := I) (M := M) g (eigenIdxFinset (I := I) (M := M) g N) W.coeff σ :=
  rfl

open scoped Classical in
omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
private lemma tensorHsHilbertBasis_coeff (σ : ℝ)
    (i j : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :
    ((Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M) (g := g) (r := 0) (s := 2) σ) j).coeff i =
      if i = j then (Real.sqrt (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ))⁻¹ else 0 := by
  have h := Tensor.SobolevScale.Embedding.tensorHsHilbertBasis_repr_apply_apply (I := I) (M := M)
    (g := g) (r := 0) (s := 2) σ
    ((Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M) (g := g) (r := 0) (s := 2) σ) j) i
  rw [HilbertBasis.repr_self, lp.single_apply, Pi.single_apply] at h
  have hw (k : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :
      Real.sqrt (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) k σ) ≠ 0 :=
    (Real.sqrt_pos.2 (Tensor.SobolevScale.tensorSobolevWeight_pos (I := I) (M := M) k σ)).ne'
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl] at h
    rw [ite_eq_left rfl]
    exact eq_inv_of_mul_eq_one_right h.symm
  · rw [ite_eq_right hij] at h
    rw [ite_eq_right hij]
    exact (mul_eq_zero.mp h.symm).resolve_left (hw i)

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
private lemma tensorHs_sum_coeff (σ : ℝ)
    (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ)
    (v : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ)
    (j : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :
    (∑ i ∈ S, c i • v i).coeff j = ∑ i ∈ S, c i * (v i).coeff j := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (c a • v a).coeff j + (∑ i ∈ s, c i • v i).coeff j =
        c a * (v a).coeff j + ∑ i ∈ s, c i * (v i).coeff j
      rw [Tensor.SobolevScale.TensorHs.smul_coeff, ih]

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
private lemma tensorHsHilbertBasis_inner (σ : ℝ)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2)
    (W : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ) :
    inner ℝ (Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M) (g := g) (r := 0) (s := 2) σ i) W =
      Real.sqrt (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ) * W.coeff i := by
  classical
  rw [Tensor.SobolevScale.TensorHs.inner_def]
  rw [tsum_eq_single i]
  · rw [tensorHsHilbertBasis_coeff, ite_eq_left rfl]
    have hw : Real.sqrt (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ) ≠ 0 :=
      (Real.sqrt_pos.2 (Tensor.SobolevScale.tensorSobolevWeight_pos (I := I) (M := M) i σ)).ne'
    field_simp [hw]
    rw [Real.sq_sqrt (Tensor.SobolevScale.tensorSobolevWeight_nonneg (I := I) (M := M) i σ)]
  · intro k hk
    rw [tensorHsHilbertBasis_coeff, ite_eq_right hk]
    simp

open scoped Classical in
omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
private lemma finsetProjection_tensorHs_coeff (σ : ℝ)
    (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
    (W : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ)
    (j : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :
    ((Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M) (g := g) (r := 0) (s := 2) σ).finsetProjection S W).coeff j =
      if j ∈ S then W.coeff j else 0 := by
  classical
  rw [HilbertBasis.finsetProjection_apply, tensorHs_sum_coeff]
  have hterm (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :
      inner ℝ (Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M) (g := g) (r := 0) (s := 2) σ i) W *
          (Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M) (g := g) (r := 0) (s := 2) σ i).coeff j =
        if j = i then W.coeff j else 0 := by
    rw [tensorHsHilbertBasis_inner, tensorHsHilbertBasis_coeff]
    by_cases hji : j = i
    · subst i
      rw [ite_eq_left rfl]
      have hw : Real.sqrt (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) j σ) ≠ 0 :=
        (Real.sqrt_pos.2 (Tensor.SobolevScale.tensorSobolevWeight_pos (I := I) (M := M) j σ)).ne'
      field_simp [hw]
      simp
    · rw [ite_eq_right hji, ite_eq_right hji]
      ring
  simp_rw [hterm]
  rw [Finset.sum_ite_eq]

omit [BoundarylessManifold I M] in
theorem spatialEigenProj_eq_finsetProjection (σ : ℝ) (N : ℕ) :
    spatialEigenProj (I := I) (M := M) g σ N =
      (Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M) (g := g) (r := 0) (s := 2) σ).finsetProjection
        (eigenIdxFinset (I := I) (M := M) g N) := by
  ext W i
  rw [spatialEigenProj_apply, finiteEigenComboHs_coeff,
    finsetProjection_tensorHs_coeff]

omit [BoundarylessManifold I M] in
lemma norm_spatialEigenProj_le_one (σ : ℝ) (N : ℕ) :
    ‖spatialEigenProj (I := I) (M := M) g σ N‖ ≤ 1 := by
  rw [spatialEigenProj_eq_finsetProjection]
  exact HilbertBasis.norm_finsetProjection_le_one _ _

omit [BoundarylessManifold I M] in
lemma norm_spatialEigenProj_apply_le (σ : ℝ) (N : ℕ)
    (W : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ) :
    ‖spatialEigenProj (I := I) (M := M) g σ N W‖ ≤ ‖W‖ := by
  rw [spatialEigenProj_apply]
  exact norm_finiteEigenComboHs_self_le (I := I) (M := M) g σ
    (eigenIdxFinset (I := I) (M := M) g N) W

omit [BoundarylessManifold I M] in
lemma spatialEigenProj_tendsto (σ : ℝ) (W : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ) :
    Tendsto (fun N => spatialEigenProj (I := I) (M := M) g σ N W) atTop (𝓝 W) := by
  simp only [spatialEigenProj_eq_finsetProjection]
  exact HilbertBasis.tendsto_finsetProjection
    (eigenIdxFinset_mono (I := I) (M := M) g)
    (exists_mem_eigenIdxFinset (I := I) (M := M) g) W

def timeL2EigenProj (σ T : ℝ) (N : ℕ) :
    timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ) T →L[ℝ]
      timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ) T :=
  (spatialEigenProj (I := I) (M := M) g σ N).compLpL 2 (timeMeasure T)

omit [BoundarylessManifold I M] in
lemma norm_timeL2EigenProj_le_one (σ T : ℝ) (N : ℕ) :
    ‖timeL2EigenProj (I := I) (M := M) g σ T N‖ ≤ 1 := by
  refine le_trans ?_ (norm_spatialEigenProj_le_one (I := I) (M := M) g σ N)
  exact ContinuousLinearMap.norm_compLpL_le (spatialEigenProj (I := I) (M := M) g σ N)

omit [BoundarylessManifold I M] in
lemma timeL2EigenProj_tendsto (σ T : ℝ) (x : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ) T) :
    Tendsto (fun N => timeL2EigenProj (I := I) (M := M) g σ T N x) atTop (𝓝 x) := by
  classical
  have hcoeFn : ∀ N, ⇑(timeL2EigenProj (I := I) (M := M) g σ T N x - x)
      =ᵐ[timeMeasure T] fun t => spatialEigenProj (I := I) (M := M) g σ N (x t) - x t := by
    intro N
    have h1 := Lp.coeFn_sub (timeL2EigenProj (I := I) (M := M) g σ T N x) x
    have h2 : ⇑(timeL2EigenProj (I := I) (M := M) g σ T N x)
        =ᵐ[timeMeasure T] fun t => spatialEigenProj (I := I) (M := M) g σ N (x t) :=
      ContinuousLinearMap.coeFn_compLpL (spatialEigenProj (I := I) (M := M) g σ N) x
    filter_upwards [h1, h2] with t ht1 ht2
    rw [ht1, Pi.sub_apply, ht2]
  have hAE : ∀ᵐ t ∂(timeMeasure T), ∀ N,
      ⇑(timeL2EigenProj (I := I) (M := M) g σ T N x - x) t =
        spatialEigenProj (I := I) (M := M) g σ N (x t) - x t :=
    ae_all_iff.2 hcoeFn
  have hbound_int : Integrable (fun t => 4 * ‖x t‖ ^ 2) (timeMeasure T) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable x)).mp (Lp.memLp x)).const_mul 4
  have hbound : ∀ N, ∀ᵐ t ∂(timeMeasure T),
      ‖‖⇑(timeL2EigenProj (I := I) (M := M) g σ T N x - x) t‖ ^ 2‖ ≤ 4 * ‖x t‖ ^ 2 := by
    intro N
    filter_upwards [hcoeFn N] with t ht
    rw [Real.norm_of_nonneg (by positivity), ht]
    have hle : ‖spatialEigenProj (I := I) (M := M) g σ N (x t) - x t‖ ≤ 2 * ‖x t‖ := by
      calc ‖spatialEigenProj (I := I) (M := M) g σ N (x t) - x t‖
          ≤ ‖spatialEigenProj (I := I) (M := M) g σ N (x t)‖ + ‖x t‖ := norm_sub_le _ _
        _ ≤ ‖x t‖ + ‖x t‖ := by
            gcongr
            exact norm_spatialEigenProj_apply_le (I := I) (M := M) g σ N (x t)
        _ = 2 * ‖x t‖ := by ring
    nlinarith [hle, norm_nonneg (spatialEigenProj (I := I) (M := M) g σ N (x t) - x t),
      norm_nonneg (x t)]
  have hlim : ∀ᵐ t ∂(timeMeasure T),
      Tendsto (fun N => ‖⇑(timeL2EigenProj (I := I) (M := M) g σ T N x - x) t‖ ^ 2)
        atTop (𝓝 ((fun _ => (0 : ℝ)) t)) := by
    filter_upwards [hAE] with t ht
    have hconv :
        Tendsto (fun N => spatialEigenProj (I := I) (M := M) g σ N (x t) - x t)
          atTop (𝓝 0) := by
      have h0 :
          Tendsto (fun N => spatialEigenProj (I := I) (M := M) g σ N (x t) - x t)
            atTop (𝓝 (x t - x t)) :=
        (spatialEigenProj_tendsto (I := I) (M := M) g σ (x t)).sub tendsto_const_nhds
      simpa using h0
    have hsq :
        Tendsto (fun N => ‖spatialEigenProj (I := I) (M := M) g σ N (x t) - x t‖ ^ 2)
          atTop (𝓝 0) := by
      have hn : Tendsto (fun N => ‖spatialEigenProj (I := I) (M := M) g σ N (x t) - x t‖)
          atTop (𝓝 0) := by simpa using hconv.norm
      simpa using hn.pow 2
    refine hsq.congr (fun N => ?_)
    rw [ht N]
  have hdom := tendsto_integral_of_dominated_convergence (μ := timeMeasure T)
    (F := fun N t => ‖⇑(timeL2EigenProj (I := I) (M := M) g σ T N x - x) t‖ ^ 2)
    (f := fun _ => (0 : ℝ)) (bound := fun t => 4 * ‖x t‖ ^ 2)
    (fun N => (Lp.aestronglyMeasurable _).norm.pow 2) hbound_int hbound hlim
  simp only [integral_zero] at hdom
  have hsq0 :
      Tendsto (fun N => ‖timeL2EigenProj (I := I) (M := M) g σ T N x - x‖ ^ 2) atTop (𝓝 0) :=
    hdom.congr (fun N => (norm_sq_eq_integral _).symm)
  have hnorm0 :
      Tendsto (fun N => ‖timeL2EigenProj (I := I) (M := M) g σ T N x - x‖) atTop (𝓝 0) := by
    have hc := (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Real.sqrt_zero] at hc
    refine hc.congr (fun N => ?_)
    exact Real.sqrt_sq (norm_nonneg _)
  exact tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0)

omit [BoundarylessManifold I M] in
theorem exists_timeL2EigenProjection (σ T : ℝ) :
    ∃ P : ℕ → (timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ) T →L[ℝ]
        timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ) T),
      (∀ N, ‖P N‖ ≤ 1) ∧ (∀ x, Tendsto (fun N => P N x) atTop (𝓝 x)) :=
  ⟨timeL2EigenProj (I := I) (M := M) g σ T,
    fun N => norm_timeL2EigenProj_le_one (I := I) (M := M) g σ T N,
    fun x => timeL2EigenProj_tendsto (I := I) (M := M) g σ T x⟩

end Spectral
end Analysis
end DifferentialGeometry

module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Order.Filter.AtTopBot.Finset

@[expose] public section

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

theorem exists_contractive_finiteRank_projection_tendsto {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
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

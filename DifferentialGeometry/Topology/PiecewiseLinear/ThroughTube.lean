/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import DifferentialGeometry.Topology.PiecewiseLinear.BallGluing
public import DifferentialGeometry.Topology.PiecewiseLinear.PolytopeSection
public import DifferentialGeometry.Analysis.InnerProductSpace.PrismEstimate
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellCapDeletion
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactGeneralPosition
public import DifferentialGeometry.Topology.PiecewiseLinear.CompressionPocket
public import DifferentialGeometry.Topology.MetricSpace.Frontier
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Tactic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.PartitionOfUnity
public import Mathlib.Topology.NatEmbedding
public import Mathlib.Topology.GDelta.Basic
public import DifferentialGeometry.Analysis.Normed.Affine.AffineSubspace
public import DifferentialGeometry.Topology.MetricSpace.LocalHalfSpace
public import DifferentialGeometry.Topology.PiecewiseLinear.Derived
public import DifferentialGeometry.Topology.PiecewiseLinear.SimplexBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.PolygonalPathGeneralPosition
public import DifferentialGeometry.Topology.Order.FirstExit
public import DifferentialGeometry.Topology.Order.LastHit
public import DifferentialGeometry.Topology.PiecewiseLinear.BallRegularClosed

@[expose] public section

section

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_orthonormal_pair_of_ne_zero {d : E3} (hd : d ≠ 0) :
    ∃ e₁ e₂ : E3, inner ℝ e₁ d = 0 ∧ inner ℝ e₂ d = 0 ∧ ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧
      inner ℝ e₁ e₂ = 0 ∧
      ∀ y : E3, inner ℝ d y = 0 → ‖y‖ ≤ |inner ℝ e₁ y| + |inner ℝ e₂ y| := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  have hK : Module.finrank ℝ (ℝ ∙ d)ᗮ = 2 := Submodule.finrank_orthogonal_span_singleton hd
  let b := (stdOrthonormalBasis ℝ (ℝ ∙ d)ᗮ).reindex (finCongr hK)
  have hperp : ∀ i, inner ℝ (b i : E3) d = 0 := fun i =>
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b i).2
  have hnorm : ∀ i, ‖(b i : E3)‖ = 1 := fun i => b.orthonormal.1 i
  have horth : inner ℝ (b 0 : E3) (b 1 : E3) = 0 :=
    b.orthonormal.2 (show (0 : Fin 2) ≠ 1 by decide)
  refine ⟨b 0, b 1, hperp 0, hperp 1, hnorm 0, hnorm 1, horth, fun y hy => ?_⟩
  have hyK : y ∈ (ℝ ∙ d)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hy
  have hsum := congrArg (fun z : (ℝ ∙ d)ᗮ => (z : E3)) (b.sum_repr' ⟨y, hyK⟩)
  simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_inner]
    at hsum
  calc ‖y‖ = ‖inner ℝ (b 0 : E3) y • (b 0 : E3) + inner ℝ (b 1 : E3) y • (b 1 : E3)‖ := by
        rw [hsum]
    _ ≤ ‖inner ℝ (b 0 : E3) y • (b 0 : E3)‖ + ‖inner ℝ (b 1 : E3) y • (b 1 : E3)‖ :=
        norm_add_le _ _
    _ = |inner ℝ (b 0 : E3) y| + |inner ℝ (b 1 : E3) y| := by
        rw [norm_smul, norm_smul, hnorm 0, hnorm 1, Real.norm_eq_abs, Real.norm_eq_abs, mul_one,
          mul_one]

theorem exists_prism_decomposition {a w n n' e₁ e₂ x : E3} {μ L : ℝ}
    (he₁ : inner ℝ e₁ (w - a) = 0) (he₂ : inner ℝ e₂ (w - a) = 0)
    (hbound : ∀ y : E3, inner ℝ (w - a) y = 0 → ‖y‖ ≤ |inner ℝ e₁ y| + |inner ℝ e₂ y|)
    (hn : 0 < inner ℝ n (w - a)) (hn' : 0 < inner ℝ n' (w - a))
    (h1 : μ ≤ inner ℝ n (x - a)) (h2 : inner ℝ n' (x - w) ≤ 0)
    (h3 : inner ℝ e₁ (x - a) ≤ L) (h4 : inner ℝ e₂ (x - a) ≤ L)
    (h5 : -(inner ℝ e₁ (x - a) + inner ℝ e₂ (x - a)) ≤ L) :
    ∃ t : ℝ, ∃ y : E3, x - a = y + t • (w - a) ∧ ‖y‖ ≤ 4 * L ∧
      (μ - 4 * L * ‖n‖) / inner ℝ n (w - a) ≤ t ∧
      t ≤ 1 + 4 * L * ‖n'‖ / inner ℝ n' (w - a) := by
  exact DifferentialGeometry.Analysis.InnerProductSpace.exists_prism_decomposition
    he₁ he₂ hbound hn hn' h1 h2 h3 h4 h5

theorem notMem_interior_of_forall_add_smul {S : Set E3} {x v : E3} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (h : ∀ ε : ℝ, 0 < ε → ε < ε₀ → x + ε • v ∉ S) : x ∉ interior S := by
  intro hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  set ε := min (ε₀ / 2) (r / (2 * (‖v‖ + 1))) with hε
  have hε0 : 0 < ε := lt_min (half_pos hε₀) (div_pos hr (by positivity))
  have hε1 : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀)
  apply h ε hε0 hε1
  apply interior_subset
  apply hball
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
  calc ε * ‖v‖ ≤ r / (2 * (‖v‖ + 1)) * ‖v‖ := by
        gcongr
        exact min_le_right _ _
    _ < r := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]

theorem exists_inner_eq_zero_inner_pos {u m d : E3} (hu : u ≠ 0) (hud : inner ℝ u d = 0)
    (hmd : inner ℝ m d ≠ 0) : ∃ v : E3, inner ℝ m v = 0 ∧ 0 < inner ℝ u v := by
  have hm : m ≠ 0 := by
    rintro rfl
    exact hmd (inner_zero_left _)
  have hmm : 0 < inner ℝ m m := real_inner_self_pos.mpr hm
  set c := inner ℝ m u / inner ℝ m m with hc
  obtain ⟨v, hv⟩ : ∃ v : E3, v = u - c • m := ⟨_, rfl⟩
  have hmv : inner ℝ m v = 0 := by
    rw [hv, inner_sub_right, real_inner_smul_right, hc, div_mul_cancel₀ _ hmm.ne', sub_self]
  have hvv : inner ℝ v v = inner ℝ u v := by
    nth_rewrite 1 [hv]
    rw [inner_sub_left, real_inner_smul_left, hmv, mul_zero, sub_zero]
  have hv0 : v ≠ 0 := by
    intro h0
    have hum : u = c • m := by
      rw [h0] at hv
      exact (sub_eq_zero.mp hv.symm)
    rw [hum, real_inner_smul_left] at hud
    rcases mul_eq_zero.mp hud with hc0 | hc0
    · rw [hc0, zero_smul] at hum
      exact hu hum
    · exact hmd hc0
  exact ⟨v, hmv, hvv ▸ real_inner_self_pos.mpr hv0⟩

theorem inner_lt_of_mem_nhdsWithin {C : Set E3} {q u m : E3} {r c : ℝ}
    (hv : ∃ v : E3, inner ℝ m v = 0 ∧ 0 < inner ℝ u v) (hC : ∀ x ∈ C, inner ℝ u x ≤ c)
    (hqr : inner ℝ m q = r) (hq : inner ℝ u q ≤ c)
    (hnhds : C ∩ {x | inner ℝ m x = r} ∈ 𝓝[{x | inner ℝ m x = r}] q) : inner ℝ u q < c := by
  rcases hq.lt_or_eq with h | h
  · exact h
  exfalso
  obtain ⟨v, hmv, huv⟩ := hv
  obtain ⟨U, hU, hUsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnhds
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  set t := ε / (2 * (‖v‖ + 1)) with ht
  have ht0 : 0 < t := div_pos hε (by positivity)
  have hxU : q + t • v ∈ U := by
    apply hεU
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
      ht, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  have hxm : q + t • v ∈ {x | inner ℝ m x = r} := by
    change inner ℝ m (q + t • v) = r
    rw [inner_add_right, real_inner_smul_right, hmv, mul_zero, add_zero, hqr]
  have hxC := (hUsub ⟨hxU, hxm⟩).1
  have hle := hC _ hxC
  rw [inner_add_right, real_inner_smul_right, h] at hle
  nlinarith

def thinPrism (a w n n' e₁ e₂ : E3) (μ L : ℝ) : Set E3 :=
  {x | μ ≤ inner ℝ n (x - a) ∧ inner ℝ n' (x - w) ≤ 0 ∧ inner ℝ e₁ (x - a) ≤ L ∧
    inner ℝ e₂ (x - a) ≤ L ∧ -(inner ℝ e₁ (x - a) + inner ℝ e₂ (x - a)) ≤ L}

theorem isHPolytope_thinPrism {a w n n' e₁ e₂ : E3} {μ L : ℝ}
    (he₁ : inner ℝ e₁ (w - a) = 0) (he₂ : inner ℝ e₂ (w - a) = 0)
    (hbound : ∀ y : E3, inner ℝ (w - a) y = 0 → ‖y‖ ≤ |inner ℝ e₁ y| + |inner ℝ e₂ y|)
    (hn : 0 < inner ℝ n (w - a)) (hn' : 0 < inner ℝ n' (w - a)) :
    IsHPolytope (thinPrism a w n n' e₁ e₂ μ L) := by
  let l : Fin 5 → E3 →ₗ[ℝ] ℝ := ![-(innerₗ E3 n), innerₗ E3 n', innerₗ E3 e₁, innerₗ E3 e₂,
    -(innerₗ E3 (e₁ + e₂))]
  let c : Fin 5 → ℝ := ![-μ - inner ℝ n a, inner ℝ n' w, L + inner ℝ e₁ a, L + inner ℝ e₂ a,
    L - inner ℝ (e₁ + e₂) a]
  have heq : thinPrism a w n n' e₁ e₂ μ L = {x | ∀ i, l i x ≤ c i} := by
    ext x
    simp only [thinPrism, mem_ofPred_eq, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, l, c,
      Matrix.cons_val_zero, Matrix.cons_val_succ, LinearMap.neg_apply, innerₗ_apply_apply,
      inner_sub_right, inner_add_left]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hclosed : IsClosed (thinPrism a w n n' e₁ e₂ μ L) := by
    rw [heq, ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le (l i).continuous_of_finiteDimensional continuous_const
  set T := |(μ - 4 * L * ‖n‖) / inner ℝ n (w - a)| + |1 + 4 * L * ‖n'‖ / inner ℝ n' (w - a)|
    with hT
  have hbdd : Bornology.IsBounded (thinPrism a w n n' e₁ e₂ μ L) := by
    refine (isBounded_closedBall (x := a) (r := 4 * L + T * ‖w - a‖)).subset ?_
    rintro x ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨t, y, hxy, hy, htl, htu⟩ :=
      exists_prism_decomposition he₁ he₂ hbound hn hn' h1 h2 h3 h4 h5
    rw [mem_closedBall, dist_eq_norm, hxy]
    have ht : |t| ≤ T := by
      rw [hT]
      rcases abs_cases t with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h]
        exact le_add_of_nonneg_of_le (abs_nonneg _) (htu.trans (le_abs_self _))
      · rw [h]
        have := neg_abs_le ((μ - 4 * L * ‖n‖) / inner ℝ n (w - a))
        exact le_add_of_le_of_nonneg (by linarith) (abs_nonneg _)
    calc ‖y + t • (w - a)‖ ≤ ‖y‖ + |t| * ‖w - a‖ := by
          rw [← Real.norm_eq_abs, ← norm_smul]
          exact norm_add_le _ _
      _ ≤ 4 * L + T * ‖w - a‖ := by gcongr
  exact ⟨Metric.isCompact_of_isClosed_isBounded hclosed hbdd, Fin 5, inferInstance, l, c, heq⟩

theorem subset_interior_thinPrism (a w n n' e₁ e₂ : E3) (μ L : ℝ) :
    {x : E3 | μ < inner ℝ n (x - a) ∧ inner ℝ n' (x - w) < 0 ∧ inner ℝ e₁ (x - a) < L ∧
      inner ℝ e₂ (x - a) < L ∧ -(inner ℝ e₁ (x - a) + inner ℝ e₂ (x - a)) < L} ⊆
      interior (thinPrism a w n n' e₁ e₂ μ L) := by
  have hcont : ∀ (v b : E3), Continuous fun x : E3 => inner ℝ v (x - b) := fun v b =>
    continuous_const.inner (continuous_id.sub continuous_const)
  apply interior_maximal
  · rintro x ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1.le, h2.le, h3.le, h4.le, h5.le⟩
  · exact (isOpen_lt continuous_const (hcont n a)).inter
      ((isOpen_lt (hcont n' w) continuous_const).inter
      ((isOpen_lt (hcont e₁ a) continuous_const).inter ((isOpen_lt (hcont e₂ a)
        continuous_const).inter (isOpen_lt ((hcont e₁ a).add (hcont e₂ a)).neg continuous_const))))

theorem exists_dist_segment_le_of_mem_thinPrism {a w n n' e₁ e₂ x : E3} {L : ℝ}
    (he₁ : inner ℝ e₁ (w - a) = 0) (he₂ : inner ℝ e₂ (w - a) = 0)
    (hbound : ∀ y : E3, inner ℝ (w - a) y = 0 → ‖y‖ ≤ |inner ℝ e₁ y| + |inner ℝ e₂ y|)
    (hn : 0 < inner ℝ n (w - a)) (hn' : 0 < inner ℝ n' (w - a)) (hL : 0 ≤ L)
    (hx : x ∈ thinPrism a w n n' e₁ e₂ 0 L) :
    ∃ s ∈ segment ℝ a w, dist x s ≤
      (5 + (4 * ‖n‖ / inner ℝ n (w - a) + 4 * ‖n'‖ / inner ℝ n' (w - a)) * ‖w - a‖) * L := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx
  obtain ⟨t, y, hxy, hy, htl, htu⟩ :=
    DifferentialGeometry.Analysis.InnerProductSpace.exists_prism_decomposition
      he₁ he₂ hbound hn hn' h1 h2 h3 h4 h5
  set t' := max 0 (min t 1) with ht'
  have ht'I : t' ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  refine ⟨a + t' • (w - a), by rw [segment_eq_image']; exact ⟨t', ht'I, rfl⟩, ?_⟩
  have hA : 0 ≤ 4 * L * ‖n‖ / inner ℝ n (w - a) := div_nonneg (by positivity) hn.le
  have hB : 0 ≤ 4 * L * ‖n'‖ / inner ℝ n' (w - a) := div_nonneg (by positivity) hn'.le
  have hlow : -(4 * L * ‖n‖ / inner ℝ n (w - a)) ≤ t := by
    rw [zero_sub, neg_div] at htl
    exact htl
  have htt : |t - t'| ≤ 4 * L * ‖n‖ / inner ℝ n (w - a) + 4 * L * ‖n'‖ / inner ℝ n' (w - a) := by
    rcases le_or_gt t 0 with h0 | h0
    · have : t' = 0 := by rw [ht', min_eq_left (h0.trans zero_le_one), max_eq_left h0]
      rw [this, sub_zero, abs_of_nonpos h0]
      linarith
    · rcases le_or_gt t 1 with h1 | h1
      · have : t' = t := by rw [ht', min_eq_left h1, max_eq_right h0.le]
        rw [this, sub_self, abs_zero]
        linarith
      · have : t' = 1 := by rw [ht', min_eq_right h1.le, max_eq_right zero_le_one]
        rw [this, abs_of_pos (by linarith)]
        linarith
  have hxs : x - (a + t' • (w - a)) = y + (t - t') • (w - a) := by
    rw [sub_smul]
    calc x - (a + t' • (w - a)) = (x - a) - t' • (w - a) := by abel
      _ = y + (t • (w - a) - t' • (w - a)) := by rw [hxy]; abel
  rw [dist_eq_norm, hxs]
  have hnw := norm_nonneg (w - a)
  have hq : 0 ≤ (4 * ‖n‖ / inner ℝ n (w - a) + 4 * ‖n'‖ / inner ℝ n' (w - a)) := by
    have h1 : 0 ≤ 4 * ‖n‖ / inner ℝ n (w - a) := div_nonneg (by positivity) hn.le
    have h2 : 0 ≤ 4 * ‖n'‖ / inner ℝ n' (w - a) := div_nonneg (by positivity) hn'.le
    linarith
  calc ‖y + (t - t') • (w - a)‖ ≤ ‖y‖ + |t - t'| * ‖w - a‖ := by
        rw [← Real.norm_eq_abs, ← norm_smul]
        exact norm_add_le _ _
    _ ≤ 4 * L + (4 * L * ‖n‖ / inner ℝ n (w - a) + 4 * L * ‖n'‖ / inner ℝ n' (w - a)) *
        ‖w - a‖ := by gcongr
    _ = 4 * L + (4 * ‖n‖ / inner ℝ n (w - a) + 4 * ‖n'‖ / inner ℝ n' (w - a)) * ‖w - a‖ * L := by
        ring
    _ ≤ _ := by nlinarith

theorem norm_sub_le_of_mem_thinPrism {a w n n' e₁ e₂ x : E3} {μ L : ℝ}
    (he₁ : inner ℝ e₁ (w - a) = 0) (he₂ : inner ℝ e₂ (w - a) = 0)
    (hbound : ∀ y : E3, inner ℝ (w - a) y = 0 → ‖y‖ ≤ |inner ℝ e₁ y| + |inner ℝ e₂ y|)
    (hn : 0 < inner ℝ n (w - a)) (hn' : 0 < inner ℝ n' (w - a)) (hL : 0 ≤ L)
    (hx : x ∈ thinPrism a w n n' e₁ e₂ μ L) (h0 : inner ℝ n (x - a) = 0) :
    ‖x - a‖ ≤
      (5 + (4 * ‖n‖ / inner ℝ n (w - a) + 4 * ‖n'‖ / inner ℝ n' (w - a)) * ‖w - a‖) * L := by
  obtain ⟨-, h2, h3, h4, h5⟩ := hx
  obtain ⟨t, y, hxy, hy, -, -⟩ :=
    DifferentialGeometry.Analysis.InnerProductSpace.exists_prism_decomposition
      (μ := 0) he₁ he₂ hbound hn hn' h0.ge h2 h3 h4 h5
  have hsplit : inner ℝ n (x - a) = inner ℝ n y + t * inner ℝ n (w - a) := by
    rw [hxy, inner_add_right, real_inner_smul_right]
  have hny := abs_real_inner_le_norm n y
  have htn : |t| * inner ℝ n (w - a) ≤ ‖n‖ * (4 * L) := by
    have : |t * inner ℝ n (w - a)| = |inner ℝ n y| := by
      rw [abs_eq_abs]
      right
      linarith
    rw [abs_mul, abs_of_pos hn] at this
    rw [this]
    exact hny.trans (by gcongr)
  have ht : |t| ≤ 4 * L * ‖n‖ / inner ℝ n (w - a) := by
    rw [le_div_iff₀ hn]
    linarith
  have hB : 0 ≤ 4 * ‖n'‖ / inner ℝ n' (w - a) * ‖w - a‖ * L :=
    mul_nonneg (mul_nonneg (div_nonneg (by positivity) hn'.le) (norm_nonneg _)) hL
  rw [hxy]
  calc ‖y + t • (w - a)‖ ≤ ‖y‖ + |t| * ‖w - a‖ := by
        rw [← Real.norm_eq_abs, ← norm_smul]
        exact norm_add_le _ _
    _ ≤ 4 * L + 4 * L * ‖n‖ / inner ℝ n (w - a) * ‖w - a‖ := by gcongr
    _ = 4 * L + 4 * ‖n‖ / inner ℝ n (w - a) * ‖w - a‖ * L := by ring
    _ ≤ _ := by nlinarith

theorem exists_ball_subset_thinPrism {a w n n' e₁ e₂ : E3} {L : ℝ}
    (he₁ : inner ℝ e₁ (w - a) = 0) (he₂ : inner ℝ e₂ (w - a) = 0) (hn₁ : ‖e₁‖ = 1)
    (hn₂ : ‖e₂‖ = 1) (hn : 0 < inner ℝ n (w - a)) (hL : 0 < L) :
    ∃ ρ' > 0, ∀ x ∈ ball w ρ', inner ℝ n' (x - w) ≤ 0 → x ∈ thinPrism a w n n' e₁ e₂ 0 L := by
  set ρ' := min (L / 2) (inner ℝ n (w - a) / (2 * ‖n‖ + 1)) with hρ'
  have hρ'0 : 0 < ρ' := lt_min (half_pos hL) (div_pos hn (by positivity))
  refine ⟨ρ', hρ'0, fun x hxb hxt => ?_⟩
  have hxw : ‖x - w‖ < ρ' := by rw [← dist_eq_norm]; exact hxb
  have hxw2 : ‖x - w‖ < L / 2 := hxw.trans_le (min_le_left _ _)
  have hxw3 : ‖x - w‖ < inner ℝ n (w - a) / (2 * ‖n‖ + 1) := hxw.trans_le (min_le_right _ _)
  have hsplit : ∀ v : E3, inner ℝ v (x - a) = inner ℝ v (x - w) + inner ℝ v (w - a) := by
    intro v
    rw [← inner_add_right]
    congr 1
    abel
  have hb1 := abs_real_inner_le_norm e₁ (x - w)
  have hb2 := abs_real_inner_le_norm e₂ (x - w)
  have hbn := abs_real_inner_le_norm n (x - w)
  rw [hn₁, one_mul] at hb1
  rw [hn₂, one_mul] at hb2
  refine ⟨?_, hxt, ?_, ?_, ?_⟩
  · rw [hsplit]
    have h1 : ‖n‖ * ‖x - w‖ ≤ ‖n‖ * (inner ℝ n (w - a) / (2 * ‖n‖ + 1)) := by gcongr
    have h2 : ‖n‖ * (inner ℝ n (w - a) / (2 * ‖n‖ + 1)) ≤ inner ℝ n (w - a) := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg n]
    have := neg_abs_le (inner ℝ n (x - w))
    linarith
  · rw [hsplit, he₁, add_zero]
    have := le_abs_self (inner ℝ e₁ (x - w))
    linarith
  · rw [hsplit, he₂, add_zero]
    have := le_abs_self (inner ℝ e₂ (x - w))
    linarith
  · rw [hsplit, hsplit, he₁, he₂, add_zero, add_zero]
    have := neg_abs_le (inner ℝ e₁ (x - w))
    have := neg_abs_le (inner ℝ e₂ (x - w))
    linarith

theorem notMem_interior_thinPrism {a w n n' e₁ e₂ x : E3} {μ L : ℝ} (hn0 : n ≠ 0)
    (hx : inner ℝ n (x - a) = μ) : x ∉ interior (thinPrism a w n n' e₁ e₂ μ L) := by
  have hnn : 0 < inner ℝ n n := real_inner_self_pos.mpr hn0
  refine notMem_interior_of_forall_add_smul (v := -n) one_pos fun ε hε _ hmem => ?_
  obtain ⟨h1, -⟩ := hmem
  have : x + ε • -n - a = (x - a) - ε • n := by rw [smul_neg]; abel
  rw [this, inner_sub_right, hx, real_inner_smul_right] at h1
  nlinarith

theorem notMem_interior_thinPrism_of_inner_eq {a w n n' e₁ e₂ x : E3} {μ L : ℝ}
    (hn' : n' ≠ 0) (hx : inner ℝ n' (x - w) = 0) :
    x ∉ interior (thinPrism a w n n' e₁ e₂ μ L) := by
  have hnn : 0 < inner ℝ n' n' := real_inner_self_pos.mpr hn'
  refine notMem_interior_of_forall_add_smul (v := n') one_pos fun ε hε _ hmem => ?_
  obtain ⟨-, h2, -⟩ := hmem
  have : x + ε • n' - w = (x - w) + ε • n' := by abel
  rw [this, inner_add_right, hx, real_inner_smul_right] at h2
  nlinarith

theorem mem_interior_thinPrism_of_mem_nhdsWithin {a w n n' e₁ e₂ m q : E3} {μ L r : ℝ}
    (he₁ : inner ℝ e₁ (w - a) = 0) (he₂ : inner ℝ e₂ (w - a) = 0) (hn₁ : ‖e₁‖ = 1)
    (hn₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0) (hmd : inner ℝ m (w - a) ≠ 0)
    (hq : q ∈ thinPrism a w n n' e₁ e₂ μ L) (hqr : inner ℝ m q = r)
    (hbot : μ < inner ℝ n (q - a)) (htop : inner ℝ n' (q - w) < 0)
    (hnhds : thinPrism a w n n' e₁ e₂ μ L ∩ {x | inner ℝ m x = r} ∈
      𝓝[{x | inner ℝ m x = r}] q) :
    q ∈ interior (thinPrism a w n n' e₁ e₂ μ L) := by
  have hlat : ∀ u : E3, u ≠ 0 → inner ℝ u (w - a) = 0 → ∀ c : ℝ,
      (∀ x ∈ thinPrism a w n n' e₁ e₂ μ L, inner ℝ u x ≤ c) → inner ℝ u q ≤ c →
      inner ℝ u q < c :=
    fun u hu hud c hCu hq' =>
      inner_lt_of_mem_nhdsWithin (exists_inner_eq_zero_inner_pos hu hud hmd) hCu hqr hq' hnhds
  have hne : ∀ e : E3, ‖e‖ = 1 → e ≠ 0 := fun e he h0 => by
    rw [h0, norm_zero] at he
    exact zero_ne_one he
  have he₃ : -(e₁ + e₂) ≠ 0 := by
    intro h0
    have h00 : inner ℝ (e₁ + e₂) (e₁ + e₂) = 0 := by
      rw [neg_eq_zero.mp h0, inner_zero_left]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hn₁, hn₂, he₁₂, real_inner_comm, he₁₂] at h00
    norm_num at h00
  obtain ⟨-, -, hq3, hq4, hq5⟩ := hq
  have hq3' : inner ℝ e₁ q < L + inner ℝ e₁ a := by
    refine hlat e₁ (hne e₁ hn₁) he₁ _ (fun x hx => ?_) ?_
    · obtain ⟨-, -, h3, -⟩ := hx
      rw [inner_sub_right] at h3
      linarith
    · rw [inner_sub_right] at hq3
      linarith
  have hq4' : inner ℝ e₂ q < L + inner ℝ e₂ a := by
    refine hlat e₂ (hne e₂ hn₂) he₂ _ (fun x hx => ?_) ?_
    · obtain ⟨-, -, -, h4, -⟩ := hx
      rw [inner_sub_right] at h4
      linarith
    · rw [inner_sub_right] at hq4
      linarith
  have he₃d : inner ℝ (-(e₁ + e₂)) (w - a) = 0 := by
    rw [inner_neg_left, inner_add_left, he₁, he₂, add_zero, neg_zero]
  have hlin : ∀ x : E3, inner ℝ (-(e₁ + e₂)) x = -(inner ℝ e₁ x + inner ℝ e₂ x) := fun x => by
    rw [inner_neg_left, inner_add_left]
  have hq5' : inner ℝ (-(e₁ + e₂)) q < L - (inner ℝ e₁ a + inner ℝ e₂ a) := by
    refine hlat _ he₃ he₃d _ (fun x hx => ?_) ?_
    · obtain ⟨-, -, -, -, h5⟩ := hx
      rw [inner_sub_right, inner_sub_right] at h5
      rw [hlin]
      linarith
    · rw [inner_sub_right, inner_sub_right] at hq5
      rw [hlin]
      linarith
  rw [hlin] at hq5'
  apply subset_interior_thinPrism
  refine ⟨hbot, htop, ?_, ?_, ?_⟩
  · rw [inner_sub_right]
    linarith
  · rw [inner_sub_right]
    linarith
  · rw [inner_sub_right, inner_sub_right]
    linarith

theorem exists_isPLBall_union_prism {X V : Set E3} {a w n n' : E3} {ρ : ℝ} (hX : IsPLBall 3 X)
    (hρ : 0 < ρ) (hflat : X ∩ ball a ρ = {x | inner ℝ n (x - a) ≤ 0} ∩ ball a ρ)
    (hn : 0 < inner ℝ n (w - a)) (hn' : 0 < inner ℝ n' (w - a))
    (hseg : ∀ x ∈ segment ℝ a w, x ≠ a → x ∉ X) (hV : IsOpen V) (hsegV : segment ℝ a w ⊆ V) :
    ∃ C : Set E3, IsHPolytope C ∧ C ⊆ V ∧ C ⊆ {x | inner ℝ n' (x - w) ≤ 0} ∧
      openSegment ℝ a w ⊆ interior C ∧ IsPLBall 3 (X ∪ C) ∧
      (∃ ρ' > 0, (X ∪ C) ∩ ball w ρ' = {x | inner ℝ n' (x - w) ≤ 0} ∩ ball w ρ') ∧
      ∀ (m : E3) (r : ℝ), inner ℝ m (w - a) ≠ 0 → ∀ q ∈ C, inner ℝ m q = r →
        0 < inner ℝ n (q - a) → inner ℝ n' (q - w) < 0 →
        C ∩ {x | inner ℝ m x = r} ∈ 𝓝[{x | inner ℝ m x = r}] q → q ∈ interior C := by
  have hw : w ≠ a := by
    intro h
    rw [h, sub_self, inner_zero_right] at hn
    exact lt_irrefl _ hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [inner_zero_left] at hn
    exact lt_irrefl _ hn
  have hd0 : w - a ≠ 0 := sub_ne_zero.mpr hw
  obtain ⟨e₁, e₂, he₁, he₂, hn₁, hn₂, he₁₂, hbound⟩ := exists_orthonormal_pair_of_ne_zero hd0
  have he₁' : inner ℝ e₁ (w - a) = 0 := he₁
  have hXc : IsClosed X := hX.isPolyhedron.isClosed
  have hsegc : IsCompact (segment ℝ a w) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δV, hδV, hδVsub⟩ := hsegc.exists_cthickening_subset_open hV hsegV
  have hK0 : IsCompact (segment ℝ a w \ ball a (ρ / 2)) := hsegc.diff isOpen_ball
  have hK0X : segment ℝ a w \ ball a (ρ / 2) ⊆ Xᶜ := by
    rintro x ⟨hx, hxb⟩
    refine hseg x hx fun h => hxb ?_
    rw [h]
    exact mem_ball_self (half_pos hρ)
  obtain ⟨δ0, hδ0, hδ0sub⟩ := hK0.exists_cthickening_subset_open hXc.isOpen_compl hK0X
  have hwX : w ∉ X := hseg w (right_mem_segment ℝ a w) hw
  obtain ⟨ρw, hρw, hρwX⟩ := Metric.isOpen_iff.mp hXc.isOpen_compl w hwX
  set K₁ := 5 + (4 * ‖n‖ / inner ℝ n (w - a) + 4 * ‖n'‖ / inner ℝ n' (w - a)) * ‖w - a‖
    with hK₁def
  have hK₁ : 0 < K₁ := by
    have h1 : 0 ≤ 4 * ‖n‖ / inner ℝ n (w - a) := div_nonneg (by positivity) hn.le
    have h2 : 0 ≤ 4 * ‖n'‖ / inner ℝ n' (w - a) := div_nonneg (by positivity) hn'.le
    have h3 := norm_nonneg (w - a)
    positivity
  set M := min (min δV δ0) ρ with hM
  have hM0 : 0 < M := lt_min (lt_min hδV hδ0) hρ
  set L := M / (4 * K₁) with hL
  have hL0 : 0 < L := div_pos hM0 (by positivity)
  have hKL : K₁ * L = M / 4 := by
    rw [hL]
    field_simp
  have hMδV : M ≤ δV := (min_le_left _ _).trans (min_le_left _ _)
  have hMδ0 : M ≤ δ0 := (min_le_left _ _).trans (min_le_right _ _)
  have hMρ : M ≤ ρ := min_le_right _ _
  set C := thinPrism a w n n' e₁ e₂ 0 L with hCdef
  have hC : IsHPolytope C := isHPolytope_thinPrism he₁ he₂ hbound hn hn'
  have hdist : ∀ x ∈ C, ∃ s ∈ segment ℝ a w, dist x s ≤ K₁ * L := fun x hx =>
    exists_dist_segment_le_of_mem_thinPrism he₁ he₂ hbound hn hn' hL0.le hx
  have hCV : C ⊆ V := by
    intro x hx
    obtain ⟨s, hs, hds⟩ := hdist x hx
    exact hδVsub (mem_cthickening_of_dist_le x s δV _ hs (by linarith))
  have hint : openSegment ℝ a w ⊆ interior C := by
    intro x hx
    rw [openSegment_eq_image'] at hx
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
    apply subset_interior_thinPrism
    have hxa : a + t • (w - a) - a = t • (w - a) := by abel
    have hxw : a + t • (w - a) - w = (t - 1) • (w - a) := by rw [sub_smul, one_smul]; abel
    simp only [mem_ofPred_eq, hxa, hxw, real_inner_smul_right, he₁, he₂, mul_zero, add_zero,
      neg_zero]
    exact ⟨mul_pos ht0 hn, mul_neg_of_neg_of_pos (by linarith) hn', hL0, hL0, hL0⟩
  have hCball : IsPLBall 3 C := by
    have hmid : a + (1 / 2 : ℝ) • (w - a) ∈ openSegment ℝ a w := by
      rw [openSegment_eq_image']
      exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    have := hC.isPLBall ⟨_, hint hmid⟩
    rwa [finrank_euclideanSpace_fin] at this
  have hXC : ∀ x ∈ X ∩ C, x ∈ ball a ρ ∧ inner ℝ n (x - a) = 0 := by
    rintro x ⟨hxX, hxC⟩
    by_cases hxb : x ∈ ball a ρ
    · have h := (hflat.subset ⟨hxX, hxb⟩).1
      obtain ⟨h1, -⟩ := hxC
      exact ⟨hxb, le_antisymm h h1⟩
    · exfalso
      obtain ⟨s, hs, hds⟩ := hdist x hxC
      have hsa : s ∉ ball a (ρ / 2) := by
        intro hsb
        rw [mem_ball] at hsb
        apply hxb
        rw [mem_ball]
        have := dist_triangle x s a
        linarith
      exact hδ0sub (mem_cthickening_of_dist_le x s δ0 _ ⟨hs, hsa⟩ (by linarith)) hxX
  have hC₁ : IsHPolytope (thinPrism a w n n' e₁ e₂ (-1) L) :=
    isHPolytope_thinPrism he₁ he₂ hbound hn hn'
  have hℓ : innerₗ E3 n ≠ 0 := by
    intro h
    have h' := congrArg (fun f : E3 →ₗ[ℝ] ℝ => f (w - a)) h
    simp only [innerₗ_apply_apply, LinearMap.zero_apply] at h'
    linarith
  have haint : a ∈ interior (thinPrism a w n n' e₁ e₂ (-1) L) ∩
      {x | innerₗ E3 n x = inner ℝ n a} := by
    refine ⟨subset_interior_thinPrism a w n n' e₁ e₂ (-1) L ?_, by simp⟩
    have haw : a - w = -(w - a) := by abel
    simp only [mem_ofPred_eq, sub_self, inner_zero_right, haw, inner_neg_right, neg_zero,
      add_zero]
    exact ⟨by norm_num, by linarith, hL0, hL0, hL0⟩
  have hB2 := hC₁.isPLBall_inter_fiber (n := 2) (by simp) (innerₗ E3 n) hℓ ⟨a, haint⟩
  have hXCeq : X ∩ C = thinPrism a w n n' e₁ e₂ (-1) L ∩ {x | innerₗ E3 n x = inner ℝ n a} := by
    ext x
    constructor
    · intro hx
      obtain ⟨-, h0⟩ := hXC x hx
      obtain ⟨-, ⟨-, h2, h3, h4, h5⟩⟩ := hx
      refine ⟨⟨by linarith, h2, h3, h4, h5⟩, ?_⟩
      change inner ℝ n x = inner ℝ n a
      rw [inner_sub_right] at h0
      linarith
    · rintro ⟨hx₁, hfib⟩
      change inner ℝ n x = inner ℝ n a at hfib
      have h0 : inner ℝ n (x - a) = 0 := by rw [inner_sub_right, hfib, sub_self]
      have hxa := norm_sub_le_of_mem_thinPrism he₁ he₂ hbound hn hn' hL0.le hx₁ h0
      have hxb : x ∈ ball a ρ := by
        rw [mem_ball, dist_eq_norm]
        linarith
      obtain ⟨-, h2, h3, h4, h5⟩ := hx₁
      exact ⟨(hflat.symm.subset ⟨h0.le, hxb⟩).1, h0.ge, h2, h3, h4, h5⟩
  have hBfX : X ∩ C ⊆ frontier X := by
    intro x hx
    obtain ⟨hxb, h0⟩ := hXC x hx
    refine ⟨subset_closure hx.1, ?_⟩
    have hnn : 0 < inner ℝ n n := real_inner_self_pos.mpr hn0
    have hdx : 0 < ρ - dist x a := sub_pos.mpr (mem_ball.mp hxb)
    refine notMem_interior_of_forall_add_smul (v := n) (ε₀ := (ρ - dist x a) / (‖n‖ + 1))
      (div_pos hdx (by positivity)) fun ε hε hεlt hmem => ?_
    have hmemb : x + ε • n ∈ ball a ρ := by
      rw [mem_ball]
      calc dist (x + ε • n) a ≤ dist (x + ε • n) x + dist x a := dist_triangle _ _ _
        _ = ε * ‖n‖ + dist x a := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
        _ < ρ := by
          rw [lt_div_iff₀ (by positivity)] at hεlt
          nlinarith [norm_nonneg n]
    have hle := (hflat.subset ⟨hmem, hmemb⟩).1
    change inner ℝ n (x + ε • n - a) ≤ 0 at hle
    have : x + ε • n - a = (x - a) + ε • n := by abel
    rw [this, inner_add_right, h0, real_inner_smul_right] at hle
    nlinarith
  have hBfC : X ∩ C ⊆ frontier C := fun x hx =>
    ⟨subset_closure hx.2, notMem_interior_thinPrism hn0 (hXC x hx).2⟩
  have hunion := isPLBall_union_of_inter_isPLBall_two hX hCball (hXCeq ▸ hB2) hBfX hBfC
  refine ⟨C, hC, hCV, fun x hx => hx.2.1, hint, hunion, ?_, ?_⟩
  · obtain ⟨ρ₁, hρ₁, hρ₁C⟩ := exists_ball_subset_thinPrism (n' := n') he₁ he₂ hn₁ hn₂ hn hL0
    refine ⟨min ρw ρ₁, lt_min hρw hρ₁, ?_⟩
    ext x
    constructor
    · rintro ⟨hx | hx, hxb⟩
      · exact absurd hx (hρwX (ball_subset_ball (min_le_left _ _) hxb))
      · exact ⟨hx.2.1, hxb⟩
    · rintro ⟨hxt, hxb⟩
      exact ⟨Or.inr (hρ₁C x (ball_subset_ball (min_le_right _ _) hxb) hxt), hxb⟩
  · intro m r hmd q hq hqr hbot htop hnhds
    exact mem_interior_thinPrism_of_mem_nhdsWithin he₁ he₂ hn₁ hn₂ he₁₂ hmd hq hqr hbot htop
      hnhds

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem frontier_inter_ball_eq_of_flat {W : Set E3} {b nb : E3} {ρ : ℝ} (hWc : IsClosed W)
    (hnb : nb ≠ 0) (hflat : W ∩ ball b ρ = {x | inner ℝ nb (x - b) ≤ 0} ∩ ball b ρ) :
    frontier W ∩ ball b ρ = {x | inner ℝ nb (x - b) = 0} ∩ ball b ρ := by
  have hcont : Continuous fun x : E3 => inner ℝ nb (x - b) :=
    continuous_const.inner (continuous_id.sub continuous_const)
  ext x
  constructor
  · rintro ⟨hxf, hxb⟩
    have hxW : x ∈ W := hWc.frontier_subset hxf
    have hle := (hflat.subset ⟨hxW, hxb⟩).1
    refine ⟨le_antisymm hle ?_, hxb⟩
    by_contra hlt
    push Not at hlt
    apply hxf.2
    have hO : IsOpen ({y : E3 | inner ℝ nb (y - b) < 0} ∩ ball b ρ) :=
      (isOpen_lt hcont continuous_const).inter isOpen_ball
    refine interior_maximal (t := {y : E3 | inner ℝ nb (y - b) < 0} ∩ ball b ρ)
      (fun y hy => (hflat.symm.subset
      ⟨(show inner ℝ nb (y - b) < 0 from hy.1).le, hy.2⟩).1) hO ⟨hlt, hxb⟩
  · rintro ⟨h0, hxb⟩
    have hxW : x ∈ W := (hflat.symm.subset ⟨h0.le, hxb⟩).1
    refine ⟨⟨subset_closure hxW, ?_⟩, hxb⟩
    have hnn : 0 < inner ℝ nb nb := real_inner_self_pos.mpr hnb
    have hdx : 0 < ρ - dist x b := sub_pos.mpr (mem_ball.mp hxb)
    refine notMem_interior_of_forall_add_smul (v := nb) (ε₀ := (ρ - dist x b) / (‖nb‖ + 1))
      (div_pos hdx (by positivity)) fun ε hε hεlt hmem => ?_
    have hmemb : x + ε • nb ∈ ball b ρ := by
      rw [mem_ball]
      calc dist (x + ε • nb) b ≤ dist (x + ε • nb) x + dist x b := dist_triangle _ _ _
        _ = ε * ‖nb‖ + dist x b := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
        _ < ρ := by
          rw [lt_div_iff₀ (by positivity)] at hεlt
          nlinarith [norm_nonneg nb]
    have hle := (hflat.subset ⟨hmem, hmemb⟩).1
    change inner ℝ nb (x + ε • nb - b) ≤ 0 at hle
    have : x + ε • nb - b = (x - b) + ε • nb := by abel
    rw [this, inner_add_right, h0, real_inner_smul_right] at hle
    nlinarith

theorem exists_mem_frontier_eq_sub_smul {W : Set E3} {u d : E3}
    (hWb : Bornology.IsBounded W) (hWc : IsClosed W) (hu : u ∈ W) (hd : d ≠ 0) :
    ∃ f ∈ frontier W, ∃ t : ℝ, 0 ≤ t ∧ f = u - t • d := by
  exact DifferentialGeometry.Topology.MetricSpace.exists_mem_frontier_eq_sub_smul hWb hWc hu hd

theorem frontier_inter_interior_nonempty_of_subset_ball {W Q : Set E3} {b : E3} {ρ : ℝ}
    (hW : IsPLBall 3 W) (hQc : IsClosed Q) (hQint : (interior W ∩ interior Q).Nonempty)
    (hWQ : frontier W ∩ Q ⊆ ball b ρ) (hf : ∃ f ∈ frontier W, f ∉ ball b ρ) :
    (frontier Q ∩ interior W).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hdim : Module.finrank ℝ E3 = 2 + 1 := by simp
  have hconn := (hW.isConnected_interior_of_finrank hdim).isPreconnected
  have hsub : interior W ⊆ interior Q ∪ Qᶜ := by
    intro x hx
    by_cases hxQ : x ∈ Q
    · left
      by_contra hint
      have : x ∈ frontier Q ∩ interior W := ⟨⟨subset_closure hxQ, hint⟩, hx⟩
      rw [hne] at this
      exact this
    · exact Or.inr hxQ
  have hWQ' : interior W ⊆ interior Q := IsPreconnected.subset_left_of_subset_union
    isOpen_interior hQc.isOpen_compl (disjoint_compl_right.mono_left interior_subset) hsub
    hQint hconn
  have hWsub : W ⊆ Q := by
    rw [← hW.closure_interior_of_finrank hdim]
    exact closure_minimal (hWQ'.trans interior_subset) hQc
  obtain ⟨f, hfW, hfb⟩ := hf
  exact hfb (hWQ ⟨hfW, hWsub (hW.isPolyhedron.isClosed.frontier_subset hfW)⟩)

theorem notMem_of_flat_of_mem_segment {W : Set E3} {u v b nb : E3} {ρ : ℝ} (hWc : IsClosed W)
    (hρ : 0 < ρ) (hflat : W ∩ ball b ρ = {x | inner ℝ nb (x - b) ≤ 0} ∩ ball b ρ)
    (hb : b ∈ openSegment ℝ u v) (hnb : 0 < inner ℝ nb (v - u))
    (hsegW : ∀ x ∈ segment ℝ u v, x ∈ frontier W → x = b) : v ∉ W := by
  rw [openSegment_eq_image'] at hb
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hb
  set b := u + s • (v - u) with hbdef
  have hvb : v - b = (1 - s) • (v - u) := by rw [hbdef, sub_smul, one_smul]; abel
  set A := (fun t : ℝ => b + t • (v - b)) '' Ioc 0 1 with hA
  have hAc : IsPreconnected A := isPreconnected_Ioc.image _ (by fun_prop)
  have hAseg : A ⊆ segment ℝ u v := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [segment_eq_image']
    refine ⟨s + t * (1 - s), ⟨by nlinarith, by nlinarith⟩, ?_⟩
    change u + (s + t * (1 - s)) • (v - u) = b + t • (v - b)
    rw [hvb, hbdef, smul_smul, add_smul, add_assoc]
  have hAdisj : Disjoint A (frontier W) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩ hf
    have heq := hsegW _ (hAseg ⟨t, ⟨ht0, ht1⟩, rfl⟩) hf
    have hne : t • (v - b) ≠ 0 := by
      rw [hvb, smul_smul]
      refine smul_ne_zero (by nlinarith) ?_
      intro h0
      rw [h0, inner_zero_right] at hnb
      exact lt_irrefl _ hnb
    exact hne (add_eq_left.mp heq)
  have hvb0 : 0 < inner ℝ nb (v - b) := by
    rw [hvb, real_inner_smul_right]
    exact mul_pos (by linarith) hnb
  have hvbn : 0 < ‖v - b‖ := norm_pos_iff.mpr (by
    intro h0
    rw [h0, inner_zero_right] at hvb0
    exact lt_irrefl _ hvb0)
  set t := min 1 (ρ / (2 * ‖v - b‖)) with ht
  have ht0 : 0 < t := lt_min one_pos (div_pos hρ (by positivity))
  have hpA : b + t • (v - b) ∈ A := ⟨t, ⟨ht0, min_le_left _ _⟩, rfl⟩
  have hpW : b + t • (v - b) ∉ W := by
    intro hpW
    have hpb : b + t • (v - b) ∈ ball b ρ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht0]
      calc t * ‖v - b‖ ≤ ρ / (2 * ‖v - b‖) * ‖v - b‖ := by
            gcongr
            exact min_le_right _ _
        _ < ρ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
    have hle := (hflat.subset ⟨hpW, hpb⟩).1
    change inner ℝ nb (b + t • (v - b) - b) ≤ 0 at hle
    rw [add_sub_cancel_left, real_inner_smul_right] at hle
    nlinarith
  rcases subset_interior_or_subset_compl_of_disjoint_frontier hWc hAc hAdisj with hAW | hAW
  · exact absurd (interior_subset (hAW hpA)) hpW
  · have hvA : v ∈ A := ⟨1, ⟨one_pos, le_rfl⟩, by simp⟩
    exact hAW hvA

theorem isPolyhedralSphere_of_isPLSphere_one {S : Set E3} (hS : IsPLSphere 1 S) :
    IsPolyhedralSphere (n := 3) 1 S := by
  have h := isPolyhedralSphere_chart_symm_image
    (chartAt (EuclideanSpace ℝ (Fin 3)) (0 : EuclideanSpace ℝ (Fin 3)))
    (chart_mem_atlas _ _) hS (by rw [chartAt_self_eq]; exact subset_univ S)
  simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.refl_apply, image_id] using h

theorem isPLBall_sdiff_interior_union_prism {W Y V : Set E3} {u v b nY nb : E3} {ρY ρb : ℝ}
    (hW : IsPLBall 3 W) (hY : IsPLBall 3 Y) (hYW : Y ⊆ interior W) (hρY : 0 < ρY)
    (hflatY : Y ∩ ball u ρY = {x | inner ℝ nY (x - u) ≤ 0} ∩ ball u ρY) (hρb : 0 < ρb)
    (hflatW : W ∩ ball b ρb = {x | inner ℝ nb (x - b) ≤ 0} ∩ ball b ρb)
    (hb : b ∈ openSegment ℝ u v) (hnY : 0 < inner ℝ nY (v - u)) (hnb : 0 < inner ℝ nb (v - u))
    (hsegY : ∀ x ∈ segment ℝ u v, x ≠ u → x ∉ Y)
    (hsegW : ∀ x ∈ segment ℝ u v, x ∈ frontier W → x = b)
    (hV : IsOpen V) (hsegV : segment ℝ u v ⊆ V) :
    ∃ C : Set E3, IsCompact C ∧ C ⊆ V ∧ IsPLBall 3 (W \ interior (Y ∪ C)) := by
  have hWc : IsClosed W := hW.isPolyhedron.isClosed
  have hYc : IsCompact Y := hY.isPolyhedron.isCompact
  have hnb0 : nb ≠ 0 := by
    rintro rfl
    rw [inner_zero_left] at hnb
    exact lt_irrefl _ hnb
  have hvu : v - u ≠ 0 := by
    intro h0
    rw [h0, inner_zero_right] at hnb
    exact lt_irrefl _ hnb
  have hb' := hb
  rw [openSegment_eq_image'] at hb'
  obtain ⟨s₀, ⟨hs0, hs1⟩, hbeq⟩ := hb'
  have hfrW := frontier_inter_ball_eq_of_flat hWc hnb0 hflatW
  have hbW : b ∈ frontier W :=
    (hfrW.symm.subset ⟨by simp, mem_ball_self hρb⟩).1
  have hbY : b ∉ Y := fun h => hbW.2 (hYW h)
  obtain ⟨rY, hrY, hrYsub⟩ := Metric.isOpen_iff.mp hYc.isClosed.isOpen_compl b hbY
  have hbu : b - u = s₀ • (v - u) := by rw [← hbeq, add_sub_cancel_left]
  have hdub : dist u b = s₀ * ‖v - u‖ := by
    rw [dist_comm, dist_eq_norm, hbu, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
  have hvun : 0 < ‖v - u‖ := norm_pos_iff.mpr hvu
  have hnYb : 0 < inner ℝ nY (b - u) := by
    rw [hbu, real_inner_smul_right]
    exact mul_pos hs0 hnY
  set ρ₁ := min (min ρb (rY / 2))
    (min (s₀ * ‖v - u‖ / 2) (inner ℝ nY (b - u) / (2 * ‖nY‖ + 1))) with hρ₁def
  have hρ₁ : 0 < ρ₁ := lt_min (lt_min hρb (half_pos hrY))
    (lt_min (half_pos (mul_pos hs0 hvun)) (div_pos hnYb (by positivity)))
  have hρ₁b : ρ₁ ≤ ρb := (min_le_left _ _).trans (min_le_left _ _)
  have hρ₁Y : ρ₁ ≤ rY / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ₁u : ρ₁ ≤ s₀ * ‖v - u‖ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ₁n : ρ₁ ≤ inner ℝ nY (b - u) / (2 * ‖nY‖ + 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  set P := {x : E3 | innerₗ E3 nb x = inner ℝ nb b} with hPdef
  have hPc : IsClosed P := isClosed_eq (innerₗ E3 nb).continuous_of_finiteDimensional
    continuous_const
  set V' := V ∩ (frontier W \ ball b ρ₁)ᶜ ∩ (P \ ball b ρ₁)ᶜ with hV'
  have hV'o : IsOpen V' :=
    (hV.inter (isClosed_frontier.sdiff isOpen_ball).isOpen_compl).inter
      (hPc.sdiff isOpen_ball).isOpen_compl
  have hsegP : ∀ x ∈ segment ℝ u v, x ∈ P → x = b := by
    intro x hx hxP
    rw [segment_eq_image'] at hx
    obtain ⟨t, -, rfl⟩ := hx
    change inner ℝ nb (u + t • (v - u)) = inner ℝ nb b at hxP
    rw [← hbeq, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right] at hxP
    have ht : t = s₀ := mul_right_cancel₀ hnb.ne' (add_left_cancel hxP)
    rw [ht, hbeq]
  have hsegV' : segment ℝ u v ⊆ V' := by
    intro x hx
    refine ⟨⟨hsegV hx, fun h => h.2 ?_⟩, fun h => h.2 ?_⟩
    · rw [hsegW x hx h.1]
      exact mem_ball_self hρ₁
    · rw [hsegP x hx h.1]
      exact mem_ball_self hρ₁
  obtain ⟨C, hCpoly, hCV', -, hCint, hQ, ⟨ρ', hρ', hflatQ⟩, hsec⟩ :=
    exists_isPLBall_union_prism hY hρY hflatY hnY hnb hsegY hV'o hsegV'
  have hQc : IsClosed (Y ∪ C) := hQ.isPolyhedron.isClosed
  have hCball : ∀ x ∈ C, x ∈ frontier W → x ∈ ball b ρ₁ := by
    intro x hx hxW
    by_contra hxb
    exact (hCV' hx).1.2 ⟨hxW, hxb⟩
  have hCP : ∀ x ∈ C, x ∈ P → x ∈ ball b ρ₁ := by
    intro x hx hxP
    by_contra hxb
    exact (hCV' hx).2 ⟨hxP, hxb⟩
  have hℓ : innerₗ E3 nb ≠ 0 := by
    intro h
    have h' := congrArg (fun f : E3 →ₗ[ℝ] ℝ => f (v - u)) h
    simp only [innerₗ_apply_apply, LinearMap.zero_apply] at h'
    exact hnb.ne' h'
  have hbC : b ∈ interior C := hCint hb
  obtain ⟨g, hg⟩ := hCpoly.isPLBall_inter_fiber (n := 2) (by simp) (innerₗ E3 nb) hℓ
    (r := inner ℝ nb b) ⟨b, hbC, rfl⟩
  have hWQ : frontier W ∩ (Y ∪ C) = C ∩ P := by
    ext x
    constructor
    · rintro ⟨hxW, hxY | hxC⟩
      · exact absurd (hYW hxY) hxW.2
      · have hxb := hCball x hxC hxW
        have h0 := (hfrW.subset ⟨hxW, ball_subset_ball hρ₁b hxb⟩).1
        change inner ℝ nb (x - b) = 0 at h0
        refine ⟨hxC, ?_⟩
        change inner ℝ nb x = inner ℝ nb b
        rw [inner_sub_right] at h0
        exact sub_eq_zero.mp h0
    · rintro ⟨hxC, hxP⟩
      have hxb := hCP x hxC hxP
      have h0 : inner ℝ nb (x - b) = 0 := by
        change inner ℝ nb x = inner ℝ nb b at hxP
        rw [inner_sub_right, hxP, sub_self]
      exact ⟨(hfrW.symm.subset ⟨h0, ball_subset_ball hρ₁b hxb⟩).1, Or.inr hxC⟩
  have hintQ : ∀ q ∈ ball b ρ₁, q ∈ interior (Y ∪ C) → q ∈ interior C := by
    intro q hq hqQ
    rw [mem_interior_iff_mem_nhds] at hqQ ⊢
    refine Filter.mem_of_superset (Filter.inter_mem hqQ (ball_mem_nhds q hρ₁)) ?_
    rintro y ⟨hyQ | hyC, hyb⟩
    · exfalso
      apply hrYsub _ hyQ
      rw [mem_ball] at hq hyb ⊢
      linarith only [hq, hyb, dist_triangle y q b, hρ₁Y]
    · exact hyC
  have hiff : ∀ q ∈ C ∩ P, (C ∩ P ∈ 𝓝[P] q ↔ q ∉ g '' stdSimplexBoundary (1 + 1)) := fun q hq =>
    hg.mem_nhdsWithin_fiber_iff_notMem_image_boundary (n := 1) (by simp) (innerₗ E3 nb) hℓ
      inter_subset_right hq
  have hcirc : frontier W ∩ frontier (Y ∪ C) = g '' stdSimplexBoundary 2 := by
    ext q
    constructor
    · rintro ⟨hqW, hqQ⟩
      have hqS : q ∈ C ∩ P := hWQ.subset ⟨hqW, hQc.frontier_subset hqQ⟩
      have hqb := hCP q hqS.1 hqS.2
      have hqC : q ∉ interior C := fun h => hqQ.2 (interior_mono subset_union_right h)
      by_contra hnot
      apply hqC
      have hnhds := ((hiff q hqS).mpr hnot)
      have hqr : inner ℝ nb q = inner ℝ nb b := hqS.2
      have hbot : 0 < inner ℝ nY (q - u) := by
        have hsplit : inner ℝ nY (q - u) = inner ℝ nY (b - u) + inner ℝ nY (q - b) := by
          rw [← inner_add_right]
          congr 1
          abel
        have h1 := abs_real_inner_le_norm nY (q - b)
        have h2 : ‖q - b‖ < ρ₁ := by rw [← dist_eq_norm]; exact hqb
        have h3 : ‖nY‖ * ‖q - b‖ ≤ ‖nY‖ * (inner ℝ nY (b - u) / (2 * ‖nY‖ + 1)) :=
          mul_le_mul_of_nonneg_left (h2.le.trans hρ₁n) (norm_nonneg nY)
        have h4 : ‖nY‖ * (inner ℝ nY (b - u) / (2 * ‖nY‖ + 1)) < inner ℝ nY (b - u) := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          calc
            ‖nY‖ * inner ℝ nY (b - u) < (2 * ‖nY‖ + 1) * inner ℝ nY (b - u) :=
              mul_lt_mul_of_pos_right (by linarith only [norm_nonneg nY]) hnYb
            _ = _ := mul_comm _ _
        have h5 := neg_abs_le (inner ℝ nY (q - b))
        linarith only [hsplit, h1, h3, h4, h5]
      have htop : inner ℝ nb (q - v) < 0 := by
        have hvb : v - b = (1 - s₀) • (v - u) := by
          have h' : v - b = (v - u) - (b - u) := by abel
          rw [h', hbu, sub_smul, one_smul]
        have : inner ℝ nb (q - v) = -((1 - s₀) * inner ℝ nb (v - u)) := by
          rw [inner_sub_right, hqr, ← neg_sub, ← inner_sub_right, hvb, real_inner_smul_right]
        rw [this]
        exact neg_lt_zero.mpr (mul_pos (sub_pos.mpr hs1) hnb)
      exact hsec nb (inner ℝ nb b) hnb.ne' q hqS.1 hqr hbot htop hnhds
    · intro hq
      have hqS : q ∈ C ∩ P := by
        rw [← hg.image_eq]
        exact image_mono (fun x hx => by exact hx.1) hq
      have hnot : ¬ (C ∩ P ∈ 𝓝[P] q) := fun h => (hiff q hqS).mp h hq
      have hqC : q ∉ interior C := fun h =>
        hnot (by rw [inter_comm]; exact inter_mem_nhdsWithin P (mem_interior_iff_mem_nhds.mp h))
      have hqb := hCP q hqS.1 hqS.2
      have hqW := (hWQ.symm.subset hqS)
      exact ⟨hqW.1, subset_closure hqW.2, fun h => hqC (hintQ q hqb h)⟩
  have hsph : IsPLSphere 1 (g '' stdSimplexBoundary 2) :=
    ⟨g, hg.restrict isPolyhedron_stdSimplexBoundary_two fun x hx => hx.1⟩
  have huY : u ∈ Y := (hflatY.symm.subset ⟨by simp, mem_ball_self hρY⟩).1
  have hin : (frontier (Y ∪ C) ∩ interior W).Nonempty := by
    refine frontier_inter_interior_nonempty_of_subset_ball hW hQc ?_
      (fun x hx => hCP x ((hWQ.subset hx).1) ((hWQ.subset hx).2)) ?_
    · obtain ⟨y, hy⟩ := hY.interior_nonempty
      exact ⟨y, hYW (interior_subset hy), interior_mono subset_union_left hy⟩
    · obtain ⟨f, hf, t, ht, rfl⟩ := exists_mem_frontier_eq_sub_smul
        hW.isPolyhedron.isCompact.isBounded hWc (interior_subset (hYW huY)) hvu
      refine ⟨_, hf, fun hfb => ?_⟩
      rw [mem_ball, dist_eq_norm] at hfb
      have heq : u - t • (v - u) - b = -((t + s₀) • (v - u)) := by
        have h' : u - t • (v - u) - b = -(t • (v - u) + (b - u)) := by abel
        rw [h', hbu, add_smul]
      rw [heq, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (add_pos_of_nonneg_of_pos ht hs0)] at hfb
      have hle : s₀ * ‖v - u‖ ≤ (t + s₀) * ‖v - u‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ht) hvun.le
      exact (not_lt_of_ge hle)
        (hfb.trans (hρ₁u.trans_lt (half_lt_self (mul_pos hs0 hvun))))
  have hvW : v ∉ W := notMem_of_flat_of_mem_segment hWc hρb hflatW hb hnb hsegW
  have hvQ : v ∈ frontier (Y ∪ C) := by
    have hvQ' : v ∈ Y ∪ C := (hflatQ.symm.subset ⟨by simp, mem_ball_self hρ'⟩).1
    refine ⟨subset_closure hvQ', notMem_interior_of_forall_add_smul (v := nb)
      (ε₀ := ρ' / (‖nb‖ + 1)) (div_pos hρ' (by positivity)) fun ε hε hεlt hmem => ?_⟩
    have hnn : 0 < inner ℝ nb nb := real_inner_self_pos.mpr hnb0
    have hmb : v + ε • nb ∈ ball v ρ' := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hε]
      rw [lt_div_iff₀ (by positivity)] at hεlt
      nlinarith only [hεlt, hε]
    have hle := (hflatQ.subset ⟨hmem, hmb⟩).1
    change inner ℝ nb (v + ε • nb - v) ≤ 0 at hle
    rw [add_sub_cancel_left, real_inner_smul_right] at hle
    exact (not_le_of_gt (mul_pos hε hnn)) hle
  have hcap := IsPLCellOn.sdiff_interior_of_frontier_inter (M := E3) hW.isPLCellOn_frontier
    hQ.isPLCellOn_frontier (isPolyhedralSphere_of_isPLSphere_one hsph) hcirc hin
    fun h => hvW (h hvQ)
  exact ⟨C, hCpoly.isCompact, fun x hx => (hCV' hx).1.1, hcap.1.isPLBall_three⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem isCompact_segment_euclidean (a b : E3) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image']
  exact isCompact_Icc.image (by fun_prop)

theorem exists_isPLBall_union_prismChain (k : ℕ) :
    ∀ {Y O : Set E3} {u ν : ℕ → E3} {ρ : ℝ}, IsPLBall 3 Y → 0 < ρ →
      Y ∩ ball (u 0) ρ = {x | inner ℝ (ν 0) (x - u 0) ≤ 0} ∩ ball (u 0) ρ → IsOpen O →
      (∀ j < k, segment ℝ (u j) (u (j + 1)) ⊆ O) →
      (∀ j ≤ k, 0 < inner ℝ (ν j) (u (j + 1) - u j)) →
      (∀ j < k, 0 < inner ℝ (ν (j + 1)) (u (j + 1) - u j)) →
      (∀ j ≤ k, ∀ x ∈ segment ℝ (u j) (u (j + 1)), x ∈ Y → x = u 0) →
      (∀ i j, j ≤ k → i + 1 < j →
        Disjoint (segment ℝ (u i) (u (i + 1))) (segment ℝ (u j) (u (j + 1)))) →
      (∀ j < k, segment ℝ (u j) (u (j + 1)) ∩ segment ℝ (u (j + 1)) (u (j + 2)) ⊆
        {u (j + 1)}) →
      ∃ N : Set E3, IsCompact N ∧ N ⊆ O ∧ IsPLBall 3 (Y ∪ N) ∧
        (∃ ρ' > 0, (Y ∪ N) ∩ ball (u k) ρ' =
          {x | inner ℝ (ν k) (x - u k) ≤ 0} ∩ ball (u k) ρ') ∧
        ∀ x ∈ segment ℝ (u k) (u (k + 1)), x ∈ Y ∪ N → x = u k := by
  induction k with
  | zero =>
    intro Y O u ν ρ hY hρ hflat _ _ _ _ hYA _ _
    refine ⟨∅, isCompact_empty, empty_subset _, by rwa [union_empty], ⟨ρ, hρ, by
      rwa [union_empty]⟩, fun x hx hxY => hYA 0 le_rfl x hx ?_⟩
    rwa [union_empty] at hxY
  | succ k ih =>
    intro Y O u ν ρ hY hρ hflat hO hsegO hν hν' hYA hdisj hadj
    set A := ⋃ j ∈ Finset.Icc 2 (k + 1), segment ℝ (u j) (u (j + 1)) with hA
    have hAc : IsClosed A :=
      (Finset.Icc 2 (k + 1)).finite_toSet.isClosed_biUnion fun j _ =>
        (isCompact_segment_euclidean _ _).isClosed
    have hseg0A : Disjoint (segment ℝ (u 0) (u 1)) A := by
      refine Set.disjoint_left.mpr fun x hx hxA => ?_
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxA
      rw [Finset.mem_Icc] at hj
      exact Set.disjoint_left.mp (hdisj 0 j hj.2 (by omega)) hx hxj
    have hu01 : u 1 ≠ u 0 := by
      intro h
      have := hν 0 (Nat.zero_le _)
      rw [zero_add, h, sub_self, inner_zero_right] at this
      exact lt_irrefl _ this
    have hsegY : ∀ x ∈ segment ℝ (u 0) (u 1), x ≠ u 0 → x ∉ Y := fun x hx hne hxY =>
      hne (hYA 0 (Nat.zero_le _) x hx hxY)
    have hV : IsOpen (O ∩ Aᶜ) := hO.inter hAc.isOpen_compl
    have hsegV : segment ℝ (u 0) (u 1) ⊆ O ∩ Aᶜ := fun x hx =>
      ⟨hsegO 0 (Nat.succ_pos _) hx, Set.disjoint_left.mp hseg0A hx⟩
    obtain ⟨C, hCpoly, hCV, hCtop, -, hQ, ⟨ρ', hρ', hflat'⟩, -⟩ :=
      exists_isPLBall_union_prism hY hρ hflat (hν 0 (Nat.zero_le _))
        (hν' 0 (Nat.succ_pos _)) hsegY hV hsegV
    have hν1 : 0 < inner ℝ (ν 1) (u 2 - u 1) := hν 1 (by omega)
    have hYA' : ∀ j ≤ k, ∀ x ∈ segment ℝ (u (j + 1)) (u (j + 1 + 1)), x ∈ Y ∪ C → x = u 1 := by
      intro j hj x hx hxYC
      change x ∈ segment ℝ (u (j + 1)) (u (j + 1 + 1)) at hx
      rcases hxYC with hxY | hxC
      · exfalso
        have hx0 := hYA (j + 1) (by omega) x hx hxY
        rw [hx0] at hx
        rcases Nat.eq_zero_or_pos j with hj0 | hj0
        · subst hj0
          have h01 := hadj 0 (Nat.succ_pos _) ⟨left_mem_segment ℝ _ _, hx⟩
          exact hu01 (mem_singleton_iff.mp h01).symm
        · exact Set.disjoint_left.mp (hdisj 0 (j + 1) (by omega) (by omega))
            (left_mem_segment ℝ _ _) hx
      · rcases Nat.eq_zero_or_pos j with hj0 | hj0
        · subst hj0
          change x ∈ segment ℝ (u 1) (u 2) at hx
          rw [segment_eq_image'] at hx
          obtain ⟨t, ⟨ht0, -⟩, rfl⟩ := hx
          have hle : inner ℝ (ν 1) (u 1 + t • (u 2 - u 1) - u 1) ≤ 0 := hCtop hxC
          rw [add_sub_cancel_left, real_inner_smul_right] at hle
          have ht : t = 0 := le_antisymm (by nlinarith) ht0
          change u 1 + t • (u 2 - u 1) = u (0 + 1)
          rw [ht, zero_smul, add_zero]
        · exfalso
          have hxA : x ∈ A :=
            mem_iUnion₂.mpr ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hx⟩
          exact (hCV hxC).2 hxA
    obtain ⟨N', hN'c, hN'O, hN'ball, hN'flat, hN'seg⟩ :=
      ih (Y := Y ∪ C) (O := O) (u := fun j => u (j + 1)) (ν := fun j => ν (j + 1)) hQ hρ'
        hflat' hO (fun j hj => hsegO (j + 1) (by omega)) (fun j hj => hν (j + 1) (by omega))
        (fun j hj => hν' (j + 1) (by omega)) hYA'
        (fun i j hj hij => hdisj (i + 1) (j + 1) (by omega) (by omega))
        (fun j hj => hadj (j + 1) (by omega))
    refine ⟨C ∪ N', hCpoly.isCompact.union hN'c, union_subset (fun x hx => (hCV hx).1) hN'O,
      by rwa [← union_assoc], ?_, ?_⟩
    · rwa [← union_assoc]
    · intro x hx hxN
      rw [← union_assoc] at hxN
      exact hN'seg x hx hxN

theorem isPLBall_sdiff_interior_union_prismChain {X W O : Set E3} {u ν : ℕ → E3} {m : ℕ}
    {b nb : E3} {ρ ρb : ℝ} (hX : IsPLBall 3 X) (hW : IsPLBall 3 W) (hXW : X ⊆ interior W)
    (hO : IsOpen O) (hρ : 0 < ρ)
    (hflatX : X ∩ ball (u 0) ρ = {x | inner ℝ (ν 0) (x - u 0) ≤ 0} ∩ ball (u 0) ρ)
    (hρb : 0 < ρb) (hflatW : W ∩ ball b ρb = {x | inner ℝ nb (x - b) ≤ 0} ∩ ball b ρb)
    (hsegO : ∀ j ≤ m, segment ℝ (u j) (u (j + 1)) ⊆ O)
    (hsegW' : ∀ j < m, segment ℝ (u j) (u (j + 1)) ⊆ interior W)
    (hb : b ∈ openSegment ℝ (u m) (u (m + 1)))
    (hsegW : ∀ x ∈ segment ℝ (u m) (u (m + 1)), x ∈ frontier W → x = b)
    (hν : ∀ j ≤ m, 0 < inner ℝ (ν j) (u (j + 1) - u j))
    (hν' : ∀ j < m, 0 < inner ℝ (ν (j + 1)) (u (j + 1) - u j))
    (hnb : 0 < inner ℝ nb (u (m + 1) - u m))
    (hXA : ∀ j ≤ m, ∀ x ∈ segment ℝ (u j) (u (j + 1)), x ∈ X → x = u 0)
    (hdisj : ∀ i j, j ≤ m → i + 1 < j →
      Disjoint (segment ℝ (u i) (u (i + 1))) (segment ℝ (u j) (u (j + 1))))
    (hadj : ∀ j < m, segment ℝ (u j) (u (j + 1)) ∩ segment ℝ (u (j + 1)) (u (j + 2)) ⊆
      {u (j + 1)}) :
    ∃ N : Set E3, IsCompact N ∧ N ⊆ O ∧ IsPLBall 3 (W \ interior (X ∪ N)) := by
  obtain ⟨N, hNc, hNO, hNball, ⟨ρ', hρ', hflat'⟩, hNseg⟩ :=
    exists_isPLBall_union_prismChain m hX hρ hflatX (hO.inter isOpen_interior)
      (fun j hj x hx => ⟨hsegO j hj.le hx, hsegW' j hj hx⟩) hν hν' hXA hdisj hadj
  have hYW : X ∪ N ⊆ interior W := union_subset hXW fun x hx => (hNO hx).2
  obtain ⟨C, hCc, hCO, hball⟩ := isPLBall_sdiff_interior_union_prism hW hNball hYW hρ' hflat'
    hρb hflatW hb (hν m le_rfl) hnb (fun x hx hne hxY => hne (hNseg x hx hxY)) hsegW hO
    (hsegO m le_rfl)
  refine ⟨N ∪ C, hNc.union hCc, union_subset (fun x hx => (hNO hx).1) hCO, ?_⟩
  rwa [← union_assoc]

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_mem_forall_notMem_of_finite {𝒮 : Set (Set E3)} (h𝒮 : 𝒮.Finite)
    (hcl : ∀ B ∈ 𝒮, IsClosed B) (hint : ∀ B ∈ 𝒮, interior B = ∅) {O : Set E3} (hO : IsOpen O)
    (hne : O.Nonempty) : ∃ x ∈ O, ∀ B ∈ 𝒮, x ∉ B := by
  classical
  have hZ : interior (⋃₀ 𝒮) = ∅ := by
    have hSc : IsClosed (⋃₀ 𝒮) := h𝒮.isClosed_sUnion hcl
    have hnow : IsNowhereDense (⋃₀ 𝒮) := by
      let _ : Finite 𝒮 := h𝒮.to_subtype
      have := IsNowhereDense.iUnion (f := fun B : 𝒮 => (B : Set E3)) (fun B => by
        rw [IsClosed.isNowhereDense_iff (hcl B B.2)]
        exact hint B B.2)
      simpa [Set.sUnion_eq_iUnion] using this
    rwa [IsNowhereDense, hSc.closure_eq] at hnow
  by_contra hno
  push Not at hno
  obtain ⟨x, hx⟩ := hne
  have hsub : O ⊆ ⋃₀ 𝒮 := fun y hy => by
    obtain ⟨B, hB, hyB⟩ := hno y hy
    exact ⟨B, hB, hyB⟩
  have := interior_maximal hsub hO hx
  rw [hZ] at this
  exact this

theorem interior_affineSpan_eq_empty {s : Finset E3} (hs : s.card ≤ 3) :
    interior (affineSpan ℝ (s : Set E3) : Set E3) = ∅ := by
  classical
  rcases s.eq_empty_or_nonempty with h0 | hpos
  · subst h0
    simp
  have hsne : affineSpan ℝ (s : Set E3) ≠ ⊤ := by
    intro htop
    have hdir := congrArg AffineSubspace.direction htop
    rw [direction_affineSpan, AffineSubspace.direction_top] at hdir
    have hfin := congrArg (fun S : Submodule ℝ E3 => Module.finrank ℝ S) hdir
    simp only [finrank_top, finrank_euclideanSpace_fin] at hfin
    obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 := ⟨s.card - 1, by
      have := Finset.card_pos.mpr hpos
      omega⟩
    have hle := finrank_vectorSpan_image_finset_le ℝ (id : E3 → E3) s hn
    rw [Finset.image_id] at hle
    omega
  exact AffineSubspace.interior_eq_empty hsne

theorem interior_setOf_inner_eq_eq_empty {n : E3} (hn : n ≠ 0) (c : ℝ) :
    interior {x : E3 | inner ℝ n x = c} = ∅ := by
  classical
  let p : E3 := (c / ‖n‖ ^ 2) • n
  have hp : inner ℝ n p = c := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)]
  let L : E3 →ₗ[ℝ] ℝ := innerₗ E3 n
  have hker : LinearMap.ker L ≠ ⊤ := by
    intro htop
    have hnker : n ∈ LinearMap.ker L := by rw [htop]; exact Submodule.mem_top
    rw [LinearMap.mem_ker] at hnker
    exact hn (by simpa [L, innerₗ_apply_apply] using hnker)
  have hs : AffineSubspace.mk' p (LinearMap.ker L) ≠ ⊤ := by
    intro htop
    apply hker
    have := congrArg AffineSubspace.direction htop
    simpa using this
  have hset : {x : E3 | inner ℝ n x = c} =
      (AffineSubspace.mk' p (LinearMap.ker L) : Set E3) := by
    ext x
    change inner ℝ n x = c ↔ x - p ∈ LinearMap.ker L
    change inner ℝ n x = c ↔ inner ℝ n (x - p) = 0
    rw [inner_sub_right, hp, sub_eq_zero]
  rw [hset]
  exact AffineSubspace.interior_eq_empty hs

theorem notMem_segment_of_notMem_affineSpan {u v e : E3} (hue : u ≠ e)
    (hv : v ∉ affineSpan ℝ ({u, e} : Set E3)) : e ∉ segment ℝ u v := by
  intro he
  rw [segment_eq_image'] at he
  obtain ⟨t, ⟨ht0, -⟩, heq⟩ := he
  rcases ht0.lt_or_eq with htpos | htz
  · apply hv
    have hv' : v = AffineMap.lineMap u e (1 / t) := by
      rw [AffineMap.lineMap_apply_module', ← heq]
      rw [add_sub_cancel_left, smul_smul, one_div, inv_mul_cancel₀ htpos.ne', one_smul]
      abel
    rw [hv']
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · subst htz
    simp only [zero_smul, add_zero] at heq
    exact hue heq

theorem disjoint_segment_of_notMem_affineSpan {u v e₁ e₂ : E3}
    (hu : u ∉ affineSpan ℝ ({e₁, e₂} : Set E3))
    (hv : v ∉ affineSpan ℝ ({u, e₁, e₂} : Set E3)) :
    Disjoint (segment ℝ u v) (segment ℝ e₁ e₂) := by
  refine Set.disjoint_left.mpr fun x hxuv hxe => ?_
  have hxA : x ∈ affineSpan ℝ ({e₁, e₂} : Set E3) :=
    convexHull_subset_affineSpan _ (by rw [convexHull_pair]; exact hxe)
  rw [segment_eq_image'] at hxuv
  obtain ⟨t, ⟨ht0, -⟩, rfl⟩ := hxuv
  rcases ht0.lt_or_eq with htpos | htz
  · apply hv
    have hsub : affineSpan ℝ ({e₁, e₂} : Set E3) ≤ affineSpan ℝ ({u, e₁, e₂} : Set E3) :=
      affineSpan_mono ℝ (subset_insert _ _)
    have huA : u ∈ affineSpan ℝ ({u, e₁, e₂} : Set E3) :=
      mem_affineSpan ℝ (mem_insert _ _)
    have hv' : v = AffineMap.lineMap u (u + t • (v - u)) (1 / t) := by
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, smul_smul, one_div,
        inv_mul_cancel₀ htpos.ne', one_smul]
      abel
    rw [hv']
    exact AffineMap.lineMap_mem _ huA (hsub hxA)
  · subst htz
    simp only [zero_smul, add_zero] at hxA
    exact hu hxA

theorem card_le_three_of_interior_eq_empty (L : Geometry.SimplicialComplex ℝ E3)
    (hint : interior L.space = ∅) {σ : Finset E3} (hσ : σ ∈ L.faces) : σ.card ≤ 3 := by
  have hind := L.indep hσ
  have hle := hind.card_le_finrank_succ
  have hle2 := (vectorSpan ℝ (range ((↑) : σ → E3))).finrank_le
  rw [Fintype.card_coe] at hle
  rw [finrank_euclideanSpace_fin] at hle2
  by_contra hgt
  have h4 : σ.card = Module.finrank ℝ E3 + 1 := by
    rw [finrank_euclideanSpace_fin]
    omega
  have hne : σ.Nonempty := Finset.card_pos.mp (by omega)
  have hopen := interior_convexHull_eq_openSimplex hind h4
  have hmem : σ.centroid ℝ id ∈ interior L.space :=
    interior_mono (L.convexHull_subset_space hσ) (hopen ▸ centroid_mem_openSimplex hne)
  rw [hint] at hmem
  exact hmem

theorem exists_card_eq_three_inter_ball_subset (L : Geometry.SimplicialComplex ℝ E3)
    [Finite L.faces] (hint : interior L.space = ∅) {p q x : E3} (hx : x ∈ L.space)
    (hxs : x ∈ segment ℝ p q)
    (hedge : ∀ σ ∈ L.faces, σ.card ≤ 2 → Disjoint (segment ℝ p q) (convexHull ℝ (σ : Set E3))) :
    ∃ τ ∈ L.faces, τ.card = 3 ∧ x ∈ convexHull ℝ (τ : Set E3) ∧
      ∃ ρ > 0, L.space ∩ ball x ρ ⊆ convexHull ℝ (τ : Set E3) := by
  classical
  obtain ⟨τ, hτ, hxτ⟩ := exists_face_mem_openSimplex L hx
  have hxτc : x ∈ convexHull ℝ (τ : Set E3) := DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull τ hxτ
  have hτ3 : τ.card = 3 := by
    have hle := card_le_three_of_interior_eq_empty L hint hτ
    by_contra hne
    exact Set.disjoint_left.mp (hedge τ hτ (by omega)) hxs hxτc
  set far := ⋃ σ ∈ {σ ∈ L.faces | x ∉ convexHull ℝ (σ : Set E3)}, convexHull ℝ (σ : Set E3)
    with hfar
  have hfarc : IsClosed far := by
    have hfin : {σ ∈ L.faces | x ∉ convexHull ℝ (σ : Set E3)}.Finite :=
      (Set.toFinite L.faces).subset fun σ hσ => hσ.1
    exact hfin.isClosed_biUnion fun σ _ =>
      (σ.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hxfar : x ∉ far := by
    intro h
    obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.mp h
    exact hσ.2 hxσ
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp hfarc.isOpen_compl x hxfar
  refine ⟨τ, hτ, hτ3, hxτc, ρ, hρ, ?_⟩
  rintro y ⟨hyL, hyb⟩
  obtain ⟨σ, hσ, hyσ⟩ := L.mem_space_iff.mp hyL
  have hxσ : x ∈ convexHull ℝ (σ : Set E3) := by
    by_contra hxσ
    exact hρsub hyb (mem_iUnion₂.mpr ⟨σ, ⟨hσ, hxσ⟩, hyσ⟩)
  have hτσ := face_subset_of_mem_openSimplex_of_mem_convexHull L hτ hσ hxτ hxσ
  have hσ3 := card_le_three_of_interior_eq_empty L hint hσ
  have heq : τ = σ := Finset.eq_of_subset_of_card_le hτσ (by omega)
  rw [heq]
  exact hyσ

theorem inter_ball_eq_of_frontier_subset_plane {X : Set E3} {a n q : E3} {ρ : ℝ}
    (hXc : IsClosed X) (hXcl : closure (interior X) = X) (ha : a ∈ frontier X) (hn : n ≠ 0)
    (hfr : frontier X ∩ ball a ρ ⊆ {x | inner ℝ n (x - a) = 0}) (hq : q ∈ ball a ρ)
    (hqn : 0 < inner ℝ n (q - a)) (hqX : q ∉ X) :
    X ∩ ball a ρ = {x | inner ℝ n (x - a) ≤ 0} ∩ ball a ρ := by
  exact DifferentialGeometry.Topology.MetricSpace.inter_ball_eq_of_frontier_subset_plane
    hXc hXcl ha hn hfr hq hqn hqX

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_generic_polygonal_path {K O₀ O₁ : Set E3} (hK : IsClosed K) (hO₀ : IsOpen O₀)
    (hO₁ : IsOpen O₁) {p q : E3} (hp : p ∈ O₀) (hq : q ∈ O₁) (hpq : JoinedIn Kᶜ p q)
    (F : Finset E3) {ℋ : Set (Set E3)} (hℋ : ℋ.Finite) (hℋc : ∀ B ∈ ℋ, IsClosed B)
    (hℋi : ∀ B ∈ ℋ, interior B = ∅) :
    ∃ (N : ℕ) (w : ℕ → E3), 0 < N ∧ w 0 ∈ O₀ ∧ w N ∈ O₁ ∧
      (∀ k < N, segment ℝ (w k) (w (k + 1)) ⊆ Kᶜ) ∧
      (∀ k ≤ N, ∀ B ∈ ℋ, w k ∉ B) ∧
      ∀ k ≤ N, ∀ s : Finset E3, s ⊆ F ∪ (Finset.range k).image w → s.card ≤ 3 →
        w k ∉ affineSpan ℝ (s : Set E3) := by
  simpa only [finrank_euclideanSpace_fin] using
    DifferentialGeometry.Topology.exists_generic_polygonal_path_of_closed
      (E := E3) hK hO₀ hO₁ hp hq hpq F hℋ hℋc hℋi

theorem inter_segment_subset_of_notMem_affineSpan {a b c : E3}
    (hc : c ∉ affineSpan ℝ ({a, b} : Set E3)) : segment ℝ a b ∩ segment ℝ b c ⊆ {b} := by
  rintro x ⟨hxab, hxbc⟩
  rw [segment_eq_image'] at hxbc
  obtain ⟨t, ⟨ht0, -⟩, rfl⟩ := hxbc
  rcases ht0.lt_or_eq with htpos | htz
  · exfalso
    apply hc
    have hxA : b + t • (c - b) ∈ affineSpan ℝ ({a, b} : Set E3) :=
      convexHull_subset_affineSpan _ (by rw [convexHull_pair]; exact hxab)
    have hbA : b ∈ affineSpan ℝ ({a, b} : Set E3) := mem_affineSpan ℝ (mem_insert_of_mem _ rfl)
    have hc' : c = AffineMap.lineMap b (b + t • (c - b)) (1 / t) := by
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, smul_smul, one_div,
        inv_mul_cancel₀ htpos.ne', one_smul]
      abel
    rw [hc']
    exact AffineMap.lineMap_mem _ hbA hxA
  · subst htz
    simp

theorem generic_polygonal_path_facts {w : ℕ → E3} {N : ℕ} {F : Finset E3}
    (hgen : ∀ k ≤ N, ∀ s : Finset E3, s ⊆ F ∪ (Finset.range k).image w → s.card ≤ 3 →
      w k ∉ affineSpan ℝ (s : Set E3)) :
    (∀ k < N, ∀ e₁ ∈ F, ∀ e₂ ∈ F,
      Disjoint (segment ℝ (w k) (w (k + 1))) (segment ℝ e₁ e₂)) ∧
    (∀ i k, k < N → i + 1 < k →
      Disjoint (segment ℝ (w i) (w (i + 1))) (segment ℝ (w k) (w (k + 1)))) ∧
    (∀ k, k + 1 < N →
      segment ℝ (w k) (w (k + 1)) ∩ segment ℝ (w (k + 1)) (w (k + 2)) ⊆ {w (k + 1)}) ∧
    (∀ k, 0 < k → k < N → w (k + 1) ∉ affineSpan ℝ ({w (k - 1), w k} : Set E3)) := by
  simpa using DifferentialGeometry.Topology.generic_polygonal_path_facts_of_three_le
    (E := E3) (m := 3) le_rfl hgen

theorem exists_last_mem_segment {X : Set E3} (hX : IsClosed X) {u v : E3}
    (h : ∃ t ∈ Icc (0 : ℝ) 1, u + t • (v - u) ∈ X) :
    ∃ t ∈ Icc (0 : ℝ) 1, u + t • (v - u) ∈ X ∧ ∀ t' ∈ Ioc t 1, u + t' • (v - u) ∉ X := by
  exact DifferentialGeometry.Topology.exists_last_mem_of_isClosed hX (by fun_prop) h

theorem exists_first_notMem_segment {O : Set E3} (hO : IsOpen O) {u v : E3} (hu : u ∈ O)
    (hv : ∃ t ∈ Icc (0 : ℝ) 1, u + t • (v - u) ∉ O) :
    ∃ t ∈ Ioc (0 : ℝ) 1, u + t • (v - u) ∉ O ∧ ∀ t' ∈ Ico 0 t, u + t' • (v - u) ∈ O := by
  exact DifferentialGeometry.Topology.exists_first_notMem_of_isOpen hO (by fun_prop)
    (by simpa using hu) hv

theorem inter_ball_eq_of_frontier_subset_plane_of_mem_interior {X : Set E3} {a n q : E3}
    {ρ : ℝ} (hXc : IsClosed X) (ha : a ∈ frontier X) (hn : n ≠ 0)
    (hfr : frontier X ∩ ball a ρ ⊆ {x | inner ℝ n (x - a) = 0}) (hq : q ∈ ball a ρ)
    (hqn : inner ℝ n (q - a) < 0) (hqX : q ∈ interior X) :
    X ∩ ball a ρ = {x | inner ℝ n (x - a) ≤ 0} ∩ ball a ρ := by
  exact DifferentialGeometry.Topology.MetricSpace.inter_ball_eq_of_frontier_subset_plane_of_mem_interior
    hXc ha hn hfr hq hqn hqX

theorem exists_flat_of_mem_frontier_of_mem_segment {X : Set E3} (hX : IsPLBall 3 X)
    (L : Geometry.SimplicialComplex ℝ E3) [Finite L.faces] (hL : L.space = frontier X)
    {nrm g : Finset E3 → E3}
    (hnrm : ∀ τ ∈ L.faces, τ.card = 3 → nrm τ ≠ 0 ∧
      ∀ x ∈ convexHull ℝ (τ : Set E3), inner ℝ (nrm τ) (x - g τ) = 0)
    {u v : E3} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (haX : u + t • (v - u) ∈ frontier X)
    (hedge : ∀ σ ∈ L.faces, σ.card ≤ 2 →
      Disjoint (segment ℝ u v) (convexHull ℝ (σ : Set E3)))
    (hu : ∀ τ ∈ L.faces, τ.card = 3 → inner ℝ (nrm τ) (u - g τ) ≠ 0)
    (hside : (∃ ε > 0, ∀ s, t < s → s < t + ε → u + s • (v - u) ∉ X) ∨
      (∃ ε > 0, ∀ s, t - ε < s → s < t → u + s • (v - u) ∈ interior X)) :
    ∃ ρ > 0, ∃ n : E3, 0 < inner ℝ n (v - u) ∧
      X ∩ ball (u + t • (v - u)) ρ =
        {x | inner ℝ n (x - (u + t • (v - u))) ≤ 0} ∩ ball (u + t • (v - u)) ρ := by
  set a := u + t • (v - u) with hadef
  have hXc : IsClosed X := hX.isPolyhedron.isClosed
  have hint : interior L.space = ∅ := by rw [hL]; exact interior_frontier hXc
  have haseg : a ∈ segment ℝ u v := by
    rw [segment_eq_image']
    exact ⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩
  obtain ⟨τ, hτ, hτ3, haτ, ρ, hρ, hsub⟩ :=
    exists_card_eq_three_inter_ball_subset L hint (hL ▸ haX) haseg hedge
  obtain ⟨hn0, hplane⟩ := hnrm τ hτ hτ3
  have hfr : frontier X ∩ ball a ρ ⊆ {x | inner ℝ (nrm τ) (x - a) = 0} := by
    rintro x ⟨hxF, hxb⟩
    have hx := hplane x (hsub ⟨hL ▸ hxF, hxb⟩)
    have ha := hplane a haτ
    change inner ℝ (nrm τ) (x - a) = 0
    have : x - a = (x - g τ) - (a - g τ) := by abel
    rw [this, inner_sub_right, hx, ha, sub_zero]
  have hc : inner ℝ (nrm τ) (v - u) ≠ 0 := by
    intro hc0
    apply hu τ hτ hτ3
    have ha := hplane a haτ
    have : a - g τ = (u - g τ) + t • (v - u) := by rw [hadef]; abel
    rw [this, inner_add_right, real_inner_smul_right, hc0, mul_zero, add_zero] at ha
    exact ha
  set n := if 0 < inner ℝ (nrm τ) (v - u) then nrm τ else -nrm τ with hndef
  have hnpos : 0 < inner ℝ n (v - u) := by
    rw [hndef]
    split_ifs with h
    · exact h
    · rw [inner_neg_left]
      push Not at h
      exact neg_pos.mpr (lt_of_le_of_ne h hc)
  have hn0' : n ≠ 0 := by
    rw [hndef]
    split_ifs
    · exact hn0
    · exact neg_ne_zero.mpr hn0
  have hfr' : frontier X ∩ ball a ρ ⊆ {x | inner ℝ n (x - a) = 0} := by
    intro x hx
    have h0 : inner ℝ (nrm τ) (x - a) = 0 := hfr hx
    change inner ℝ n (x - a) = 0
    rw [hndef]
    split_ifs
    · exact h0
    · rw [inner_neg_left, h0, neg_zero]
  have hvu : 0 < ‖v - u‖ := norm_pos_iff.mpr (by
    intro h0
    rw [h0, inner_zero_right] at hnpos
    exact lt_irrefl _ hnpos)
  set δ := ρ / (2 * (‖v - u‖ + 1)) with hδ
  have hδ0 : 0 < δ := div_pos hρ (by positivity)
  have hdist : ∀ s : ℝ, |s - t| ≤ δ → u + s • (v - u) ∈ ball a ρ := by
    intro s hs
    rw [mem_ball, dist_eq_norm, hadef]
    have : u + s • (v - u) - (u + t • (v - u)) = (s - t) • (v - u) := by rw [sub_smul]; abel
    rw [this, norm_smul, Real.norm_eq_abs]
    calc |s - t| * ‖v - u‖ ≤ δ * ‖v - u‖ := by gcongr
      _ < ρ := by
        rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
  have hinner : ∀ s : ℝ, inner ℝ n (u + s • (v - u) - a) = (s - t) * inner ℝ n (v - u) := by
    intro s
    have : u + s • (v - u) - a = (s - t) • (v - u) := by rw [hadef, sub_smul]; abel
    rw [this, real_inner_smul_right]
  refine ⟨ρ, hρ, n, hnpos, ?_⟩
  rcases hside with ⟨ε, hε, hside⟩ | ⟨ε, hε, hside⟩
  · set s := t + min (ε / 2) δ with hs
    have hm : 0 < min (ε / 2) δ := lt_min (half_pos hε) hδ0
    have hs1 : t < s := by rw [hs]; linarith
    have hs2 : s < t + ε := by rw [hs]; linarith [min_le_left (ε / 2) δ]
    refine inter_ball_eq_of_frontier_subset_plane hXc (hX.closure_interior_of_finrank (by simp))
      haX hn0' hfr' (hdist s ?_) ?_ (hside s hs1 hs2)
    · rw [hs, add_sub_cancel_left, abs_of_pos hm]
      exact min_le_right _ _
    · rw [hinner]
      exact mul_pos (by linarith) hnpos
  · set s := t - min (ε / 2) δ with hs
    have hm : 0 < min (ε / 2) δ := lt_min (half_pos hε) hδ0
    have hs1 : t - ε < s := by rw [hs]; linarith [min_le_left (ε / 2) δ]
    have hs2 : s < t := by rw [hs]; linarith
    refine inter_ball_eq_of_frontier_subset_plane_of_mem_interior hXc haX hn0' hfr'
      (hdist s ?_) ?_ (hside s hs1 hs2)
    · rw [hs, sub_sub_cancel_left, abs_neg, abs_of_pos hm]
      exact min_le_right _ _
    · rw [hinner]
      exact mul_neg_of_neg_of_pos (by linarith) hnpos

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_first_notMem_param {O : Set E3} (hO : IsOpen O) {u v : E3} {l : ℝ}
    (hl : u + l • (v - u) ∈ O) (hv : ∃ s ∈ Icc l 1, u + s • (v - u) ∉ O) :
    ∃ t ∈ Ioc l 1, u + t • (v - u) ∉ O ∧ ∀ s ∈ Ico l t, u + s • (v - u) ∈ O := by
  obtain ⟨s, hs, hsO⟩ := hv
  have hl1le : l ≤ 1 := hs.1.trans hs.2
  have hl1 : l < 1 := by
    rcases hl1le.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hsO
      have hs1 : s = 1 := le_antisymm hs.2 (by simpa [h] using hs.1)
      simpa [hs1, h] using hl
  let c : ℝ := 1 - l
  have hc : 0 < c := by dsimp [c]; linarith
  let γ : ℝ → E3 := fun t => u + (l + t * c) • (v - u)
  have hγ : ContinuousOn γ (Icc 0 1) := by
    dsimp [γ]
    fun_prop
  have h0 : γ 0 ∈ O := by
    change u + (l + 0 * c) • (v - u) ∈ O
    simpa using hl
  have hex : ∃ t ∈ Icc 0 1, γ t ∉ O := by
    refine ⟨(s - l) / c, ⟨?_, ?_⟩, ?_⟩
    · exact div_nonneg (sub_nonneg.mpr hs.1) hc.le
    · rw [div_le_one hc]
      dsimp [c]
      linarith [hs.2]
    · have harg : l + ((s - l) / c) * c = s := by
        field_simp [hc.ne']
        ring
      change u + (l + ((s - l) / c) * c) • (v - u) ∉ O
      rw [harg]
      exact hsO
  obtain ⟨τ, hτ, hτO, hτbefore⟩ :=
    DifferentialGeometry.Topology.exists_first_notMem_of_isOpen hO hγ h0 hex
  refine ⟨l + τ * c, ⟨?_, ?_⟩, ?_, fun s' hs' => ?_⟩
  · have := mul_pos hτ.1 hc
    linarith
  · have htc : τ * c ≤ 1 * c := mul_le_mul_of_nonneg_right hτ.2 hc.le
    have hlc : l + c = 1 := by dsimp [c]; ring
    nlinarith
  · simpa [γ] using hτO
  · have hσ0 : 0 ≤ (s' - l) / c := div_nonneg (sub_nonneg.mpr hs'.1) hc.le
    have hστ : (s' - l) / c < τ := by
      rw [div_lt_iff₀ hc]
      linarith [hs'.2]
    have harg : l + ((s' - l) / c) * c = s' := by
      field_simp [hc.ne']
      ring
    have := hτbefore ((s' - l) / c) ⟨hσ0, hστ⟩
    change u + (l + ((s' - l) / c) * c) • (v - u) ∈ O at this
    rwa [harg] at this

theorem exists_crossing_params {X W : Set E3} (hXc : IsClosed X) (hWc : IsClosed W)
    (hXW : X ⊆ interior W) {w : ℕ → E3} {N : ℕ} (hN : 0 < N) (hw0 : w 0 ∈ X) (hwN : w N ∉ W)
    (hvX : ∀ k ≤ N, w k ∉ frontier X) (hvW : ∀ k ≤ N, w k ∉ frontier W) :
    ∃ j k : ℕ, ∃ ta tb : ℝ, j ≤ k ∧ k < N ∧ 0 < ta ∧ ta < 1 ∧ 0 < tb ∧ tb < 1 ∧
      (k = j → ta < tb) ∧
      w j + ta • (w (j + 1) - w j) ∈ frontier X ∧
      (∀ s, ta < s → s ≤ 1 → w j + s • (w (j + 1) - w j) ∉ X) ∧
      (∀ i, j < i → i < N → ∀ s ∈ Icc (0 : ℝ) 1, w i + s • (w (i + 1) - w i) ∉ X) ∧
      w k + tb • (w (k + 1) - w k) ∈ frontier W ∧
      (∀ s, (if k = j then ta else 0) ≤ s → s < tb →
        w k + s • (w (k + 1) - w k) ∈ interior W) ∧
      (∀ i, j ≤ i → i < k → ∀ s, (if i = j then ta else 0) ≤ s → s ≤ 1 →
        w i + s • (w (i + 1) - w i) ∈ interior W) := by
  classical
  set P : ℕ → Prop := fun i => ∃ s ∈ Icc (0 : ℝ) 1, w i + s • (w (i + 1) - w i) ∈ X with hP
  have hP0 : P 0 := ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using hw0⟩
  set j := Nat.findGreatest P (N - 1) with hj
  have hPj : P j := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hjN : j ≤ N - 1 := Nat.findGreatest_le _
  have hgt : ∀ i, j < i → i ≤ N - 1 → ¬ P i := fun i hi hiN =>
    Nat.findGreatest_is_greatest hi hiN
  obtain ⟨ta, htaI, haX, hafter⟩ := exists_last_mem_segment hXc hPj
  have hta1 : ta < 1 := by
    rcases htaI.2.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [h, one_smul, add_sub_cancel] at haX
      by_cases hj1 : j + 1 ≤ N - 1
      · exact hgt (j + 1) (Nat.lt_succ_self j) hj1
          ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using haX⟩
      · have hjN' : j + 1 = N := by omega
        rw [hjN'] at haX
        exact hwN (interior_subset (hXW haX))
  set d := w (j + 1) - w j with hd
  have hafr : w j + ta • d ∈ frontier X := by
    refine ⟨subset_closure haX, fun hint => ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
    set μ := min ((1 - ta) / 2) (r / (2 * (‖d‖ + 1))) with hμ
    have hμ0 : 0 < μ := lt_min (by linarith) (div_pos hr (by positivity))
    have hμ1 : μ ≤ (1 - ta) / 2 := min_le_left _ _
    apply hafter (ta + μ) ⟨by linarith, by linarith⟩
    apply interior_subset
    apply hball
    rw [mem_ball, dist_eq_norm]
    have heq : w j + (ta + μ) • d - (w j + ta • d) = μ • d := by rw [add_smul]; abel
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hμ0]
    calc μ * ‖d‖ ≤ r / (2 * (‖d‖ + 1)) * ‖d‖ := by
          gcongr
          exact min_le_right _ _
      _ < r := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg d]
  have hta0 : 0 < ta := by
    rcases htaI.1.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, zero_smul, add_zero] at hafr
      exact hvX j (by omega) hafr
  have hlater : ∀ i, j < i → i < N → ∀ s ∈ Icc (0 : ℝ) 1, w i + s • (w (i + 1) - w i) ∉ X :=
    fun i hji hiN s hs hsX => hgt i hji (by omega) ⟨s, hs, hsX⟩
  set Q : ℕ → Prop := fun i => j ≤ i ∧ i < N ∧
    ∃ s ∈ Icc (if i = j then ta else 0) 1, w i + s • (w (i + 1) - w i) ∉ interior W with hQ
  have hQex : ∃ i, Q i := by
    refine ⟨N - 1, hjN, by omega, 1, ⟨by split_ifs <;> linarith, le_rfl⟩, ?_⟩
    have hN1 : N - 1 + 1 = N := by omega
    rw [hN1, one_smul, add_sub_cancel]
    exact fun h => hwN (interior_subset h)
  set k := Nat.find hQex with hk
  obtain ⟨hjk, hkN, hQk⟩ := Nat.find_spec hQex
  have hmin : ∀ i, j ≤ i → i < k → ∀ s, (if i = j then ta else 0) ≤ s → s ≤ 1 →
      w i + s • (w (i + 1) - w i) ∈ interior W := by
    intro i hji hik s hs1 hs2
    by_contra hno
    exact Nat.find_min hQex hik ⟨hji, by omega, s, ⟨hs1, hs2⟩, hno⟩
  have hl : w k + (if k = j then ta else 0) • (w (k + 1) - w k) ∈ interior W := by
    split_ifs with hkj
    · rw [hkj]
      exact hXW haX
    · rw [zero_smul, add_zero]
      have hk1 : j ≤ k - 1 := by omega
      have h := hmin (k - 1) hk1 (by omega) 1 (by split_ifs <;> linarith) le_rfl
      have hkk : k - 1 + 1 = k := by omega
      rwa [hkk, one_smul, add_sub_cancel] at h
  obtain ⟨tb, ⟨htbl, htb1⟩, hbW, hbefore⟩ := exists_first_notMem_param isOpen_interior hl hQk
  have hlow0 : 0 ≤ (if k = j then ta else 0) := by split_ifs <;> linarith
  set dk := w (k + 1) - w k with hdk
  have hbW' : w k + tb • dk ∈ W := by
    by_contra hno
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hWc.isOpen_compl _ hno
    set μ := min ((tb - (if k = j then ta else 0)) / 2) (r / (2 * (‖dk‖ + 1))) with hμ
    have hμ0 : 0 < μ := lt_min (by linarith) (div_pos hr (by positivity))
    have hμ1 : μ ≤ (tb - (if k = j then ta else 0)) / 2 := min_le_left _ _
    have hmem := hbefore (tb - μ) ⟨by linarith, by linarith⟩
    apply hball _ (interior_subset hmem)
    rw [mem_ball, dist_eq_norm]
    have heq : w k + (tb - μ) • dk - (w k + tb • dk) = -(μ • dk) := by rw [sub_smul]; abel
    rw [heq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hμ0]
    calc μ * ‖dk‖ ≤ r / (2 * (‖dk‖ + 1)) * ‖dk‖ := by
          gcongr
          exact min_le_right _ _
      _ < r := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg dk]
  have hbfr : w k + tb • dk ∈ frontier W := ⟨subset_closure hbW', hbW⟩
  have htb1' : tb < 1 := by
    rcases htb1.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [h, one_smul, hdk, add_sub_cancel] at hbfr
      exact hvW (k + 1) hkN hbfr
  refine ⟨j, k, ta, tb, hjk, hkN, hta0, hta1, by linarith, htb1', fun hkj => ?_, hafr,
    fun s hs1 hs2 => hafter s ⟨hs1, hs2⟩, hlater, hbfr, fun s hs1 hs2 => hbefore s ⟨hs1, hs2⟩,
    hmin⟩
  rw [ite_eq_left hkj] at htbl
  exact htbl

theorem inner_bisector_pos {x y : E3} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : ‖x‖ • y + ‖y‖ • x ≠ 0) :
    0 < inner ℝ (‖y‖⁻¹ • y + ‖x‖⁻¹ • x) y ∧ 0 < inner ℝ (‖y‖⁻¹ • y + ‖x‖⁻¹ • x) x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hsq : 0 < ‖‖x‖ • y + ‖y‖ • x‖ ^ 2 := by
    have := norm_pos_iff.mpr hxy
    positivity
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hnx, abs_of_pos hny] at hsq
  have hkey : 0 < ‖x‖ * ‖y‖ + inner ℝ x y := by
    rw [real_inner_comm] at hsq
    nlinarith [mul_pos hnx hny]
  have hyy : inner ℝ y y = ‖y‖ ^ 2 := real_inner_self_eq_norm_sq y
  have hxx : inner ℝ x x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  constructor
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hyy]
    have h1 : ‖y‖⁻¹ * ‖y‖ ^ 2 = ‖y‖ := by field_simp
    rw [h1]
    have h2 : ‖y‖ + ‖x‖⁻¹ * inner ℝ x y = (‖x‖ * ‖y‖ + inner ℝ x y) / ‖x‖ := by
      field_simp
    rw [h2]
    exact div_pos hkey hnx
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hxx, real_inner_comm]
    have h1 : ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ := by field_simp
    rw [h1]
    have h2 : ‖y‖⁻¹ * inner ℝ x y + ‖x‖ = (‖x‖ * ‖y‖ + inner ℝ x y) / ‖y‖ := by
      field_simp
      ring
    rw [h2]
    exact div_pos hkey hny

theorem bisector_ne_zero_of_notMem_affineSpan {a b c : E3} (hab : a ≠ b)
    (hc : c ∉ affineSpan ℝ ({a, b} : Set E3)) :
    ‖b - a‖ • (c - b) + ‖c - b‖ • (b - a) ≠ 0 := by
  intro h0
  have hnba : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  have h1 : ‖b - a‖ • (c - b) = -(‖c - b‖ • (b - a)) := eq_neg_of_add_eq_zero_left h0
  have h2 : c - b = (‖b - a‖⁻¹ * ‖c - b‖) • (a - b) := by
    calc c - b = ‖b - a‖⁻¹ • (‖b - a‖ • (c - b)) := by
          rw [smul_smul, inv_mul_cancel₀ hnba.ne', one_smul]
      _ = ‖b - a‖⁻¹ • (‖c - b‖ • (a - b)) := by rw [h1, ← smul_neg, neg_sub]
      _ = (‖b - a‖⁻¹ * ‖c - b‖) • (a - b) := by rw [smul_smul]
  apply hc
  have hc' : c = AffineMap.lineMap b a (‖b - a‖⁻¹ * ‖c - b‖) := by
    rw [AffineMap.lineMap_apply_module', ← h2]
    abel
  rw [hc']
  exact AffineMap.lineMap_mem _ (mem_affineSpan ℝ (mem_insert_of_mem _ rfl))
    (mem_affineSpan ℝ (mem_insert _ _))

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_param_of_mem_segment_affine {p d x : E3} {lo hi : ℝ} (hlh : lo ≤ hi)
    (hx : x ∈ segment ℝ (p + lo • d) (p + hi • d)) : ∃ s ∈ Icc lo hi, x = p + s • d := by
  rw [segment_eq_image'] at hx
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  refine ⟨lo + t * (hi - lo), ⟨by nlinarith, by nlinarith⟩, ?_⟩
  have : p + hi • d - (p + lo • d) = (hi - lo) • d := by rw [sub_smul]; abel
  change p + lo • d + t • (p + hi • d - (p + lo • d)) = p + (lo + t * (hi - lo)) • d
  rw [this, smul_smul, add_smul, add_assoc]

theorem segment_affine_subset {p d : E3} {lo hi : ℝ} (hlo : 0 ≤ lo) (hlh : lo ≤ hi)
    (hhi : hi ≤ 1) : segment ℝ (p + lo • d) (p + hi • d) ⊆ segment ℝ p (p + d) := by
  intro x hx
  obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := exists_param_of_mem_segment_affine hlh hx
  rw [segment_eq_image']
  refine ⟨s, ⟨by linarith, by linarith⟩, ?_⟩
  change p + s • (p + d - p) = p + s • d
  rw [add_sub_cancel_left]

theorem isPLBall_sdiff_interior_tube_of_crossing {X W O U : Set E3} (hX : IsPLBall 3 X)
    (hW : IsPLBall 3 W) (hXW : X ⊆ interior W) (hO : IsOpen O) (hU : IsOpen U) (hWU : W ⊆ U)
    {w : ℕ → E3} {N j k : ℕ} {ta tb ρa ρb : ℝ} {na nb : E3}
    (hjk : j ≤ k) (hkN : k < N) (hta0 : 0 < ta) (hta1 : ta < 1) (htb0 : 0 < tb)
    (htb1 : tb < 1) (hkj : k = j → ta < tb)
    (hafter : ∀ s, ta < s → s ≤ 1 → w j + s • (w (j + 1) - w j) ∉ X)
    (hlater : ∀ i, j < i → i < N → ∀ s ∈ Icc (0 : ℝ) 1, w i + s • (w (i + 1) - w i) ∉ X)
    (hbefore : ∀ s, (if k = j then ta else 0) ≤ s → s < tb →
      w k + s • (w (k + 1) - w k) ∈ interior W)
    (hmid : ∀ i, j ≤ i → i < k → ∀ s, (if i = j then ta else 0) ≤ s → s ≤ 1 →
      w i + s • (w (i + 1) - w i) ∈ interior W)
    (hρa : 0 < ρa) (hna : 0 < inner ℝ na (w (j + 1) - w j))
    (hflatX : X ∩ ball (w j + ta • (w (j + 1) - w j)) ρa =
      {x | inner ℝ na (x - (w j + ta • (w (j + 1) - w j))) ≤ 0} ∩
        ball (w j + ta • (w (j + 1) - w j)) ρa)
    (hρb : 0 < ρb) (hnb : 0 < inner ℝ nb (w (k + 1) - w k))
    (hflatW : W ∩ ball (w k + tb • (w (k + 1) - w k)) ρb =
      {x | inner ℝ nb (x - (w k + tb • (w (k + 1) - w k))) ≤ 0} ∩
        ball (w k + tb • (w (k + 1) - w k)) ρb)
    (hsegO : ∀ i < N, segment ℝ (w i) (w (i + 1)) ⊆ O) (hwne : ∀ i < N, w i ≠ w (i + 1))
    (hnonadj : ∀ i i', i' < N → i + 1 < i' →
      Disjoint (segment ℝ (w i) (w (i + 1))) (segment ℝ (w i') (w (i' + 1))))
    (hadj : ∀ i, i + 1 < N →
      segment ℝ (w i) (w (i + 1)) ∩ segment ℝ (w (i + 1)) (w (i + 2)) ⊆ {w (i + 1)})
    (hncol : ∀ i, 0 < i → i < N → w (i + 1) ∉ affineSpan ℝ ({w (i - 1), w i} : Set E3)) :
    ∃ Nt : Set E3, IsCompact Nt ∧ Nt ⊆ O ∩ U ∧ IsPLBall 3 (W \ interior (X ∪ Nt)) := by
  classical
  set d : ℕ → E3 := fun i => w (i + 1) - w i with hd
  have hwd : ∀ i, w (i + 1) = w i + (1 : ℝ) • d i := fun i => by
    rw [one_smul]
    exact (add_sub_cancel (w i) (w (i + 1))).symm
  set b := w k + tb • d k with hbdef
  have hbW : b ∈ W := by
    have := (hflatW.symm.subset ⟨by simp, mem_ball_self hρb⟩).1
    exact this
  obtain ⟨rU, hrU, hrUsub⟩ := Metric.isOpen_iff.mp hU b (hWU hbW)
  set r := min ρb rU with hr
  have hr0 : 0 < r := lt_min hρb hrU
  set μ := min ((1 - tb) / 2) (r / (2 * (‖d k‖ + 1))) with hμ
  have hμ0 : 0 < μ := lt_min (by linarith only [htb1]) (div_pos hr0 (by positivity))
  have hμ1 : μ ≤ (1 - tb) / 2 := min_le_left _ _
  have hμ2 : μ * ‖d k‖ < r := by
    calc μ * ‖d k‖ ≤ r / (2 * (‖d k‖ + 1)) * ‖d k‖ := by
          gcongr
          exact min_le_right _ _
      _ < r := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        exact mul_lt_mul_of_pos_left (by linarith only [norm_nonneg (d k)]) hr0
  set tp := tb + μ with htp
  have htp1 : tp < 1 := by linarith only [hμ1, htb1, htp]
  set m := k - j with hm
  have hjm : j + m = k := by omega
  have hidxN : ∀ i ≤ m, j + i < N := by
    intro i hi'
    calc j + i ≤ j + m := Nat.add_le_add_left hi' j
      _ = k := hjm
      _ < N := hkN
  have hidxk : ∀ i < m, j + i < k := by
    intro i him
    rw [← hjm]
    exact Nat.add_lt_add_left him j
  set lo : ℕ → ℝ := fun i => if i = 0 then ta else 0 with hlo
  set hi : ℕ → ℝ := fun i => if i = m then tp else 1 with hhi
  set u' : ℕ → E3 := fun i => if i ≤ m then w (j + i) + lo i • d (j + i)
    else w k + tp • d k with hu'
  have hu'i : ∀ i ≤ m, u' i = w (j + i) + lo i • d (j + i) := fun i hi' => by
    simp only [hu', ite_eq_left hi']
  have hu'succ : ∀ i ≤ m, u' (i + 1) = w (j + i) + hi i • d (j + i) := by
    intro i hi'
    rcases Nat.lt_or_ge i m with him | him
    · have hle : i + 1 ≤ m := him
      rw [hu'i (i + 1) hle]
      simp only [hlo, hhi, ite_eq_right (Nat.succ_ne_zero i), ite_eq_right (Nat.ne_of_lt him), zero_smul,
        add_zero]
      rw [show j + (i + 1) = j + i + 1 from (Nat.add_assoc j i 1).symm, hwd]
    · have him' : i = m := le_antisymm hi' him
      subst him'
      simp only [hu', hhi, ite_eq_right (Nat.not_succ_le_self m), ite_eq_left rfl]
      rw [hjm]
  have hlohi : ∀ i ≤ m, 0 ≤ lo i ∧ lo i < hi i ∧ hi i ≤ 1 := by
    intro i hi'
    simp only [hlo, hhi]
    refine ⟨?_, ?_, ?_⟩
    · split_ifs
      · exact hta0.le
      · exact le_rfl
    · split_ifs with h0 hm'
      · have hk : k = j := by omega
        linarith only [hkj hk, hμ0, htp]
      · exact hta1
      · linarith only [htb0, hμ0, htp]
      · norm_num
    · split_ifs
      · exact htp1.le
      · exact le_rfl
  have hseg' : ∀ i ≤ m, segment ℝ (u' i) (u' (i + 1)) ⊆ segment ℝ (w (j + i)) (w (j + i + 1)) := by
    intro i hi'
    rw [hu'i i hi', hu'succ i hi', hwd, one_smul]
    exact segment_affine_subset (hlohi i hi').1 (hlohi i hi').2.1.le (hlohi i hi').2.2
  have hdir : ∀ i ≤ m, u' (i + 1) - u' i = (hi i - lo i) • d (j + i) := by
    intro i hi'
    rw [hu'i i hi', hu'succ i hi', sub_smul]
    abel
  have hloj : ∀ i, (if j + i = j then ta else 0) = lo i := by
    intro i
    by_cases h : i = 0
    · subst h
      simp only [hlo, Nat.add_zero, ite_eq_left rfl, ite_true]
    · rw [ite_eq_right (by omega)]
      simp only [hlo, ite_eq_right h]
  have hlok : (if k = j then ta else 0) = lo m := by
    by_cases h : m = 0
    · rw [ite_eq_left (by omega)]
      simp only [hlo, ite_eq_left h]
    · rw [ite_eq_right (by omega)]
      simp only [hlo, ite_eq_right h]
  have hhim : hi m = tp := by simp only [hhi, ite_eq_left rfl]
  have hhilt : ∀ i < m, hi i = 1 := fun i him => by simp only [hhi, ite_eq_right (Nat.ne_of_lt him)]
  set ν : ℕ → E3 := fun i => if i = 0 then na else
    ‖d (j + i)‖⁻¹ • d (j + i) + ‖d (j + i - 1)‖⁻¹ • d (j + i - 1) with hνdef
  have hbis : ∀ i, 1 ≤ i → i ≤ m →
      0 < inner ℝ (ν i) (d (j + i)) ∧ 0 < inner ℝ (ν i) (d (j + i - 1)) := by
    intro i hi1 him
    have hjiN : j + i < N := hidxN i him
    have hidx : j + i - 1 + 1 = j + i := by omega
    have h1 := hwne (j + i - 1) ((Nat.sub_le (j + i) 1).trans_lt hjiN)
    rw [hidx] at h1
    have hx : d (j + i - 1) ≠ 0 := by
      simp only [hd, hidx]
      exact sub_ne_zero.mpr (Ne.symm h1)
    have hy : d (j + i) ≠ 0 := by
      simp only [hd]
      exact sub_ne_zero.mpr (Ne.symm (hwne (j + i) hjiN))
    have hxy : ‖d (j + i - 1)‖ • d (j + i) + ‖d (j + i)‖ • d (j + i - 1) ≠ 0 := by
      have := bisector_ne_zero_of_notMem_affineSpan h1 (hncol (j + i) (by omega) hjiN)
      simpa only [hd, hidx] using this
    have := inner_bisector_pos hx hy hxy
    simp only [hνdef, ite_eq_right (by omega : i ≠ 0)]
    exact this
  have hu0 : u' 0 = w j + ta • (w (j + 1) - w j) := by
    rw [hu'i 0 (Nat.zero_le _)]
    simp only [hlo, hd, Nat.add_zero, ite_eq_left rfl]
  have hum : u' m = w k + lo m • d k := by rw [hu'i m le_rfl, hjm]
  have hum1 : u' (m + 1) = w k + tp • d k := by rw [hu'succ m le_rfl, hhim, hjm]
  have hlom : lo m < tb := by
    by_cases h : m = 0
    · simp only [hlo, ite_eq_left h]
      exact hkj (by omega)
    · simp only [hlo, ite_eq_right h]
      exact htb0
  have hlo0 : 0 ≤ lo m := (hlohi m le_rfl).1
  have hltp : lo m < tp := by linarith only [hlom, hμ0, htp]
  have hcsegO : ∀ i ≤ m, segment ℝ (u' i) (u' (i + 1)) ⊆ O ∩ U := by
    intro i hi' x hx
    refine ⟨hsegO (j + i) (hidxN i hi') (hseg' i hi' hx), ?_⟩
    rw [hu'i i hi', hu'succ i hi'] at hx
    obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := exists_param_of_mem_segment_affine (hlohi i hi').2.1.le hx
    rcases Nat.lt_or_ge i m with him | him
    · rw [hhilt i him] at hs2
      exact hWU (interior_subset (hmid (j + i) (Nat.le_add_right j i) (hidxk i him) s (by rw [hloj]; exact hs1)
        hs2))
    · have him' : i = m := le_antisymm hi' him
      subst him'
      rw [hjm]
      rw [hhim] at hs2
      by_cases hsb : s < tb
      · exact hWU (interior_subset (hbefore s (by rw [hlok]; exact hs1) hsb))
      · push Not at hsb
        apply hrUsub
        rw [mem_ball, dist_eq_norm, hbdef]
        have : w k + s • d k - (w k + tb • d k) = (s - tb) • d k := by rw [sub_smul]; abel
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hsb)]
        have hsμ : s - tb ≤ μ := by linarith only [hs2, htp]
        exact (mul_le_mul_of_nonneg_right hsμ (norm_nonneg (d k))).trans_lt
          (hμ2.trans_le (min_le_right ρb rU))
  have hcsegW : ∀ i < m, segment ℝ (u' i) (u' (i + 1)) ⊆ interior W := by
    intro i him x hx
    rw [hu'i i him.le, hu'succ i him.le, hhilt i him] at hx
    obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := exists_param_of_mem_segment_affine
      (by have := hlohi i him.le; rw [hhilt i him] at this; exact this.2.1.le) hx
    exact hmid (j + i) (Nat.le_add_right j i) (hidxk i him) s (by rw [hloj]; exact hs1) hs2
  have hcb : b ∈ openSegment ℝ (u' m) (u' (m + 1)) := by
    rw [hum, hum1, openSegment_eq_image']
    refine ⟨(tb - lo m) / (tp - lo m), ⟨div_pos (sub_pos.mpr hlom) (sub_pos.mpr hltp),
      (div_lt_one (sub_pos.mpr hltp)).mpr (by linarith only [hμ0, htp])⟩, ?_⟩
    change w k + lo m • d k + ((tb - lo m) / (tp - lo m)) •
      (w k + tp • d k - (w k + lo m • d k)) = b
    have : w k + tp • d k - (w k + lo m • d k) = (tp - lo m) • d k := by rw [sub_smul]; abel
    rw [this, smul_smul, div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hltp)), hbdef, add_assoc,
      ← add_smul]
    congr 2
    ring
  have hcsegW' : ∀ x ∈ segment ℝ (u' m) (u' (m + 1)), x ∈ frontier W → x = b := by
    intro x hx hxW
    rw [hum, hum1] at hx
    obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := exists_param_of_mem_segment_affine hltp.le hx
    rcases lt_trichotomy s tb with hsb | hsb | hsb
    · exact absurd (hbefore s (by rw [hlok]; exact hs1) hsb) hxW.2
    · rw [hsb]
    · exfalso
      have hxball : w k + s • d k ∈ ball b ρb := by
        rw [mem_ball, dist_eq_norm, hbdef]
        have : w k + s • d k - (w k + tb • d k) = (s - tb) • d k := by rw [sub_smul]; abel
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hsb)]
        have hsμ : s - tb ≤ μ := by linarith only [hs2, htp]
        exact (mul_le_mul_of_nonneg_right hsμ (norm_nonneg (d k))).trans_lt
          (hμ2.trans_le (min_le_left ρb rU))
      have hle := (hflatW.subset ⟨hW.isPolyhedron.isClosed.frontier_subset hxW, hxball⟩).1
      change inner ℝ nb (w k + s • d k - (w k + tb • d k)) ≤ 0 at hle
      have : w k + s • d k - (w k + tb • d k) = (s - tb) • d k := by rw [sub_smul]; abel
      rw [this, real_inner_smul_right] at hle
      exact (not_le_of_gt (mul_pos (sub_pos.mpr hsb) hnb)) hle
  have hcν : ∀ i ≤ m, 0 < inner ℝ (ν i) (u' (i + 1) - u' i) := by
    intro i hi'
    rw [hdir i hi', real_inner_smul_right]
    refine mul_pos (sub_pos.mpr (hlohi i hi').2.1) ?_
    by_cases h : i = 0
    · subst h
      simpa only [hνdef, hd, ite_eq_left rfl, Nat.add_zero] using hna
    · exact (hbis i (Nat.pos_of_ne_zero h) hi').1
  have hcν' : ∀ i < m, 0 < inner ℝ (ν (i + 1)) (u' (i + 1) - u' i) := by
    intro i him
    rw [hdir i him.le, real_inner_smul_right]
    refine mul_pos (sub_pos.mpr (hlohi i him.le).2.1) ?_
    have := (hbis (i + 1) (Nat.succ_pos i) him).2
    rwa [show j + (i + 1) - 1 = j + i by rw [← Nat.add_assoc, Nat.add_sub_cancel]] at this
  have hcXA : ∀ i ≤ m, ∀ x ∈ segment ℝ (u' i) (u' (i + 1)), x ∈ X → x = u' 0 := by
    intro i hi' x hx hxX
    rw [hu'i i hi', hu'succ i hi'] at hx
    obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := exists_param_of_mem_segment_affine (hlohi i hi').2.1.le hx
    by_cases h : i = 0
    · subst h
      simp only [hlo, ite_eq_left rfl, add_zero] at hs1 ⊢
      rcases hs1.lt_or_eq with hlt | heq
      · exact absurd hxX (hafter s hlt (hs2.trans (hlohi 0 hi').2.2))
      · rw [hu0, ← heq]
    · exfalso
      exact hlater (j + i) (by omega) (hidxN i hi') s ⟨(hlohi i hi').1.trans hs1,
        hs2.trans (hlohi i hi').2.2⟩ hxX
  have hcdisj : ∀ i i', i' ≤ m → i + 1 < i' →
      Disjoint (segment ℝ (u' i) (u' (i + 1))) (segment ℝ (u' i') (u' (i' + 1))) := by
    intro i i' hi' hii'
    exact (hnonadj (j + i) (j + i') (hidxN i' hi')
      (by simpa only [Nat.add_assoc] using Nat.add_lt_add_left hii' j)).mono
      (hseg' i (by omega))
      (hseg' i' hi')
  have hcadj : ∀ i < m, segment ℝ (u' i) (u' (i + 1)) ∩ segment ℝ (u' (i + 1)) (u' (i + 2)) ⊆
      {u' (i + 1)} := by
    intro i him x hx
    have h1 := hseg' i him.le hx.1
    have h2 := hseg' (i + 1) him hx.2
    rw [show j + (i + 1) = j + i + 1 from (Nat.add_assoc j i 1).symm] at h2
    have := hadj (j + i) (by simpa only [Nat.add_assoc] using hidxN (i + 1) him) ⟨h1, h2⟩
    rw [mem_singleton_iff] at this ⊢
    rw [this, hu'i (i + 1) him, show j + (i + 1) = j + i + 1 from (Nat.add_assoc j i 1).symm]
    simp only [hlo, ite_eq_right (Nat.succ_ne_zero i), zero_smul, add_zero]
  have hcnb : 0 < inner ℝ nb (u' (m + 1) - u' m) := by
    rw [hum1, hum]
    have : w k + tp • d k - (w k + lo m • d k) = (tp - lo m) • d k := by rw [sub_smul]; abel
    rw [this, real_inner_smul_right]
    exact mul_pos (sub_pos.mpr hltp) hnb
  have hcflat : X ∩ ball (u' 0) ρa = {x | inner ℝ (ν 0) (x - u' 0) ≤ 0} ∩ ball (u' 0) ρa := by
    rw [hu0]
    simpa only [hνdef, ite_eq_left rfl] using hflatX
  exact isPLBall_sdiff_interior_union_prismChain (m := m) (u := u') (ν := ν) (b := b)
    (nb := nb) (ρ := ρa) (ρb := ρb) (O := O ∩ U) hX hW hXW (hO.inter hU) hρa hcflat hρb hflatW
    hcsegO hcsegW hcb hcsegW' hcν hcν' hcnb hcXA hcdisj hcadj

theorem disjoint_convexHull_of_card_le_two {A : Set E3} {σ : Finset E3} (hne : σ.Nonempty)
    (hσ : σ.card ≤ 2) (h : ∀ e₁ ∈ σ, ∀ e₂ ∈ σ, Disjoint A (segment ℝ e₁ e₂)) :
    Disjoint A (convexHull ℝ (σ : Set E3)) := by
  have hpos := hne.card_pos
  rcases (show σ.card = 1 ∨ σ.card = 2 by omega) with h1 | h2
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
    have := h e (Finset.mem_singleton_self e) e (Finset.mem_singleton_self e)
    rwa [segment_same, ← convexHull_singleton (𝕜 := ℝ), ← Finset.coe_singleton] at this
  · obtain ⟨e₁, e₂, -, rfl⟩ := Finset.card_eq_two.mp h2
    have := h e₁ (Finset.mem_insert_self _ _) e₂
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rwa [← convexHull_pair (𝕜 := ℝ), ← Finset.coe_pair] at this

theorem exists_isPLBall_sdiff_interior_tube {X W K U : Set E3} (S : Finset (E3 × E3))
    (hX : IsPLBall 3 X) (hW : IsPLBall 3 W) (hXW : X ⊆ interior W) (hK : IsClosed K)
    (hU : IsOpen U) (hWU : W ⊆ U) {p q : E3} (hp : p ∈ interior X) (hq : q ∉ W)
    (hpq : JoinedIn Kᶜ p q) :
    ∃ N : Set E3, IsCompact N ∧ N ⊆ U ∧ Disjoint N K ∧
      (∀ e ∈ S, Disjoint N (segment ℝ e.1 e.2)) ∧ IsPLBall 3 (W \ interior (X ∪ N)) := by
  classical
  have hXc : IsClosed X := hX.isPolyhedron.isClosed
  have hWc : IsClosed W := hW.isPolyhedron.isClosed
  obtain ⟨LX, hLXf, hLX⟩ := hX.isPLSphere_frontier.isPolyhedron.exists_simplicialComplex
  obtain ⟨LW, hLWf, hLW⟩ := hW.isPLSphere_frontier.isPolyhedron.exists_simplicialComplex
  have : Finite LX.faces := hLXf.to_subtype
  have : Finite LW.faces := hLWf.to_subtype
  have hex : ∀ τ : Finset E3, ∃ n g : E3, τ.card = 3 → n ≠ 0 ∧
      ∀ x ∈ convexHull ℝ (τ : Set E3), inner ℝ n (x - g) = 0 := by
    intro τ
    by_cases h : τ.card = 3
    · obtain ⟨n, g, hn, hng⟩ := exists_unit_normal_of_card_eq_three h
      refine ⟨n, g, fun _ => ⟨fun h0 => ?_, hng⟩⟩
      rw [h0, norm_zero] at hn
      exact zero_ne_one hn
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose nrm g hnrm using hex
  set F : Finset E3 := hLXf.toFinset.biUnion id ∪ hLWf.toFinset.biUnion id ∪
    S.image Prod.fst ∪ S.image Prod.snd with hF
  set ℋ : Set (Set E3) := (fun τ : Finset E3 => {x : E3 | inner ℝ (nrm τ) x =
    inner ℝ (nrm τ) (g τ)}) '' {τ | (τ ∈ LX.faces ∨ τ ∈ LW.faces) ∧ τ.card = 3} with hℋ
  have hℋf : ℋ.Finite := ((hLXf.union hLWf).subset fun τ hτ => by exact hτ.1).image _
  have hℋc : ∀ B ∈ ℋ, IsClosed B := by
    rintro _ ⟨τ, -, rfl⟩
    exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hℋi : ∀ B ∈ ℋ, interior B = ∅ := by
    rintro _ ⟨τ, hτ, rfl⟩
    exact interior_setOf_inner_eq_eq_empty (hnrm τ hτ.2).1 _
  obtain ⟨N, w, hN0, hw0, hwN, hsegK, hwℋ, hgen⟩ := exists_generic_polygonal_path hK
    isOpen_interior hWc.isOpen_compl hp hq hpq F hℋf hℋc hℋi
  obtain ⟨hFd, hnonadj, hadj, hncol⟩ := generic_polygonal_path_facts hgen
  have hnotconv : ∀ k ≤ N, ∀ σ : Finset E3, σ ⊆ F → σ.card ≤ 3 →
      w k ∉ convexHull ℝ (σ : Set E3) := fun k hk σ hσ hc hmem =>
    hgen k hk σ (hσ.trans Finset.subset_union_left) hc (convexHull_subset_affineSpan _ hmem)
  have hfX : ∀ σ ∈ LX.faces, σ ⊆ F := fun σ hσ =>
    (Finset.subset_biUnion_of_mem id (hLXf.mem_toFinset.mpr hσ)).trans
      (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have hfW : ∀ σ ∈ LW.faces, σ ⊆ F := fun σ hσ =>
    (Finset.subset_biUnion_of_mem id (hLWf.mem_toFinset.mpr hσ)).trans
      (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have hcX : ∀ σ ∈ LX.faces, σ.card ≤ 3 := fun σ hσ =>
    card_le_three_of_interior_eq_empty LX (by rw [hLX]; exact interior_frontier hXc) hσ
  have hcW : ∀ σ ∈ LW.faces, σ.card ≤ 3 := fun σ hσ =>
    card_le_three_of_interior_eq_empty LW (by rw [hLW]; exact interior_frontier hWc) hσ
  have hvX : ∀ k ≤ N, w k ∉ frontier X := fun k hk hkX => by
    rw [← hLX] at hkX
    obtain ⟨σ, hσ, hkσ⟩ := LX.mem_space_iff.mp hkX
    exact hnotconv k hk σ (hfX σ hσ) (hcX σ hσ) hkσ
  have hvW : ∀ k ≤ N, w k ∉ frontier W := fun k hk hkW => by
    rw [← hLW] at hkW
    obtain ⟨σ, hσ, hkσ⟩ := LW.mem_space_iff.mp hkW
    exact hnotconv k hk σ (hfW σ hσ) (hcW σ hσ) hkσ
  have hwne : ∀ i < N, w i ≠ w (i + 1) := by
    intro i hi h
    apply hgen (i + 1) hi {w i} (by
      intro e he
      rw [Finset.mem_singleton.mp he]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr
        (Nat.lt_succ_self i), rfl⟩)) (by simp)
    rw [← h, Finset.coe_singleton]
    exact mem_affineSpan ℝ (mem_singleton _)
  have hedge : ∀ i < N, ∀ (L : Geometry.SimplicialComplex ℝ E3), (∀ σ ∈ L.faces, σ ⊆ F) →
      ∀ σ ∈ L.faces, σ.card ≤ 2 →
        Disjoint (segment ℝ (w i) (w (i + 1))) (convexHull ℝ (σ : Set E3)) :=
    fun i hi L hLF σ hσ hc => disjoint_convexHull_of_card_le_two (L.nonempty_of_mem_faces hσ)
      hc fun e₁ he₁ e₂ he₂ => hFd i hi e₁ (hLF σ hσ he₁) e₂ (hLF σ hσ he₂)
  have hoff : ∀ k ≤ N, ∀ τ, (τ ∈ LX.faces ∨ τ ∈ LW.faces) → τ.card = 3 →
      inner ℝ (nrm τ) (w k - g τ) ≠ 0 := by
    intro k hk τ hτ hτ3 h0
    apply hwℋ k hk _ ⟨τ, ⟨hτ, hτ3⟩, rfl⟩
    change inner ℝ (nrm τ) (w k) = inner ℝ (nrm τ) (g τ)
    rw [inner_sub_right] at h0
    linarith
  obtain ⟨j, k, ta, tb, hjk, hkN, hta0, hta1, htb0, htb1, hkj, hafr, hafter, hlater, hbfr,
    hbefore, hmid⟩ := exists_crossing_params hXc hWc hXW hN0 (interior_subset hw0) hwN hvX hvW
  obtain ⟨ρa, hρa, na, hna, hflatX⟩ := exists_flat_of_mem_frontier_of_mem_segment hX LX hLX
    (nrm := nrm) (g := g) (fun τ _ hτ3 => hnrm τ hτ3) hta0 hta1 hafr
    (hedge j (by omega) LX hfX) (fun τ hτ hτ3 => hoff j (by omega) τ (Or.inl hτ) hτ3)
    (Or.inl ⟨1 - ta, by linarith, fun s hs1 hs2 => hafter s hs1 (by linarith)⟩)
  have hlow : (if k = j then ta else 0) < tb := by
    split_ifs with h
    · exact hkj h
    · exact htb0
  obtain ⟨ρb, hρb, nb, hnb, hflatW⟩ := exists_flat_of_mem_frontier_of_mem_segment hW LW hLW
    (nrm := nrm) (g := g) (fun τ _ hτ3 => hnrm τ hτ3) htb0 htb1 hbfr
    (hedge k hkN LW hfW) (fun τ hτ hτ3 => hoff k (by omega) τ (Or.inr hτ) hτ3)
    (Or.inr ⟨tb - (if k = j then ta else 0), by linarith, fun s hs1 hs2 =>
      hbefore s (by linarith) hs2⟩)
  set O := Kᶜ ∩ (⋃ e ∈ S, segment ℝ e.1 e.2)ᶜ with hOdef
  have hO : IsOpen O := hK.isOpen_compl.inter
    ((S.finite_toSet.isClosed_biUnion fun e _ =>
      (isCompact_segment_euclidean e.1 e.2).isClosed).isOpen_compl)
  have hsegO : ∀ i < N, segment ℝ (w i) (w (i + 1)) ⊆ O := by
    intro i hi x hx
    refine ⟨hsegK i hi hx, fun hxS => ?_⟩
    obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hxS
    have he1 : e.1 ∈ F := Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ he))
    have he2 : e.2 ∈ F := Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
    exact Set.disjoint_left.mp (hFd i hi e.1 he1 e.2 he2) hx hxe
  obtain ⟨Nt, hNtc, hNtOU, hball⟩ := isPLBall_sdiff_interior_tube_of_crossing hX hW hXW hO hU
    hWU hjk hkN hta0 hta1 htb0 htb1 hkj hafter hlater hbefore hmid hρa hna hflatX hρb hnb
    hflatW hsegO hwne hnonadj hadj hncol
  refine ⟨Nt, hNtc, fun x hx => (hNtOU hx).2, Set.disjoint_left.mpr fun x hx hxK =>
    (hNtOU hx).1.1 hxK, fun e he => Set.disjoint_left.mpr fun x hx hxe =>
    (hNtOU hx).1.2 (mem_iUnion₂.mpr ⟨e, he, hxe⟩), hball⟩

end DifferentialGeometry.Topology.PiecewiseLinear

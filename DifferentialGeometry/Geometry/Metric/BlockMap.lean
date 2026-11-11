module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.Algebra.Support
public import DifferentialGeometry.Geometry.Metric.MarkerRecovery

@[expose] public section

open Set Function
open scoped Topology

namespace DifferentialGeometry.Geometry.Collapse

variable {κ : Type*} {V : κ → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]

abbrev BlockSpace (V : κ → Type*) : Type _ :=
  PiLp 2 fun i => WithLp 2 (V i × ℝ)

noncomputable def blockMap {M : Type*} (R ζ : κ → M → ℝ) (η : ∀ i, M → V i) (p : M) :
    BlockSpace V :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 ((R i p * ζ i p) • η i p, R i p * ζ i p)

section Basic

variable {M : Type*} (R ζ : κ → M → ℝ) (η : ∀ i, M → V i)

theorem blockMap_apply (p : M) (i : κ) :
    blockMap R ζ η p i = WithLp.toLp 2 ((R i p * ζ i p) • η i p, R i p * ζ i p) := rfl

end Basic

section Restrict

variable [DecidableEq κ]

noncomputable def blockRestrict (s : Finset κ) : BlockSpace V →L[ℝ] BlockSpace V :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun i => WithLp 2 (V i × ℝ)).symm :
      (∀ i, WithLp 2 (V i × ℝ)) →L[ℝ] BlockSpace V).comp
    ((ContinuousLinearMap.pi fun i =>
        if i ∈ s then ContinuousLinearMap.proj i else 0).comp
      (PiLp.continuousLinearEquiv 2 ℝ fun i => WithLp 2 (V i × ℝ) :
        BlockSpace V →L[ℝ] ∀ i, WithLp 2 (V i × ℝ)))

theorem blockRestrict_apply (s : Finset κ) (x : BlockSpace V) (i : κ) :
    blockRestrict s x i = if i ∈ s then x i else 0 := by
  by_cases h : i ∈ s <;> simp [blockRestrict, h]

end Restrict

section Marker

variable {M : Type*} {R ζ : κ → M → ℝ} {η : ∀ i, M → V i}

private theorem blockMap_apply_sub_eq_smul {p q : M} {i : κ} {r : ℝ} (hRi : ∀ y, R i y = r)
    (hp : ζ i p = 1) :
    blockMap R ζ η q i - blockMap R ζ η p i =
      r • (WithLp.toLp 2 (ζ i q • η i q, ζ i q) - WithLp.toLp 2 (η i p, (1 : ℝ))) := by
  rw [blockMap_apply, blockMap_apply, hRi, hRi, hp, smul_sub, ← WithLp.toLp_smul,
    ← WithLp.toLp_smul, Prod.smul_mk, Prod.smul_mk, smul_smul, smul_eq_mul, smul_eq_mul, mul_one]

variable [TopologicalSpace M] [Fintype κ] [DecidableEq κ]

theorem marker_recovery_of_blockMap_dist {U : κ → Set M} (s : Finset κ) {i : κ} (hi : i ∈ s)
    {r A e : ℝ} (hr : 0 < r) (hRi : ∀ y, R i y = r) (hsupp : tsupport (ζ i) ⊆ U i) {p q : M}
    (hp : ζ i p = 1) (hA : ‖η i p‖ ≤ A) (he : 0 < e) (he1 : e < 1)
    (hq : ‖blockRestrict s (blockMap R ζ η q) - blockRestrict s (blockMap R ζ η p)‖ < e * r) :
    1 - e < ζ i q ∧ q ∈ U i ∧ ‖η i q - η i p‖ < (1 + A) * e / (1 - e) := by
  have hblock : ‖blockMap R ζ η q i - blockMap R ζ η p i‖ < e * r := by
    refine lt_of_le_of_lt ?_ hq
    have := PiLp.norm_apply_le
      (blockRestrict s (blockMap R ζ η q) - blockRestrict s (blockMap R ζ η p)) i
    simpa [blockRestrict_apply, hi] using this
  rw [blockMap_apply_sub_eq_smul hRi hp, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    mul_comm e r] at hblock
  have hdist : dist (WithLp.toLp 2 (ζ i q • η i q, ζ i q)) (WithLp.toLp 2 (η i p, (1 : ℝ))) < e := by
    rw [dist_eq_norm]; exact lt_of_mul_lt_mul_left hblock hr.le
  obtain ⟨hζq, hη⟩ := DifferentialGeometry.MetricGeometry.norm_coordinate_sub_lt_of_block_dist he he1 hA hdist
  refine ⟨hζq, hsupp (subset_tsupport _ ?_), hη⟩
  rw [mem_support]
  linarith

end Marker

end DifferentialGeometry.Geometry.Collapse

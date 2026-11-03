module

public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Homotopy.Path

@[expose] public section

open Set

namespace Convex

theorem path_homotopic {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {B W : Set E} (hB : Convex ℝ B)
    (hBW : B ⊆ W) {a b : W} (α β : Path a b) (hα : ∀ t, (α t : E) ∈ B)
    (hβ : ∀ t, (β t : E) ∈ B) : α.Homotopic β := by
  refine ⟨{
    toFun := fun q => ⟨(1 - (q.1 : ℝ)) • (α q.2 : E) + (q.1 : ℝ) • (β q.2 : E),
      hBW (hB (hα q.2) (hβ q.2) (sub_nonneg.mpr q.1.2.2) q.1.2.1 (sub_add_cancel 1 _))⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp (α.continuous.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp (β.continuous.comp continuous_snd)))
    map_zero_left := fun t => by
      apply Subtype.ext
      simp
    map_one_left := fun t => by
      apply Subtype.ext
      simp
    prop' := fun s x hx => by
      apply Subtype.ext
      rcases hx with rfl | hx
      · simp only [ContinuousMap.coe_mk, Path.coe_toContinuousMap, Path.source]
        rw [← add_smul, sub_add_cancel, one_smul]
      · rw [mem_singleton_iff] at hx
        subst hx
        simp only [ContinuousMap.coe_mk, Path.coe_toContinuousMap, Path.target]
        rw [← add_smul, sub_add_cancel, one_smul] }⟩

end Convex

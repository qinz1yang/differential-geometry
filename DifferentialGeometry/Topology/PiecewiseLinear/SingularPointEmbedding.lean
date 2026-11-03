/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.HeightIndex

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_embedding_heightSingularPoints_of_sdiff_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S T : Set E} {f g : E → ℝ} {a b : E}
    (hb : b ∈ heightSingularPoints T g)
    (hsub : heightSingularPoints S f \ {a} ⊆ heightSingularPoints T g \ {b}) :
    ∃ e : heightSingularPoints S f ↪ heightSingularPoints T g,
      (∀ q : heightSingularPoints S f, (q : E) = a → (e q : E) = b) ∧
      ∀ q : heightSingularPoints S f, (q : E) ≠ a → (e q : E) = q := by
  classical
  let φ : heightSingularPoints S f → heightSingularPoints T g := fun q =>
    if hq : (q : E) = a then ⟨b, hb⟩
    else ⟨q, (hsub ⟨q.property, fun h => hq (mem_singleton_iff.mp h)⟩).1⟩
  have hφa : ∀ q : heightSingularPoints S f, (q : E) = a → (φ q : E) = b :=
    fun q hq => congrArg Subtype.val (dite_eq_left hq)
  have hφn : ∀ q : heightSingularPoints S f, (q : E) ≠ a → (φ q : E) = q :=
    fun q hq => congrArg Subtype.val (dite_eq_right hq)
  have hφ : Function.Injective φ := by
    intro q r hqr
    apply Subtype.ext
    by_cases hq : (q : E) = a
    · by_cases hr : (r : E) = a
      · exact hq.trans hr.symm
      · have hrange := hsub ⟨r.property, fun h => hr (mem_singleton_iff.mp h)⟩
        have hv : b = (r : E) := by rw [← hφa q hq, hqr, hφn r hr]
        exact absurd (mem_singleton_iff.mpr hv.symm) hrange.2
    · by_cases hr : (r : E) = a
      · have hqrange := hsub ⟨q.property, fun h => hq (mem_singleton_iff.mp h)⟩
        have hv : (q : E) = b := by rw [← hφn q hq, hqr, hφa r hr]
        exact absurd (mem_singleton_iff.mpr hv) hqrange.2
      · rw [← hφn q hq, hqr, hφn r hr]
  exact ⟨⟨φ, hφ⟩, hφa, hφn⟩

end DifferentialGeometry.Topology.PiecewiseLinear

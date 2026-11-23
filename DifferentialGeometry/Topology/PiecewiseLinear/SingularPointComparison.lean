/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.HeightIndex

@[expose] public section

section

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
end

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_embedding_heightSingularPoints_with_levelPolygons_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLSphere 2 K.space)
    (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    {R : Geometry.SimplicialComplex ℝ E} {f : E → ℝ} {a p : E}
    (hp : p ∈ heightSingularPoints K.space ℓ)
    (hsub : heightSingularPoints R.space f \ {a} ⊆
      heightSingularPoints K.space ℓ \ {p})
    (hpoints : ∀ q ∈ K.vertices \ {p},
      (levelPolygons R.space f (f q)).encard ≤
        (levelPolygons K.space ℓ (ℓ q)).encard) :
    ∃ e : heightSingularPoints R.space f ↪ heightSingularPoints K.space ℓ,
      (∀ q : heightSingularPoints R.space f, (q : E) = a → (e q : E) = p) ∧
      (∀ q : heightSingularPoints R.space f, (q : E) ≠ a → (e q : E) = q) ∧
      ∀ q : heightSingularPoints R.space f, (q : E) ≠ a →
        (levelPolygons R.space f (f q)).encard ≤
          (levelPolygons K.space ℓ (ℓ (e q))).encard := by
  obtain ⟨e, hea, hene⟩ :=
    exists_embedding_heightSingularPoints_of_sdiff_subset hp hsub
  refine ⟨e, hea, hene, ?_⟩
  intro q hqa
  have hqold := hsub
    ⟨q.property, fun h => hqa (mem_singleton_iff.mp h)⟩
  have hlinear : ℓ.toLinearMap ≠ 0 := fun hz =>
    hℓ (ContinuousLinearMap.ext fun x => congrArg (fun g : E →ₗ[ℝ] ℝ => g x) hz)
  have hqvertex := heightSingularPoints_subset_vertices K
    hK.isCombinatorialManifold.isCombinatorialManifoldWithBoundary
    hdimE ℓ.toLinearMap hlinear hinj hqold.1
  have hqp : (q : E) ≠ p := fun h => hqold.2 (mem_singleton_iff.mpr h)
  exact le_of_le_of_eq (hpoints q ⟨hqvertex, hqp⟩)
    (congrArg (fun x : E => (levelPolygons K.space ℓ (ℓ x)).encard) (hene q hqa)).symm

end DifferentialGeometry.Topology.PiecewiseLinear

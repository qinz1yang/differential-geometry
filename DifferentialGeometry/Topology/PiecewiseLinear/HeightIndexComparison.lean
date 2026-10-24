/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Topology.PiecewiseLinear.FiniteGraphCircles
import DifferentialGeometry.Analysis.Order.ENatSummation

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem tsum_lt_tsum_enat_of_embedding
    {α β : Type*} [Finite α] [Finite β] (f : α → ℕ∞) (g : β → ℕ∞)
    (e : α ↪ β) (hf : ∀ a, f a ≠ ⊤) (hg : ∀ b, g b ≠ ⊤)
    (hle : ∀ a, f a ≤ g (e a))
    (hstrict : (∃ a, f a < g (e a)) ∨ ∃ b, b ∉ Set.range e ∧ 0 < g b) :
    ∑' a, f a < ∑' b, g b := by
  exact ENat.tsum_lt_tsum_of_embedding f g e hf hg hle hstrict

theorem heightIndex_lt_of_embedding
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K R : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite R.faces]
    (hK : IsPLSphere 2 K.space) (hR : IsPLSphere 2 R.space)
    (hdimE : Module.finrank ℝ E = 3)
    (ℓ f : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hf : f ≠ 0)
    (hinj : InjOn ℓ K.vertices) (hfinj : InjOn f R.vertices)
    (e : heightSingularPoints R.space f ↪ heightSingularPoints K.space ℓ)
    (hle : ∀ q : heightSingularPoints R.space f,
      (levelPolygons R.space f (f q)).encard - 1 ≤
        (levelPolygons K.space ℓ (ℓ (e q))).encard - 1)
    (hstrict :
      (∃ q : heightSingularPoints R.space f,
        (levelPolygons R.space f (f q)).encard - 1 <
        (levelPolygons K.space ℓ (ℓ (e q))).encard - 1) ∨
      ∃ q : heightSingularPoints K.space ℓ, q ∉ Set.range e ∧
        0 < (levelPolygons K.space ℓ (ℓ q)).encard - 1) :
    heightIndex R.space f < heightIndex K.space ℓ := by
  have hℓlin : ℓ.toLinearMap ≠ 0 := by
    intro hz
    apply hℓ
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) hz
  have hflin : f.toLinearMap ≠ 0 := by
    intro hz
    apply hf
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) hz
  let _ : Finite (heightSingularPoints R.space f) :=
    (finite_heightSingularPoints R
      hR.isCombinatorialManifold.isCombinatorialManifoldWithBoundary
      hdimE f.toLinearMap hflin hfinj).to_subtype
  let _ : Finite (heightSingularPoints K.space ℓ) :=
    (finite_heightSingularPoints K
      hK.isCombinatorialManifold.isCombinatorialManifoldWithBoundary
      hdimE ℓ.toLinearMap hℓlin hinj).to_subtype
  apply ENat.tsum_lt_tsum_of_embedding
    (fun q : heightSingularPoints R.space f =>
      (levelPolygons R.space f (f q)).encard - 1)
    (fun q : heightSingularPoints K.space ℓ =>
      (levelPolygons K.space ℓ (ℓ q)).encard - 1) e
  · intro q
    exact (lt_of_le_of_lt tsub_le_self
      (finite_levelPolygons R
        (fun s hs => hR.isCombinatorialManifold.card_le R hs)
        hdimE f.toLinearMap hflin hfinj (f q)).encard_lt_top).ne
  · intro q
    exact (lt_of_le_of_lt tsub_le_self
      (finite_levelPolygons K
        (fun s hs => hK.isCombinatorialManifold.card_le K hs)
        hdimE ℓ.toLinearMap hℓlin hinj (ℓ q)).encard_lt_top).ne
  · exact hle
  · exact hstrict

end DifferentialGeometry.Topology.PiecewiseLinear

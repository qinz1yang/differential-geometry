module

public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

@[expose] public section

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

namespace ContMDiff

theorem bijective_mfderiv_sumElim {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M M' N : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H M'] [TopologicalSpace N]
    [ChartedSpace H N] {f : M → N} {g : M' → N} (hf : ContMDiff I I ∞ f)
    (hg : ContMDiff I I ∞ g) (hfb : ∀ x, Bijective (mfderiv I I f x))
    (hgb : ∀ x, Bijective (mfderiv I I g x)) (x : M ⊕ M') :
    Bijective (mfderiv I I (Sum.elim f g) x) := by
  have hF : MDifferentiableAt I I (Sum.elim f g) x :=
    (ContMDiff.sumElim hf hg).mdifferentiableAt (by simp)
  rcases x with a | b
  · have hi : MDifferentiableAt I I (Sum.inl : M → M ⊕ M') a :=
      (ContMDiff.inl : ContMDiff I I ∞ (Sum.inl : M → M ⊕ M')).mdifferentiableAt (by simp)
    have h := mfderiv_comp a hF hi
    rw [hasMFDerivAt_inl.mfderiv] at h
    have hb := hfb a
    change Bijective (mfderiv I I (Sum.elim f g ∘ (Sum.inl : M → M ⊕ M')) a) at hb
    rw [h] at hb
    exact hb
  · have hi : MDifferentiableAt I I (Sum.inr : M' → M ⊕ M') b :=
      (ContMDiff.inr : ContMDiff I I ∞ (Sum.inr : M' → M ⊕ M')).mdifferentiableAt (by simp)
    have h := mfderiv_comp b hF hi
    rw [hasMFDerivAt_inr.mfderiv] at h
    have hb := hgb b
    change Bijective (mfderiv I I (Sum.elim f g ∘ (Sum.inr : M' → M ⊕ M')) b) at hb
    rw [h] at hb
    exact hb

end ContMDiff

end DifferentialGeometry.Topology.Manifold

namespace ModelWithCorners

theorem isInteriorPoint_inl_iff {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace 3) M'] (a : M) :
    (𝓡∂ 3).IsInteriorPoint (Sum.inl a : M ⊕ M') ↔ (𝓡∂ 3).IsInteriorPoint a :=
  ⟨fun h => ModelWithCorners.isInteriorPoint_disjointUnion_left h rfl,
    ModelWithCorners.interiorPoint_inl a⟩

theorem isInteriorPoint_inr_iff {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace 3) M'] (b : M') :
    (𝓡∂ 3).IsInteriorPoint (Sum.inr b : M ⊕ M') ↔ (𝓡∂ 3).IsInteriorPoint b :=
  ⟨fun h => ModelWithCorners.isInteriorPoint_disjointUnion_right h rfl,
    ModelWithCorners.interiorPoint_inr b⟩

end ModelWithCorners

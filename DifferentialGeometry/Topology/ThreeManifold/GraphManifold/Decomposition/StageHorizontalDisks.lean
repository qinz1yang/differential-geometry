module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCutGeometry

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}
  {A : SmoothDecompositionGeometry W E} (D : CutChoice A)
  {X Bs : Type*} (ψ : X ≃ W.Carrier) (q1 q0 : X → Bs) (ιe : A.edge.Base → Bs)
  (ιc : A.circle.Base → Bs) (H : X → ℝ)

theorem edgeBundle_disk_eq (F : EdgeCutFacts A D)
    (hproj : ∀ x : A.edge.parent, ιe (A.edge.proj x) = q1 (ψ.symm x))
    (hinj : Function.Injective ιe)
    (hpar : ∀ y, q1 y ∈ ιe '' (D.edgeBaseOpen : Set A.edge.Base) → H y ≤ A.edge.level →
      (ψ y) ∈ A.edge.parent)
    (hH : ∀ x : A.edge.parent, A.edge.height x = H (ψ.symm x)) (c : D.edgeBaseOpen) :
    (edgeBundleOfCut A D F).disk c = ψ '' {y | q1 y = ιe c.1 ∧ H y ≤ A.edge.level} := by
  ext z
  constructor
  · rintro ⟨x, ⟨hp, hh⟩, rfl⟩
    have hxp : (x : W.Carrier) ∈ A.edge.parent := A.edge.restrictParent_le _ x.2
    have h1 : A.edge.proj ⟨x, hxp⟩ = c.1 := congrArg Subtype.val hp
    exact ⟨ψ.symm x, ⟨(hproj ⟨x, hxp⟩).symm.trans (congrArg ιe h1),
      Eq.mp (congrArg (fun t : ℝ => t ≤ A.edge.level) (hH ⟨x, hxp⟩)) hh⟩,
      ψ.apply_symm_apply x⟩
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    have hpy : ψ y ∈ A.edge.parent :=
      hpar y (h1 ▸ ⟨c.1, c.2, rfl⟩) h2
    have hproj' : A.edge.proj ⟨ψ y, hpy⟩ = c.1 :=
      hinj ((hproj ⟨ψ y, hpy⟩).trans ((congrArg q1 (ψ.symm_apply_apply y)).trans h1))
    have hsrc : ψ y ∈ D.edgeSource :=
      A.edge.mem_restrictParent_of hpy (by rw [hproj']; exact c.2)
    refine ⟨⟨ψ y, hsrc⟩, ⟨Subtype.ext hproj', ?_⟩, rfl⟩
    exact Eq.mp (congrArg (fun t : ℝ => t ≤ A.edge.level)
      ((hH ⟨ψ y, hpy⟩).trans (congrArg H (ψ.symm_apply_apply y))).symm) h2

theorem edgeBundle_horizontalDisks_eq (F : EdgeCutFacts A D)
    (hproj : ∀ x : A.edge.parent, ιe (A.edge.proj x) = q1 (ψ.symm x))
    (hinj : Function.Injective ιe)
    (hpar : ∀ y, q1 y ∈ ιe '' (D.edgeBaseOpen : Set A.edge.Base) → H y ≤ A.edge.level →
      (ψ y) ∈ A.edge.parent)
    (hH : ∀ x : A.edge.parent, A.edge.height x = H (ψ.symm x)) :
    (edgeBundleOfCut A D F).horizontalDisks = ψ '' {y | (∃ c : D.edgeBaseOpen,
      c ∈ frontier (edgeBundleOfCut A D F).cbase ∧ q1 y = ιe c.1) ∧ H y ≤ A.edge.level} := by
  ext z
  constructor
  · rintro ⟨_, ⟨e, rfl⟩, hz⟩
    obtain ⟨y, ⟨h1, h2⟩, rfl⟩ := (Set.ext_iff.1
      (edgeBundle_disk_eq D ψ q1 ιe H F hproj hinj hpar hH e.1) z).1 hz
    exact ⟨y, ⟨⟨e.1, e.2, h1⟩, h2⟩, rfl⟩
  · rintro ⟨y, ⟨⟨c, hc, h1⟩, h2⟩, rfl⟩
    exact mem_iUnion.mpr ⟨⟨c, hc⟩, (Set.ext_iff.1
      (edgeBundle_disk_eq D ψ q1 ιe H F hproj hinj hpar hH c) _).2
        ⟨y, ⟨h1, h2⟩, rfl⟩⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

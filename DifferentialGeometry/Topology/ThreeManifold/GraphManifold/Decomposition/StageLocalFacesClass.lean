module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCircleDescent
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageFrontier
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageLocalFacesDatum
public import DifferentialGeometry.Topology.Connected.LocallyConnected
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCornerDescent
public import DifferentialGeometry.Topology.RelativeInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n} {A : SmoothDecompositionGeometry W E}
  {D : CutChoice A}

namespace CutRows

variable (R : CutRows A D)

theorem exists_rimBase_of_mem_vertical (rimBase : R.edge.Base → R.circle.Base)
    (hrim : ∀ c ∈ R.edge.cbase, R.edge.rim c = R.circle.fibre (rimBase c))
    {c : R.circle.Base} {x : W.Carrier} (hxc : x ∈ R.circle.fibre c) (hxv : x ∈ R.edge.vertical) :
    ∃ c' ∈ R.edge.cbase, c = rimBase c' := by
  obtain ⟨z, ⟨hz1, hz2⟩, rfl⟩ := hxv
  have hxr : (z : W.Carrier) ∈ R.edge.rim (R.edge.proj z) := ⟨z, ⟨rfl, hz2⟩, rfl⟩
  rw [hrim _ hz1] at hxr
  obtain ⟨y₁, hy₁, hy₁x⟩ := hxc
  obtain ⟨y₂, hy₂, hy₂x⟩ := hxr
  have hy : y₁ = y₂ := Subtype.ext (hy₁x.trans hy₂x.symm)
  subst hy
  exact ⟨R.edge.proj z, hz1, hy₁.symm.trans hy₂⟩

theorem frontier_classification (F : JunctionFaceFacts A D R)
    (rimBase : R.edge.Base → R.circle.Base)
    (hrim : ∀ c ∈ R.edge.cbase, R.edge.rim c = R.circle.fibre (rimBase c))
    (hreg : D.edgeSet ∩ D.M₃ = R.edge.vertical) (hsub : D.edgeSet ⊆ D.M₂)
    {c : R.circle.Base} (hc : c ∈ frontier R.circle.cbase) :
    (∃ c' ∈ R.edge.cbase, c' ∉ frontier R.edge.cbase ∧ c = rimBase c') ∨
      (∃ e : R.edge.EdgeEnd, c = rimBase e.1) ∨
      ∃ (x₀ : W.Carrier) (Fl : R.slimPieces.ResidualFace), x₀ ∈ R.circle.fibre c ∧
        x₀ ∈ R.slimPieces.residualSet Fl ∧ ∀ x ∈ R.circle.fibre c, x ∉ D.edgeSet := by
  classical
  have hrelint := R.relInt_edgeSet_eq hreg hsub
  have hEc : IsClosed D.edgeSet := by
    rw [← R.edgePiece_eq]
    exact (R.edge.proper _ R.edge.cbase_compact).isClosed
  have hcm : c ∈ R.circle.cbase := R.circle.cbase_compact.isClosed.frontier_subset hc
  have hfibM : R.circle.fibre c ⊆ D.M₃ := (R.mem_cbase_iff_fibre_subset).1 hcm
  obtain ⟨x, hxc, hxi⟩ := R.exists_frontier_fibre_point hc
  have hxM3 : x ∈ D.M₃ := hfibM hxc
  by_cases hfr : x ∈ frontier D.M₂
  · have hbd : x ∈ R.slimPieces.residualBoundary := by rw [← F.frontier_M₂_eq_residualBoundary]; exact hfr
    obtain ⟨Fl, hFl⟩ := mem_iUnion.1 hbd
    by_cases hnoE : ∀ y ∈ R.circle.fibre c, y ∉ D.edgeSet
    · exact Or.inr (Or.inr ⟨x, Fl, hxc, hFl, hnoE⟩)
    · push Not at hnoE
      obtain ⟨y, hyc, hyE⟩ := hnoE
      have hyv : y ∈ R.edge.vertical := by rw [← hreg]; exact ⟨hyE, hfibM hyc⟩
      obtain ⟨c', hc', hcc'⟩ := R.exists_rimBase_of_mem_vertical rimBase hrim hyc hyv
      by_cases hnf : c' ∈ frontier R.edge.cbase
      · exact Or.inr (Or.inl ⟨⟨c', hnf⟩, hcc'⟩)
      · exfalso
        have hxr : x ∈ R.edge.rim c' := by rw [hrim c' hc', ← hcc']; exact hxc
        have hxint := R.rim_subset_interior_M₂ F hsub hc' hnf x hxr
        exact hfr.2 hxint
  · have hxM2 : x ∈ interior D.M₂ := by
      by_contra h
      exact hfr ⟨subset_closure hxM3.1, h⟩
    have hxE : x ∈ D.edgeSet := by
      by_contra hxE
      apply hxi
      refine mem_interior.2 ⟨interior D.M₂ ∩ (D.edgeSet)ᶜ, ?_,
        isOpen_interior.inter hEc.isOpen_compl, ⟨hxM2, hxE⟩⟩
      rintro y ⟨hyM, hyE⟩
      exact ⟨interior_subset hyM, fun hr => hyE ((relInterior_subset _ _ hr).2)⟩
    have hxv : x ∈ R.edge.vertical := by rw [← hreg]; exact ⟨hxE, hxM3⟩
    obtain ⟨c', hc', hcc'⟩ := R.exists_rimBase_of_mem_vertical rimBase hrim hxc hxv
    by_cases hnf : c' ∈ frontier R.edge.cbase
    · exact Or.inr (Or.inl ⟨⟨c', hnf⟩, hcc'⟩)
    · exact Or.inl ⟨c', hc', hnf, hcc'⟩

end CutRows

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SafeRows
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.DecompositionJunctions

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n} {A : SmoothDecompositionGeometry W E}
  {D : CutChoice A}

theorem sharedFace_endSet_subset_relInt (R : CutRows A D)
    (hKR : ∀ F : NeighbourFace A.zero A.cusp, neighbourSet F ∩ D.slimSet ⊆
      relInt (zeroCuspComplement A.zero A.cusp) D.slimSet) :
    ∀ σ : SharedFace R.slimPieces,
      R.slimPieces.endSet σ.1 ⊆ relInt (zeroCuspComplement A.zero A.cusp) D.slimSet := by
  intro σ x hx0
  obtain ⟨F', hF'⟩ := Option.isSome_iff_exists.1 σ.2
  have hset := R.slim.shared_eq σ.1 F' hF'
  have hsl : x ∈ D.slimSet := by
    rw [← R.slim.union_eq]
    exact mem_iUnion.2 ⟨σ.1.1.1, R.slimPieces.endSet_subset σ.1 hx0⟩
  rw [hset] at hx0
  exact hKR F' ⟨hx0, hsl⟩

theorem residualSet_disjoint_of_neighbourSet (R : CutRows A D) (cov : CutCoverFacts A D)
    (hKR : ∀ F : NeighbourFace A.zero A.cusp, neighbourSet F ∩ D.slimSet ⊆
      relInt (zeroCuspComplement A.zero A.cusp) D.slimSet)
    (hNew : ∀ e : R.slimPieces.NewEnd, R.slimPieces.endSet e.1 ⊆ D.M₂)
    {Fl Fl' : R.slimPieces.ResidualFace} (hne : Fl ≠ Fl') :
    Disjoint (R.slimPieces.residualSet Fl) (R.slimPieces.residualSet Fl') := by
  have hzn : ∀ (F : NeighbourFace A.zero A.cusp)
      (hF : ∀ e, R.slimPieces.endKind e ≠ some F) (e : R.slimPieces.NewEnd),
      Disjoint (R.slimPieces.residualSet (.inl ⟨F, hF⟩)) (R.slimPieces.residualSet (.inr e)) := by
    intro F hF e
    refine disjoint_left.2 fun x hxz hxe => ?_
    have hsl : x ∈ D.slimSet := by
      rw [← R.slim.union_eq]
      exact mem_iUnion.2 ⟨e.1.1.1, R.slimPieces.endSet_subset e.1 hxe⟩
    have hrel := hKR F ⟨hxz, hsl⟩
    have hM : x ∈ D.M₂ := hNew e hxe
    exact (hM : x ∈ zeroCuspComplement A.zero A.cusp \
      relInt (zeroCuspComplement A.zero A.cusp) D.slimSet).2 hrel
  have hzc : ∀ (i : Fin A.zero.count) (b : Fin n) (Fm : ModelBoundaryFace (A.zero.piece i))
      (Fb : ModelBoundaryFace (A.cusp.piece b)),
      Disjoint ((A.zero.piece i).map '' Fm.1) ((A.cusp.piece b).map '' Fb.1) := by
    intro i b Fm Fb
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨p, -, rfl⟩ := hx
    obtain ⟨p', -, hpp⟩ := hx'
    exact disjoint_left.1 (cov.zero_cusp_disjoint i b) ⟨p, rfl⟩ ⟨p', hpp⟩
  rcases Fl with ⟨F, hF⟩ | e <;> rcases Fl' with ⟨F', hF'⟩ | e'
  · rcases F with ⟨i, Fm⟩ | ⟨b, Fb⟩ <;> rcases F' with ⟨i', Fm'⟩ | ⟨b', Fb'⟩
    · refine disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨p', hp', hpp⟩ := hx'
      by_cases hii : i = i'
      · subst hii
        have hpp' : p' = p := (A.zero.piece i).injective hpp
        subst hpp'
        apply hne
        have hFm : Fm = Fm' := Component.eq_of_mem hp hp'
        subst hFm
        rfl
      · exact disjoint_left.1 (A.zero.disjoint hii) ⟨p, rfl⟩ ⟨p', hpp⟩
    · exact hzc i b' Fm Fb'.1
    · exact (hzc i' b Fm' Fb.1).symm
    · by_cases hbb : b = b'
      · subst hbb
        exact absurd (by
          have hFb : Fb = Fb' := Subtype.ext (Fb.2.trans Fb'.2.symm)
          subst hFb
          rfl) hne
      · refine disjoint_left.2 fun x hx hx' => ?_
        obtain ⟨p, -, rfl⟩ := hx
        obtain ⟨p', -, hpp⟩ := hx'
        exact disjoint_left.1 (A.cusp.disjoint hbb) ⟨p, rfl⟩ ⟨p', hpp⟩
  · exact hzn F hF e'
  · exact (hzn F' hF' e).symm
  · exact disjoint_left.2 fun x hx hx' => disjoint_left.1
      (R.slimPieces.endSet_disjoint (e := e.1) (e' := e'.1)
        (fun h => hne (congrArg Sum.inr (Subtype.ext h)))) hx hx'

namespace CutRows

variable (R : CutRows A D)

theorem edgeSet_inter_residualSet_eq_iUnion_disk (horizontal : R.edge.EdgeEnd → R.slimPieces.ResidualFace)
    (horizontal_disk : ∀ e, R.edge.disk e.1 ⊆ R.slimPieces.residualSet (horizontal e))
    (hfr : frontier D.M₂ = R.slimPieces.residualBoundary)
    (hcover : ∀ x ∈ D.edgeSet ∩ frontier D.M₂, ∃ e : R.edge.EdgeEnd, x ∈ R.edge.disk e.1)
    (hdisj : ∀ {Fl Fl' : R.slimPieces.ResidualFace}, Fl ≠ Fl' →
      Disjoint (R.slimPieces.residualSet Fl) (R.slimPieces.residualSet Fl'))
    (Fl : R.slimPieces.ResidualFace) :
    D.edgeSet ∩ R.slimPieces.residualSet Fl =
      ⋃ (e : R.edge.EdgeEnd) (_ : horizontal e = Fl), R.edge.disk e.1 := by
  have hedge : R.edge.edgePiece = D.edgeSet := D.edgePiece_edgeBundleOfCut R.edgeFacts
  ext x
  constructor
  · rintro ⟨hxE, hxF⟩
    have hxfr : x ∈ frontier D.M₂ := by
      rw [hfr]
      exact mem_iUnion.2 ⟨Fl, hxF⟩
    obtain ⟨e, hxd⟩ := hcover x ⟨hxE, hxfr⟩
    have hFe : horizontal e = Fl := by
      by_contra hne
      exact disjoint_left.1 (hdisj hne) (horizontal_disk e hxd) hxF
    exact mem_iUnion₂.2 ⟨e, hFe, hxd⟩
  · intro hx
    obtain ⟨e, hFe, hxd⟩ := mem_iUnion₂.1 hx
    refine ⟨?_, hFe ▸ horizontal_disk e hxd⟩
    obtain ⟨z, ⟨hz1, hz2⟩, hzx⟩ := hxd
    rw [← hedge]
    exact ⟨z, ⟨hz1 ▸ R.edge.frontier_cbase_subset e.2, hz2⟩, hzx⟩

end CutRows

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

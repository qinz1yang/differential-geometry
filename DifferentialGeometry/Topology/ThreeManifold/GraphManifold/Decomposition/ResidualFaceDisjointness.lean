module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SafeRows
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCutGeometry
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCornerPatch
public import DifferentialGeometry.Topology.RelativeInterior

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
      relInterior (zeroCuspComplement A.zero A.cusp) D.slimSet) :
    ∀ σ : SharedFace R.slimPieces,
      R.slimPieces.endSet σ.1 ⊆ relInterior (zeroCuspComplement A.zero A.cusp) D.slimSet := by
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
      relInterior (zeroCuspComplement A.zero A.cusp) D.slimSet)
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
      relInterior (zeroCuspComplement A.zero A.cusp) D.slimSet).2 hrel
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

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

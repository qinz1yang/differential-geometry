module

public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.Decomposition
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.NoCuts
public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarLevelTorus

@[expose] public section

set_option autoImplicit false
noncomputable section

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

universe u

theorem preimage_val_subset_componentInterior {Q : CompactCarrier.{u}} {DQ : Q.Components}
    {i : Fin DQ.count} {A : Set Q.Carrier} (hA : A ⊆ Q.interior) :
    (Subtype.val ⁻¹' A : Set (componentCarrier Q DQ i).Carrier) ⊆
      (componentCarrier Q DQ i).interior :=
  fun _ hx => (ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val
    (I := Q.model) (u := DQ.piece i)).mpr (hA hx)

end DifferentialGeometry.Topology
end

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology
open DifferentialGeometry.Topology
namespace DifferentialGeometry.Topology.ThreeManifold.TorusCut
universe u

def torusDecomposition (M : ConnectedClosedOrientedManifold.{u} 3) : TorusDecomposition M where
  carrier := Geometrization.carrier M
  components := Geometrization.components M
  boundary := Geometrization.boundary M
  reconstructionAtlas := Geometrization.smoothGluing M
  reconstruction := Geometrization.reconstruction M
  leftPiece := fun i => i.elim0
  rightPiece := fun i => i.elim0
  left_owned := fun i => i.elim0
  right_owned := fun i => i.elim0

end DifferentialGeometry.Topology.ThreeManifold.TorusCut
end

set_option autoImplicit false

noncomputable section

open Set TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
  DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

theorem isPreconnected_cuspDomain : IsPreconnected cuspDomain := by
  have hS : IsPreconnected ((univ : Set DifferentialGeometry.Topology.Torus) ×ˢ Ico (0 : ℝ) 100) :=
    isPreconnected_univ.prod isPreconnected_Ico
  have hcont : ContinuousOn
      (fun q : DifferentialGeometry.Topology.Torus × ℝ => ((q.1, halfSpaceOneLift q.2) : CuspHalfSpace))
      ((univ : Set DifferentialGeometry.Topology.Torus) ×ˢ Ico (0 : ℝ) 100) := by
    refine continuousOn_fst.prodMk ?_
    exact contMDiffOn_halfSpaceOneLift.continuousOn.comp continuousOn_snd
      (fun q hq => (mem_Ico.mp hq.2).1)
  have himg := hS.image _ hcont
  convert himg using 1
  ext p
  constructor
  · intro hp
    refine ⟨(p.1, p.2.1 0), ⟨mem_univ _, p.2.2, hp⟩, ?_⟩
    exact Prod.ext rfl (DifferentialGeometry.Topology.Manifold.halfSpaceOneLift_val_zero_self p.2)
  · rintro ⟨q, ⟨-, hq0, hq1⟩, rfl⟩
    change max q.2 0 < 100
    exact max_lt hq1 (by norm_num)

theorem exists_pieceLift {C : CompactCarrier.{u}} (D : C.Components) (j : Fin D.count)
    (L : CuspHalfSpace → C.Carrier) (hL : ContMDiffOn halfCollarModel C.model ∞ L cuspDomain)
    (q₀ : CuspHalfSpace) (hq₀ : q₀ ∈ cuspDomain) (hq₀j : L q₀ ∈ D.piece j) :
    ∃ L' : CuspHalfSpace → (DifferentialGeometry.Topology.componentCarrier C D j).Carrier,
      (∀ p ∈ cuspDomain, (L' p).val = L p) ∧
      ContMDiffOn halfCollarModel (DifferentialGeometry.Topology.componentCarrier C D j).model ∞ L' cuspDomain := by
  classical
  have hmem : ∀ p ∈ cuspDomain, L p ∈ D.piece j := by
    have hpre : IsPreconnected (L '' cuspDomain) :=
      isPreconnected_cuspDomain.image L hL.continuousOn
    have hsub : L '' cuspDomain ⊆ (D.piece j : Set C.Carrier) :=
      IsPreconnected.subset_left_of_subset_union (D.piece j).isOpen (D.closed j).isOpen_compl
        disjoint_compl_right (by rw [union_compl_self]; exact subset_univ _)
        ⟨L q₀, ⟨q₀, hq₀, rfl⟩, hq₀j⟩ hpre
    intro p hp
    exact hsub ⟨p, hp, rfl⟩
  have hq₀j' : L q₀ ∈ (D.piece j : Set C.Carrier) := hq₀j
  refine ⟨fun p => if h : L p ∈ (D.piece j : Set C.Carrier) then ⟨L p, h⟩ else ⟨L q₀, hq₀j'⟩,
    fun p hp => ?_, fun p hp => ?_⟩
  · exact congrArg Subtype.val (dite_eq_left (hmem p hp))
  · refine (ContMDiffWithinAt.subtypeVal_comp_iff (I := halfCollarModel) (I' := C.model)
      (D.piece j) _ cuspDomain p).mp ?_
    refine (hL p hp).congr (fun q hq => ?_) ?_
    · exact congrArg Subtype.val (dite_eq_left (hmem q hq))
    · exact congrArg Subtype.val (dite_eq_left (hmem p hp))

end DifferentialGeometry.Topology.ThreeManifold
end

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutPresentationInterior
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Components

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

variable {M : ConnectedClosedOrientedManifold.{u} 3} (F : CollaredTorusFamily M.Carrier)

theorem cutCarrier_nonempty : Nonempty (cutCarrier F).Carrier := by
  by_cases hc : F.count = 0
  · obtain ⟨y⟩ : Nonempty M.Carrier := inferInstance
    refine ⟨kpt F (y := y) ?_⟩
    intro hy
    obtain ⟨i, -⟩ := mem_iUnion.mp hy
    exact absurd i.2 (by omega)
  · exact ⟨sideTorus F ⟨0, Nat.pos_of_ne_zero hc⟩ one_eq_one_or_eq_neg_one 1⟩

theorem exists_owner (D : (cutCarrier F).Components) {S : Set (cutCarrier F).Carrier}
    (hS : IsPreconnected S) (hne : S.Nonempty) : ∃ j, S ⊆ (D.piece j : Set _) := by
  obtain ⟨p, hp⟩ := hne
  have hp' : p ∈ ⋃ j, (D.piece j : Set (cutCarrier F).Carrier) := by rw [D.covers]; trivial
  obtain ⟨j, hj⟩ := mem_iUnion.mp hp'
  exact ⟨j, hS.subset_isClopen ⟨D.closed j, (D.piece j).isOpen⟩ ⟨p, hp, hj⟩⟩

def cutPresentation (M : ConnectedClosedOrientedManifold.{u} 3)
    (F : CollaredTorusFamily M.Carrier) : DifferentialGeometry.Topology.ThreeManifold.Seifert.TorusPresentation (NoCuts.carrier M) :=
  haveI : Nonempty (cutCarrier F).Carrier := cutCarrier_nonempty F
  let D : (cutCarrier F).Components :=
    (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.nonempty_components_of_nonempty (cutCarrier F)).some
  have hleft : ∀ i : Fin F.count, ∃ j, (cutPairing F).gluing.left i ⊆ (D.piece j : Set _) :=
    fun i => exists_owner F D (isPreconnected_range (continuous_sideTorus F i neg_one_eq_one_or_eq_neg_one))
      ⟨_, ⟨1, rfl⟩⟩
  have hright : ∀ i : Fin F.count, ∃ j, (cutPairing F).gluing.right i ⊆ (D.piece j : Set _) :=
    fun i => exists_owner F D (isPreconnected_range (continuous_sideTorus F i one_eq_one_or_eq_neg_one))
      ⟨_, ⟨1, rfl⟩⟩
  { cutCarrier := cutCarrier F
    components := D
    pairing := cutPairing F
    externalCount := 0
    external := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.BoundaryTori.empty _
    cutExternal := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.BoundaryTori.empty _
    external_exhausted := by
      rw [DifferentialGeometry.Topology.ThreeManifold.GraphManifold.closedCarrier_boundary_eq_empty, DifferentialGeometry.Topology.ThreeManifold.GraphManifold.BoundaryTori.empty_image]
    cut_boundary_exhausted := by
      rw [DifferentialGeometry.Topology.ThreeManifold.GraphManifold.BoundaryTori.empty_image, Set.union_empty]
      exact (cutGluing F).boundary_exhausted
    external_disjoint := by
      rw [DifferentialGeometry.Topology.ThreeManifold.GraphManifold.BoundaryTori.empty_image]; exact Set.disjoint_empty _
    reconstruction := cutRecon F
    quotient_smooth := contMDiff_rmapK F
    quotient_oriented := fun x =>
      ⟨(Manifold.differentialEquivOfBijective (cutCarrier F).model (𝓡 3) (rmapK F)
          (rmapK_mfderiv_bijective F) x).toLinearEquiv, fun v => rfl, rmapK_oriented F x⟩
    interiorImage := interiorImage F
    interiorDiffeomorph := interiorDiffeomorph F
    interior_map := fun x => rfl
    seam := F.collar
    seam_source := F.source_eq
    seam_zero := fun i t => (rmapK_sideTorus_left F i t).symm
    seam_positive := fun i t s hs h => by
      have hy : ((t, halfSpacePoint s hs) : Torus × EuclideanHalfSpace 1) ∈ halfCollarSource := h
      have := rmapK_rightCollar F i hy
      exact this.symm
    seam_negative := fun i t s hs h => by
      have hy : ((t, halfSpacePoint (-s) (neg_nonneg.mpr hs)) : Torus × EuclideanHalfSpace 1) ∈
          halfCollarSource := by change -s < 1; linarith
      have := rmapK_leftCollar F i hy
      have e : F.collar i (t, s) =
          F.collar i (t, -((halfSpacePoint (-s) (neg_nonneg.mpr hs)).val 0)) := by
        congr 2; change s = -(-s); ring
      exact e.trans this.symm
    seam_interior := fun i y _ => BoundarylessManifold.isInteriorPoint
    seam_disjoint := F.disjoint
    marked_collar := fun i => i.elim0
    external_seam_disjoint := fun i => i.elim0
    leftPiece := fun i => (hleft i).choose
    rightPiece := fun i => (hright i).choose
    left_owned := fun i => (hleft i).choose_spec
    right_owned := fun i => (hright i).choose_spec
    externalPiece := fun i => i.elim0
    external_owned := fun i => i.elim0 }

theorem cutPresentation_count (M : ConnectedClosedOrientedManifold.{u} 3)
    (F : CollaredTorusFamily M.Carrier) : (cutPresentation M F).pairing.count = F.count := rfl

theorem cutPresentation_seam (M : ConnectedClosedOrientedManifold.{u} 3)
    (F : CollaredTorusFamily M.Carrier) (i : Fin F.count) :
    (cutPresentation M F).seam i = F.collar i := rfl

theorem cutPresentation_cutCarrier (M : ConnectedClosedOrientedManifold.{u} 3)
    (F : CollaredTorusFamily M.Carrier) : (cutPresentation M F).cutCarrier = cutCarrier F := rfl

theorem cutAlongTori (M : ConnectedClosedOrientedManifold.{u} 3)
    (F : CollaredTorusFamily M.Carrier) :
    ∃ (D : DifferentialGeometry.Topology.TorusDecomposition M) (e : Fin F.count ≃ Fin D.boundary.count),
      D.carrier = cutCarrier F ∧
      (∀ i (t : Torus), D.reconstructionAtlas.torusInPrime D.reconstruction (e i) t =
        F.collar i (t, 0)) ∧
      (∀ i, ∀ p ∈ signedCollarSource,
        D.reconstructionAtlas.primeSeam D.reconstruction (e i) p = F.collar i p) :=
  ⟨(cutPresentation M F).toTorusDecomposition, Equiv.refl _, rfl,
    fun i t => (cutPresentation M F).toTorusDecomposition_torusInPrime i t,
    fun i p _ => (cutPresentation M F).toTorusDecomposition_primeSeam i p⟩

end DifferentialGeometry.RicciFlow.LongTime

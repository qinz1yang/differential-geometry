module

public import DifferentialGeometry.Topology.Manifold.ConnectedInterior
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
public import DifferentialGeometry.Topology.Ehresmann.DiskPieceCompactDomain

@[expose] public section

section edgeBundle_cbase_of_wholeDisks

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

universe u

theorem edgeBundle_cbase_of_wholeDisks (W : CompactCarrier.{u}) {Base : Type*}
    [TopologicalSpace Base] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) Base]
    (source : TopologicalSpace.Opens W.Carrier) (proj : source → Base)
    (hproj : ContMDiff W.model (𝓡 1) ∞ proj) (height : source → ℝ) (level : ℝ)
    (M₂ : Set W.Carrier)
    (hfib : ∀ c : Base, ∃ φ : ClosedCell 2 → W.Carrier,
      IsSmoothEmbedding (𝓡∂ 2) W.model ∞ φ ∧
        range φ = Subtype.val '' {x : source | proj x = c ∧ height x ≤ level})
    (hface : ∀ c, (Subtype.val '' {x : source | proj x = c ∧ height x ≤ level} ∩
      frontier M₂).Nonempty →
      Subtype.val '' {x : source | proj x = c ∧ height x ≤ level} ⊆ M₂)
    (hcpt : IsCompact (M₂ ∩ Subtype.val '' {x : source | height x ≤ level}))
    (hdesc : ∀ c₀ ∈ frontier (proj '' {x : source | (x : W.Carrier) ∈ M₂ ∧ height x ≤ level}),
      ∃ U : TopologicalSpace.Opens Base, c₀ ∈ U ∧ ∃ b : Base → ℝ,
        ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ b U ∧
        (∀ x : source, proj x ∈ U → height x ≤ level →
          ((x : W.Carrier) ∈ M₂ ↔ 0 ≤ b (proj x))) ∧
        ∃ x : source, proj x = c₀ ∧ ∃ F : W.Carrier → ℝ,
          MDifferentiableAt W.model 𝓘(ℝ, ℝ) F x ∧ mfderiv W.model 𝓘(ℝ, ℝ) F x ≠ 0 ∧
          (fun z : source => F z) =ᶠ[𝓝 x] b ∘ proj) :
    IsCompact (proj '' {x : source | (x : W.Carrier) ∈ M₂ ∧ height x ≤ level}) ∧
      M₂ ∩ Subtype.val '' {x : source | height x ≤ level} =
        Subtype.val '' {x : source | proj x ∈
          proj '' {x : source | (x : W.Carrier) ∈ M₂ ∧ height x ≤ level} ∧ height x ≤ level} ∧
      ∀ c ∈ frontier (proj '' {x : source | (x : W.Carrier) ∈ M₂ ∧ height x ≤ level}),
        ∃ U : TopologicalSpace.Opens Base, c ∈ U ∧ ∃ φ : Base → ℝ,
          ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ U ∧ φ c = 0 ∧ mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ c ≠ 0 ∧
          proj '' {x : source | (x : W.Carrier) ∈ M₂ ∧ height x ≤ level} ∩ U =
            {c' | c' ∈ U ∧ 0 ≤ φ c'} :=
  Ehresmann.edgeCompactDomain_of_faces (I := W.model) (IB := 𝓡 1)
    source proj hproj height level M₂
    (fun c =>
      let ⟨φ, hφ, hr⟩ := hfib c
      ⟨φ, hφ.isEmbedding.continuous, hr⟩) hface hcpt hdesc

end DifferentialGeometry.Topology.ThreeManifold

end

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.CompactCarrier

theorem connectedSpace_pieceInterior_of_connectedSpace (Q : CompactCarrier.{u})
    (U : TopologicalSpace.Opens Q.Carrier) (hc : ConnectedSpace U) :
    ConnectedSpace (Q.pieceInterior U) := by
  have he : (Q.pieceInterior U : Set Q.Carrier) = Q.model.interior Q.Carrier ∩ U := by
    ext x
    exact and_comm
  apply isConnected_iff_connectedSpace.mp
  rw [he]
  have hp : IsPreconnected (U : Set Q.Carrier) :=
    isPreconnected_iff_preconnectedSpace.mpr inferInstance
  obtain ⟨x, hx⟩ := (DifferentialGeometry.Topology.Manifold.dense_manifold_interior
    (I := Q.model) (M := U)).nonempty
  exact ⟨⟨x.val, Q.model.isInteriorPoint_iff_isInteriorPoint_val.mp hx, x.property⟩,
    DifferentialGeometry.Topology.Manifold.isPreconnected_manifold_interior_inter_open U hp⟩

theorem locallyConnectedSpace_carrier (Q : CompactCarrier.{u}) :
    LocallyConnectedSpace Q.Carrier := by
  let _ : LocallyPathConnectedSpace (range Q.model) :=
    Q.model.convex_range.locallyPathConnectedSpace
  let _ : LocallyConnectedSpace Q.kind.Space :=
    Q.model.isClosedEmbedding.isEmbedding.toHomeomorph.locallyConnectedSpace
  exact ChartedSpace.locallyConnectedSpace Q.kind.Space Q.Carrier

def carrierComponentOpens (Q : CompactCarrier.{u}) (x : Q.Carrier) : TopologicalSpace.Opens Q.Carrier :=
  let _ : LocallyConnectedSpace Q.Carrier := locallyConnectedSpace_carrier Q
  ⟨connectedComponent x, isOpen_connectedComponent⟩

theorem nonempty_components_of_nonempty (Q : CompactCarrier.{u}) [Nonempty Q.Carrier] :
    Nonempty Q.Components := by
  let _ : LocallyConnectedSpace Q.Carrier := locallyConnectedSpace_carrier Q
  let e := Finite.equivFin (ConnectedComponents Q.Carrier)
  let rep : Fin (Nat.card (ConnectedComponents Q.Carrier)) → Q.Carrier := fun i =>
    (ConnectedComponents.surjective_coe (e.symm i)).choose
  have hrep : ∀ i, ((rep i : Q.Carrier) : ConnectedComponents Q.Carrier) = e.symm i := fun i =>
    (ConnectedComponents.surjective_coe (e.symm i)).choose_spec
  have hmem : ∀ x : Q.Carrier, x ∈ connectedComponent (rep (e x)) := by
    intro x
    have h : ((rep (e x) : Q.Carrier) : ConnectedComponents Q.Carrier) = x := by
      rw [hrep, Equiv.symm_apply_apply]
    exact connectedComponent_eq_iff_mem.mp (ConnectedComponents.coe_eq_coe.mp h).symm
  have hconn : ∀ i, ConnectedSpace (carrierComponentOpens Q (rep i)) := fun i =>
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  refine ⟨{
    count := Nat.card (ConnectedComponents Q.Carrier)
    count_pos := Nat.card_pos
    piece := fun i => carrierComponentOpens Q (rep i)
    closed := fun i => isClosed_connectedComponent
    connected := hconn
    disjoint := ?_
    covers := ?_
    interior_connected := fun i =>
      connectedSpace_pieceInterior_of_connectedSpace Q _ (hconn i) }⟩
  · intro i j hij
    change Disjoint (connectedComponent (rep i)) (connectedComponent (rep j))
    refine connectedComponent_disjoint fun h => hij ?_
    have h' : ((rep i : Q.Carrier) : ConnectedComponents Q.Carrier) = rep j :=
      ConnectedComponents.coe_eq_coe.mpr h
    rw [hrep, hrep] at h'
    exact e.symm.injective h'
  · exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨e x, hmem x⟩

theorem Components.connectedComponent_subset_piece {Q : CompactCarrier.{u}} (D : Q.Components)
    (i : Fin D.count) {x : Q.Carrier} (hx : x ∈ (D.piece i : Set Q.Carrier)) :
    connectedComponent x ⊆ D.piece i :=
  (IsClopen.connectedComponent_subset ⟨D.closed i, (D.piece i).isOpen⟩ hx)

end DifferentialGeometry.Topology.ThreeManifold.CompactCarrier

module

public import DifferentialGeometry.Topology.Manifold.RegularLevel.SublevelPieces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Adapted
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialPreparedRows
public import Mathlib.Tactic.Hint

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold Manifold
open DifferentialGeometry.Manifold.RegularLevel
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

section Sublevel

variable (W : CompactCarrier.{u})

variable (f : W.Carrier → ℝ) (c : ℝ)

variable (hf : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ f)
  (hreg : ∀ x, f x = c → mfderiv W.model 𝓘(ℝ, ℝ) f x ≠ 0)
  (hint : ∀ x, f x = c → x ∈ W.interior)

@[reducible]
def carrierSublevelChartedSpace :
    ChartedSpace (EuclideanHalfSpace 3) {x : W.Carrier // f x ≤ c} :=
  sliceChartedSpace (d := 2) (fun x => f x ≤ c) (fun x => W.model.IsBoundaryPoint x ∨ f x = c)
    (DifferentialGeometry.Topology.Manifold.regularSublevel_sliceCharts W f c hf hreg hint)

theorem carrierSublevel_isManifold :
    letI := carrierSublevelChartedSpace W f c hf hreg hint
    IsManifold (𝓡∂ 3) ∞ {x : W.Carrier // f x ≤ c} :=
  DifferentialGeometry.Topology.Manifold.regularSublevel_isManifold W f c hf hreg hint

theorem carrierSublevel_contMDiff_val :
    letI := carrierSublevelChartedSpace W f c hf hreg hint
    ContMDiff (𝓡∂ 3) W.model ∞ (Subtype.val : {x : W.Carrier // f x ≤ c} → W.Carrier) :=
  DifferentialGeometry.Topology.Manifold.regularSublevel_contMDiff_val W f c hf hreg hint

include hf hreg hint in
def carrierSublevelComponent (i : ConnectedComponents {x : W.Carrier // f x ≤ c}) :
    TopologicalSpace.Opens {x : W.Carrier // f x ≤ c} := by
  have := DifferentialGeometry.Topology.Manifold.locallyConnectedSpace_regularSublevel W f c hf hreg hint
  exact ⟨ConnectedComponents.mk ⁻¹' {i},
    (isOpen_discrete {i}).preimage ConnectedComponents.continuous_coe⟩

theorem coe_carrierSublevelComponent (i : ConnectedComponents {x : W.Carrier // f x ≤ c}) :
    (carrierSublevelComponent W f c hf hreg hint i : Set {x : W.Carrier // f x ≤ c}) =
      ConnectedComponents.mk ⁻¹' {i} :=
  DifferentialGeometry.Topology.Manifold.coe_regularSublevelComponent
    (W := W) (f := f) (c := c) (hf := hf) (hreg := hreg) (hint := hint) i

include hf hreg hint in
def carrierSublevelPiece (i : ConnectedComponents {x : W.Carrier // f x ≤ c}) :
    PieceEmbedding W :=
  letI := carrierSublevelChartedSpace W f c hf hreg hint
  haveI := carrierSublevel_isManifold W f c hf hreg hint
  haveI := DifferentialGeometry.Topology.Manifold.compactSpace_regularSublevel W f c hf.continuous
  haveI := DifferentialGeometry.Topology.Manifold.locallyConnectedSpace_regularSublevel W f c hf hreg hint
  { Piece := carrierSublevelComponent W f c hf hreg hint i
    secondCountable := (Topology.IsEmbedding.subtypeVal.isInducing.comp Topology.IsInducing.subtypeVal :
      Topology.IsInducing (fun q : carrierSublevelComponent W f c hf hreg hint i =>
        ((q : {x : W.Carrier // f x ≤ c}) : W.Carrier))).secondCountableTopology
    compact := isCompact_iff_compactSpace.mp
      ((isClosed_discrete {i}).preimage ConnectedComponents.continuous_coe).isCompact
    connected := by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe i
      apply Subtype.connectedSpace
      change IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
      rw [connectedComponents_preimage_singleton]
      exact isConnected_connectedComponent
    map := fun q => ((q : {x : W.Carrier // f x ≤ c}) : W.Carrier)
    smooth := (carrierSublevel_contMDiff_val W f c hf hreg hint).comp contMDiff_subtype_val
    mfderiv_bijective := by
      intro q
      have h1 : MDifferentiableAt (𝓡∂ 3) W.model
          (Subtype.val : {x : W.Carrier // f x ≤ c} → W.Carrier) q :=
        (carrierSublevel_contMDiff_val W f c hf hreg hint).mdifferentiableAt (by simp)
      have h2 : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3)
          (Subtype.val : carrierSublevelComponent W f c hf hreg hint i →
            {x : W.Carrier // f x ≤ c}) q :=
        (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp q h1 h2
      change Bijective (mfderiv (𝓡∂ 3) W.model
        ((Subtype.val : {x : W.Carrier // f x ≤ c} → W.Carrier) ∘
          (Subtype.val : carrierSublevelComponent W f c hf hreg hint i →
            {x : W.Carrier // f x ≤ c})) q)
      rw [hcomp, DifferentialGeometry.mfderiv_subtype_val]
      exact DifferentialGeometry.Topology.Manifold.regularSublevel_mfderiv_val_bijective W f c hf hreg hint q
    injective := Subtype.val_injective.comp Subtype.val_injective }

theorem range_carrierSublevelPiece (i : ConnectedComponents {x : W.Carrier // f x ≤ c}) :
    range (carrierSublevelPiece W f c hf hreg hint i).map =
      Subtype.val '' (ConnectedComponents.mk ⁻¹' {i}) :=
  DifferentialGeometry.Topology.Manifold.range_regularSublevelPiece
    (W := W) (f := f) (c := c) (hf := hf) (hreg := hreg) (hint := hint) i

variable {W f c hf hreg hint} in
theorem carrierSublevelPiece_isBoundaryPoint_iff
    {i : ConnectedComponents {x : W.Carrier // f x ≤ c}}
    {q : (carrierSublevelPiece W f c hf hreg hint i).Piece} :
    (𝓡∂ 3).IsBoundaryPoint q ↔
      (W.model.IsBoundaryPoint ((carrierSublevelPiece W f c hf hreg hint i).map q) ∨
        f ((carrierSublevelPiece W f c hf hreg hint i).map q) = c) :=
  DifferentialGeometry.Topology.Manifold.regularSublevelPiece_isBoundaryPoint_iff
    (W := W) (f := f) (c := c) (hf := hf) (hreg := hreg) (hint := hint) (i := i) (q := q)

end Sublevel

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

end

section RadialSafeNeighbourhoods

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

instance radialRowsEndEmpty : IsEmpty Models.radialRows.edge.EdgeEnd := by
  change IsEmpty Models.RadialEdgeBundle.radialEdgeBundle.EdgeEnd
  exact Models.radialEdgeEndEmpty

theorem radial_shared_unique (σ : Models.radialRows.SharedFace) :
    σ.val = Models.radialSharedEnd := by
  apply Subtype.ext
  apply Prod.ext
  · exact @Subsingleton.elim (Fin 1) inferInstance _ _
  · exact Models.radial_shared_false σ

theorem radial_shared_indices_unique (σ τ : Models.radialRows.SharedFace) : σ = τ := by
  apply Subtype.ext
  exact (radial_shared_unique σ).trans (radial_shared_unique τ).symm

theorem radial_shared_level (σ : Models.radialRows.SharedFace) : Models.radialRows.sharedSet σ =
    {p | Models.height p = -(1 / 4 : ℝ)} := by
  change Models.RadialTorusSlimCores.radialSlims.endSet σ.val = _
  have he := Models.radial_end_height σ.val
  rw [Models.radial_shared_false σ] at he
  exact he

theorem radial_shared_closure_band : closure (Models.RadialTorusCores.cuspNear : Set Models.carrier.Carrier) ⊆
    {p | -(3 / 8 : ℝ) ≤ Models.height p ∧ Models.height p ≤ -(1 / 8 : ℝ)} := by
  apply closure_minimal
  · intro p hp
    exact ⟨hp.1.le, hp.2.le⟩
  · exact (isClosed_le continuous_const Models.height_continuous).inter
      (isClosed_le Models.height_continuous continuous_const)

theorem radialSharedSafe : SharedSafe Models.radialRows (fun _ => Models.RadialTorusCores.cuspNear) where
  face_subset σ := by
    rw [radial_shared_level]
    intro p hp
    change Models.height p = -(1 / 4 : ℝ) at hp
    change -(3 / 8 : ℝ) < Models.height p ∧ Models.height p < -(1 / 8 : ℝ)
    rw [hp]
    norm_num
  closure_disjoint σ τ hn := (hn (radial_shared_indices_unique σ τ)).elim
  off_edge σ := by
    change Disjoint (closure (Models.RadialTorusCores.cuspNear : Set Models.carrier.Carrier)) Models.RadialEdgeBundle.radialEdgeBundle.edgePiece
    rw [Models.radial_edge_height, disjoint_left]
    intro p hp hq
    have hband := radial_shared_closure_band hp
    change Models.height p ≤ -(3 / 4 : ℝ) at hq
    exact absurd (le_trans hband.1 hq) (by norm_num : ¬ (-(3 / 8 : ℝ) ≤ -(3 / 4)))
  off_region σ := by
    change Disjoint (closure (Models.RadialTorusCores.cuspNear : Set Models.carrier.Carrier)) Models.radialCircleBundle.region
    rw [Models.radialCircleBundle_region, disjoint_left]
    intro p hp hq
    have hband := radial_shared_closure_band hp
    change -(3 / 4 : ℝ) ≤ Models.height p ∧ Models.height p ≤ -(1 / 2 : ℝ) at hq
    exact absurd (le_trans hband.1 hq.2) (by norm_num : ¬ (-(3 / 8 : ℝ) ≤ -(1 / 2)))
  off_external σ i := by
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    rw [disjoint_left]
    intro p hp hq
    have hband := radial_shared_closure_band hp
    have hc := Models.collar_target_height hq
    exact (not_lt_of_ge hband.2) hc

def radialSafe : SafeNeighbourhoods Models.radialRows where
  shared _ := Models.RadialTorusCores.cuspNear
  shared_safe := radialSharedSafe
  cornerBase e := isEmptyElim e
  cornerBase_sub e := isEmptyElim e
  rimBase_mem e := isEmptyElim e
  corner_closure_disjoint e := isEmptyElim e
  corner_off_external e := isEmptyElim e
  corner_off_shared e := isEmptyElim e

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

end

end RadialSafeNeighbourhoods

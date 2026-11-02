import DifferentialGeometry.Topology.Manifold.RegularLevel.BoundarySublevel
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Pieces
import DifferentialGeometry.Topology.Manifold.RegularLevel.SublevelPieces

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold Manifold
open DifferentialGeometry.Manifold.RegularLevel
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem locallyConnectedSpace_euclideanHalfSpace_three :
    LocallyConnectedSpace (EuclideanHalfSpace 3) :=
  DifferentialGeometry.Topology.Manifold.locallyConnectedSpace_euclideanHalfSpace_three

section Sublevel

variable (W : CompactCarrier.{u})

theorem exists_boundary_sliceChart_carrier (x : W.Carrier) (hb : W.model.IsBoundaryPoint x)
    {U : Set W.Carrier} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ Φ : PartialDiffeomorph W.model ((𝓡∂ 3).prod 𝓘(ℝ, Fin 0 → ℝ)) W.Carrier
        (EuclideanHalfSpace 3 × (Fin 0 → ℝ)) ∞,
      x ∈ Φ.source ∧ Φ.source ⊆ U ∧ ((Φ x).1.1 0 = 0 ↔ W.model.IsBoundaryPoint x) :=
  DifferentialGeometry.Topology.Manifold.exists_boundary_sliceChart_regularSublevel W x hb hU hxU

variable (f : W.Carrier → ℝ) (c : ℝ)

theorem carrierSublevel_sliceCharts (hf : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x, f x = c → mfderiv W.model 𝓘(ℝ, ℝ) f x ≠ 0)
    (hint : ∀ x, f x = c → x ∈ W.interior) :
    ∀ x, f x ≤ c → ∃ p : PartialDiffeomorph W.model ((𝓡∂ 3).prod 𝓘(ℝ, Fin 0 → ℝ)) W.Carrier
        (EuclideanHalfSpace 3 × (Fin 0 → ℝ)) ∞ × ℝ,
      0 ≤ p.2 ∧ x ∈ p.1.source ∧
      (∀ y ∈ p.1.source, f y ≤ c ↔ ((p.1 y).2 = 0 ∧ p.2 ≤ (p.1 y).1.1 0)) ∧
      ((p.1 x).1.1 0 = p.2 ↔ (W.model.IsBoundaryPoint x ∨ f x = c)) :=
  DifferentialGeometry.Topology.Manifold.regularSublevel_sliceCharts W f c hf hreg hint

variable (hf : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ f)
  (hreg : ∀ x, f x = c → mfderiv W.model 𝓘(ℝ, ℝ) f x ≠ 0)
  (hint : ∀ x, f x = c → x ∈ W.interior)

@[reducible]
def carrierSublevelChartedSpace :
    ChartedSpace (EuclideanHalfSpace 3) {x : W.Carrier // f x ≤ c} :=
  sliceChartedSpace (d := 2) (fun x => f x ≤ c) (fun x => W.model.IsBoundaryPoint x ∨ f x = c)
    (carrierSublevel_sliceCharts W f c hf hreg hint)

theorem carrierSublevel_isManifold :
    letI := carrierSublevelChartedSpace W f c hf hreg hint
    IsManifold (𝓡∂ 3) ∞ {x : W.Carrier // f x ≤ c} :=
  DifferentialGeometry.Topology.Manifold.regularSublevel_isManifold W f c hf hreg hint

theorem carrierSublevel_contMDiff_val :
    letI := carrierSublevelChartedSpace W f c hf hreg hint
    ContMDiff (𝓡∂ 3) W.model ∞ (Subtype.val : {x : W.Carrier // f x ≤ c} → W.Carrier) :=
  DifferentialGeometry.Topology.Manifold.regularSublevel_contMDiff_val W f c hf hreg hint

theorem carrierSublevel_mfderiv_val_bijective (x : {x : W.Carrier // f x ≤ c}) :
    letI := carrierSublevelChartedSpace W f c hf hreg hint
    Bijective (mfderiv (𝓡∂ 3) W.model
      (Subtype.val : {x : W.Carrier // f x ≤ c} → W.Carrier) x) :=
  DifferentialGeometry.Topology.Manifold.regularSublevel_mfderiv_val_bijective W f c hf hreg hint x

variable {W f c} in
theorem carrierSublevel_isBoundaryPoint_iff {x : {x : W.Carrier // f x ≤ c}} :
    letI := carrierSublevelChartedSpace W f c hf hreg hint
    (𝓡∂ 3).IsBoundaryPoint x ↔ (W.model.IsBoundaryPoint x.1 ∨ f x.1 = c) :=
  DifferentialGeometry.Topology.Manifold.regularSublevel_isBoundaryPoint_iff
    (W := W) (f := f) (c := c) hf hreg hint

theorem compactSpace_carrierSublevel (hfc : Continuous f) :
    CompactSpace {x : W.Carrier // f x ≤ c} :=
  DifferentialGeometry.Topology.Manifold.compactSpace_regularSublevel W f c hfc

include hf hreg hint in
theorem locallyConnectedSpace_carrierSublevel :
    LocallyConnectedSpace {x : W.Carrier // f x ≤ c} :=
  DifferentialGeometry.Topology.Manifold.locallyConnectedSpace_regularSublevel W f c hf hreg hint

include hf hreg hint in
def carrierSublevelComponent (i : ConnectedComponents {x : W.Carrier // f x ≤ c}) :
    TopologicalSpace.Opens {x : W.Carrier // f x ≤ c} := by
  have := locallyConnectedSpace_carrierSublevel W f c hf hreg hint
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
  haveI := compactSpace_carrierSublevel W f c hf.continuous
  haveI := locallyConnectedSpace_carrierSublevel W f c hf hreg hint
  { Piece := carrierSublevelComponent W f c hf hreg hint i
    secondCountable := (Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal :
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
      exact carrierSublevel_mfderiv_val_bijective W f c hf hreg hint q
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

theorem exists_pieces_of_regular_sublevel (W : CompactCarrier.{u}) (f : W.Carrier → ℝ) (c : ℝ)
    (hf : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x, f x = c → mfderiv W.model 𝓘(ℝ, ℝ) f x ≠ 0)
    (hint : ∀ x, f x = c → x ∈ W.interior) :
    ∃ (m : ℕ) (P : Fin m → PieceEmbedding W),
      (⋃ k, range (P k).map) = {x | f x ≤ c} ∧
      Pairwise (fun k k' => Disjoint (range (P k).map) (range (P k').map)) ∧
      ∀ k q, (𝓡∂ 3).IsBoundaryPoint q ↔
        (W.model.IsBoundaryPoint ((P k).map q) ∨ f ((P k).map q) = c) :=
  DifferentialGeometry.Topology.Manifold.exists_pieces_of_regular_sublevel W f c hf hreg hint

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

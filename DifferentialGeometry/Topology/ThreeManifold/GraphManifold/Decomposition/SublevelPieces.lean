module

public import DifferentialGeometry.Topology.Manifold.RegularLevel.SublevelPieces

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

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

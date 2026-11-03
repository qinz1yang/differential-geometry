module

public import DifferentialGeometry.Topology.Connected.FibreComponents
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimRimChart
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.GlobalFaceFunctionsWithCorners
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCutGeometry
public import DifferentialGeometry.Topology.Connected.LocalFacesFiniteComponents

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
  {D : CutChoice A} {R : CutRows A D}

theorem JunctionRimFacts.circle_region_finite_components (G : JunctionRimFacts A D R) :
    ∃ (m : ℕ) (Bm : Fin m → Set W.Carrier), (∀ i, IsCompact (Bm i)) ∧
      (∀ i, IsConnected (Bm i)) ∧ Pairwise (Disjoint on Bm) ∧ D.M₃ = ⋃ i, Bm i := by
  have hlc : LocallyConnectedSpace R.circle.cbase :=
    locallyConnectedSpace_of_local_faces fun c hc => by
      obtain ⟨U, hcU, L, φ, -, -, hφ, hsurj, hcb⟩ := G.local_faces c hc
      exact ⟨U, hcU, L, φ, fun f hf => (hφ f hf).1, hsurj, hcb⟩
  let T := {x : R.circle.domain // R.circle.proj x ∈ R.circle.cbase}
  let g : T → W.Carrier := fun x => ((x.1 : R.circle.domain) : W.Carrier)
  have hg : Topology.IsEmbedding g :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  have hrange : range g = R.circle.region := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.1, y.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  have hcomp : IsCompact R.circle.region :=
    R.circleFacts.proper R.circle.cbase R.circle.cbase_compact
  have : CompactSpace T := by
    rw [← isCompact_univ_iff, hg.isCompact_iff, image_univ, hrange]
    exact hcomp
  let f : T → R.circle.cbase := fun x => ⟨R.circle.proj x.1, x.2⟩
  have hf : Continuous f := (R.circle.proj.continuous.comp continuous_subtype_val).subtype_mk _
  have hfs : Surjective f := fun z => by
    obtain ⟨x, hx⟩ := R.circle.proj_surjective z.1
    exact ⟨⟨x, hx ▸ z.2⟩, Subtype.ext hx⟩
  have hfib : ∀ z : R.circle.cbase, IsConnected (f ⁻¹' {z}) := by
    intro z
    have hc := R.circle.isConnected_fibre z.1
    have himg : g '' (f ⁻¹' {z}) = R.circle.fibre z.1 := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.1, congrArg Subtype.val hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hy ▸ z.2⟩, Subtype.ext hy, rfl⟩
    rw [← himg] at hc
    exact ⟨hc.nonempty.of_image,
      hg.isInducing.isPreconnected_image.mp hc.isPreconnected⟩
  have hopen : ∀ x : T, IsOpen (connectedComponent x) :=
    isOpen_connectedComponent_of_fibres hf hfs hfib fun z => isOpen_connectedComponent
  obtain ⟨m, Bm, hc, hcon, -, hd, hU⟩ := exists_finite_components_of_embedding hg hopen
  refine ⟨m, Bm, hc, hcon, hd, ?_⟩
  rw [← CutChoice.region_circleBundleOfCut_eq_M₃ D R.circleFacts]
  exact hrange.symm.trans hU

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

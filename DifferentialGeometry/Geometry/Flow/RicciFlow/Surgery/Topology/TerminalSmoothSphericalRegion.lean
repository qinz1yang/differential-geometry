module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SmoothCutCapTransitionInstance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalSphericalRegion
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingFromOpen
public import DifferentialGeometry.Topology.ThreeManifold.SphericalRegion
public import DifferentialGeometry.Topology.ThreeManifold.SphericalRegionOpen

@[expose] public section

noncomputable section
open Set Manifold
open DifferentialGeometry.Topology.Handle (chartedSpaceOfHomeomorph isManifoldOfHomeomorph
  contMDiff_homeomorph_of_chartedSpaceOfHomeomorph
  contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph)
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

namespace OrientedThreeStage.IncomingSlab

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

theorem TerminalLimitMetric.exists_smoothSphericalRegion_terminal_component
    (L : G.TerminalLimitMetric) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ ≤ η →
      ∃ C2 q : ℝ, 1 ≤ C2 ∧ 0 < q ∧
        ∀ (A : ℝ) (y : G.terminalRegularOpen), 0 < A → q < 4 * C2 * A →
          metricScalarAt L.metric y ≤ A → ¬ IsCompact (connectedComponent y) →
          ∃ (ι : Type u) (v : ι → G.terminalRegularOpen)
            (neck : ∀ i, Geometry.Neck.SpatialNeck L.metric δ (v i)) (level : ι → ℝ)
            (b : Finset ι) (C : Set G.terminalRegularOpen)
            (S : SmoothSphericalRegion P) (label : {i // i ∈ b} ≃ S.Boundary),
            b.Nonempty ∧ IsConnected (interior C) ∧
            y ∈ interior C ∧ y.val ∈ interior S.region ∧
            C ⊆ connectedComponent y ∧ S.region = Subtype.val '' C ∧
            (∀ x ∈ C, metricScalarAt L.metric x ≤ 8 * C2^2 * A) ∧
            frontier C = ⋃ i ∈ b, range (fun z : Sphere 2 => (neck i).map (z, level i)) ∧
            (∀ x ∈ frontier C, 2 * A < metricScalarAt L.metric x) ∧
            (∀ i z, (S.sphere (label i) z).val = ((neck i.val).map (z, level i.val)).val) ∧
            ∀ i ∈ b, |level i| ≤ 3 ∧
              IsSmoothEmbedding SphereModel Topology.Manifold.ThreeSpaceModel ∞ (fun z : Sphere 2 => (neck i).map (z, level i)) ∧
              (∀ z ∈ (univ ×ˢ Icc (-101 : ℝ) 101 : Set Geometry.Neck.Cylinder),
                2 * A < metricScalarAt L.metric ((neck i).map z) ∧
                  metricScalarAt L.metric ((neck i).map z) ≤ 8 * C2^2 * A) ∧
              (neck i).cylindricalChart.metricCloseOn L.metric δ
                {z : (neck i).cylindricalChart.domain | z.val.2 ∈ Icc (-101 : ℝ) 101} ∧
              (∀ z t, t ∈ Icc (-101 : ℝ) 101 → (z, t) ∈ (neck i).cylindricalChart.domain) := by
  obtain ⟨η, hη, hregion⟩ := L.exists_connected_spherical_region
  refine ⟨η, hη, ?_⟩
  intro δ hδ hδη
  obtain ⟨C2, q, hC2, hq, hregion⟩ := hregion δ hδ hδη
  refine ⟨C2, q, hC2, hq, ?_⟩
  intro A y hA hqA hyA hnoncompact
  obtain ⟨ι, v, neck, level, b, C, hb, hcompact, hconnected, hinteriorconnected,
    _, hy, hcomponent, hscalar, hdisjoint, hfrontier, hfrontierscalar, hatlas, hnecks⟩ :=
    hregion A y hA hqA hyA hnoncompact
  obtain ⟨charts, hmanifold, hinduced, hboundary, hinterior⟩ := hatlas
  let _ : ChartedSpace (EuclideanHalfSpace 3) C := charts
  let _ : IsManifold (𝓡∂ 3) ∞ C := hmanifold
  classical
  let _ : Fintype {i // i ∈ b} := Fintype.ofFinite _
  have hmem (i : {i // i ∈ b}) (z : Sphere 2) : (neck i.val).map (z, level i.val) ∈ C :=
    hcompact.isClosed.frontier_subset
      (hfrontier.symm ▸ mem_iUnion₂.mpr ⟨i.val, i.property, mem_range_self z⟩)
  let sphere : {i // i ∈ b} → C(Sphere 2, C) := fun i =>
    ⟨fun z => ⟨(neck i.val).map (z, level i.val), hmem i z⟩,
      ((hnecks i.val i.property).2.1.contMDiff.continuous).subtype_mk _⟩
  have hsphere : ∀ i, IsSmoothEmbedding (𝓡 2) ThreeModel ∞
      (fun z : Sphere 2 => (sphere i z).val) := fun i => (hnecks i.val i.property).2.1
  have hspheredisjoint : Pairwise fun i j => Disjoint (range (sphere i)) (range (sphere j)) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro z ⟨p, hp⟩ ⟨q, hq⟩
    exact disjoint_left.mp
      (hdisjoint i.property j.property (fun h => hij (Subtype.ext h)))
      ⟨p, congrArg Subtype.val hp⟩ ⟨q, congrArg Subtype.val hq⟩
  have hsphereboundary : (𝓡∂ 3).boundary C = ⋃ i, range (sphere i) := by
    ext z
    constructor
    · intro hz
      have hzfront : z.val ∈ frontier C := hboundary ▸ mem_image_of_mem Subtype.val hz
      obtain ⟨i, hi, p, hp⟩ := mem_iUnion₂.mp (hfrontier ▸ hzfront)
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, p, Subtype.ext hp⟩
    · intro hz
      obtain ⟨i, p, hp⟩ := mem_iUnion.mp hz
      have hzfront : z.val ∈ frontier C := hfrontier.symm ▸
        mem_iUnion₂.mpr ⟨i.val, i.property, p, congrArg Subtype.val hp⟩
      rw [← hboundary] at hzfront
      obtain ⟨w, hw, hwz⟩ := hzfront
      exact Subtype.ext hwz ▸ hw
  obtain ⟨S, label, hSregion, hSsphere⟩ := DifferentialGeometry.Topology.ThreeManifold.exists_smoothSphericalRegion_of_manifoldWithBoundary
    G.terminalRegularOpen C hcompact hconnected hinduced
      (by rw [hinterior]; exact hinteriorconnected) sphere hsphere hspheredisjoint hsphereboundary
  have hyambient : y.val ∈ interior S.region := by
    rw [hSregion]
    have hopen : IsOpen (Subtype.val '' interior C : Set P.Carrier) :=
      G.terminalRegularOpen.isOpenEmbedding'.isOpenMap _ isOpen_interior
    exact interior_maximal (image_mono interior_subset) hopen (mem_image_of_mem Subtype.val hy)
  exact ⟨ι, v, neck, level, b, C, S, label, hb, hinteriorconnected, hy, hyambient,
    hcomponent, hSregion, hscalar, hfrontier, hfrontierscalar, hSsphere, hnecks⟩

end OrientedThreeStage.IncomingSlab

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

namespace OrientedThreeStage.IncomingSlab

variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

theorem exists_smoothSphericalRegion_of_isCompact_connectedComponent
    (y : G.terminalRegularOpen) (hcompact : IsCompact (connectedComponent y)) :
    ∃ S : SmoothSphericalRegion P,
      S.region = Subtype.val '' connectedComponent y ∧ IsEmpty S.Boundary ∧
      S.interiorImage = Subtype.val '' connectedComponent y := by
  let _ : LocallyConnectedSpace G.terminalRegularOpen :=
    ChartedSpace.locallyConnectedSpace ThreeSpace G.terminalRegularOpen
  exact exists_smoothSphericalRegion_of_isOpen_isCompact_isConnected
    (G.terminalRegularOpen.isOpenEmbedding'.isOpenMap _ isOpen_connectedComponent)
    (hcompact.image continuous_subtype_val)
    (isConnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn)

end OrientedThreeStage.IncomingSlab
end DifferentialGeometry.RicciFlow.Surgery.Topology

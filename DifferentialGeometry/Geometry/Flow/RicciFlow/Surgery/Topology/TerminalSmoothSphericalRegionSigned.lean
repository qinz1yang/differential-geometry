module

public import Mathlib.Topology.Order.Compact
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalSphericalRegion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalScalarSublevel
public import DifferentialGeometry.Topology.Connected.SublevelNeighborhood
public import DifferentialGeometry.Topology.Manifold.SmoothTwoSidedCollarAmbient
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransitionInstance
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingFromOpen
public import DifferentialGeometry.Topology.ThreeManifold.SphericalRegionOpen
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalScalarSeparation
public import DifferentialGeometry.Topology.ThreeManifold.SphericalRegion

public section

noncomputable section
open Set Manifold
open DifferentialGeometry.Topology (SmoothTwoSidedCollar symmetricOpenInterval)
open DifferentialGeometry.Topology.Handle (chartedSpaceOfHomeomorph isManifoldOfHomeomorph
  contMDiff_homeomorph_of_chartedSpaceOfHomeomorph
  contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph)
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

namespace OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature

variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.exists_connected_compact_neighborhood_scalar_sublevel_component
    (L : G.TerminalLimitMetric) (A : ℝ) (c : ConnectedComponents G.terminalRegularOpen)
    (hc : ∃ x : G.terminalRegularOpen, ConnectedComponents.mk x = c ∧
      metricScalarAt L.metric x ≤ A) :
    ∃ U : Set G.terminalRegularOpen,
      IsOpen U ∧ IsConnected U ∧ IsCompact (closure U) ∧
      closure U ⊆ {x | ConnectedComponents.mk x = c} ∧
      {x | ConnectedComponents.mk x = c ∧ metricScalarAt L.metric x ≤ A} ⊆ U ∧
      ∀ x ∈ frontier (closure U), A < metricScalarAt L.metric x := by
  obtain ⟨x, rfl, hx⟩ := hc
  let : LocallyPathConnectedSpace G.terminalRegularOpen :=
    ChartedSpace.locallyPathConnectedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace G.terminalRegularOpen
  let : LocallyCompactSpace G.terminalRegularOpen :=
    ChartedSpace.locallyCompactSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace G.terminalRegularOpen
  let C : Set G.terminalRegularOpen := connectedComponent x
  have hCopen : IsOpen C := isOpen_connectedComponent
  have hCclosed : IsClosed C := isClosed_connectedComponent
  have hCconn : IsConnected C := isConnected_connectedComponent
  have hK : IsCompact {z : G.terminalRegularOpen | z ∈ C ∧ metricScalarAt L.metric z ≤ A} :=
    (L.isCompact_scalar_sublevel A).of_isClosed_subset
      (hCclosed.inter (isClosed_le (metricScalar_smooth L.metric).continuous continuous_const))
      (fun _ hz => hz.2)
  have hne : ({z : G.terminalRegularOpen | z ∈ C ∧ metricScalarAt L.metric z ≤ A}).Nonempty :=
    ⟨x, mem_connectedComponent, hx⟩
  obtain ⟨U, hUopen, hUconn, hUcompact, hUclosure, hUlow, hUbarrier⟩ :=
    DifferentialGeometry.Topology.exists_isOpen_isConnected_isCompact_closure_sublevel_subset
      hCopen hCclosed hCconn hK hne
  have hlow : {z : G.terminalRegularOpen |
      ConnectedComponents.mk z = ConnectedComponents.mk x ∧
        metricScalarAt L.metric z ≤ A} ⊆ U := by
    intro z hz
    exact hUlow ⟨ConnectedComponents.coe_eq_coe'.mp hz.1, hz.2⟩
  refine ⟨U, hUopen, hUconn, hUcompact, ?_, hlow, hUbarrier⟩
  intro z hz
  exact ConnectedComponents.coe_eq_coe'.mpr (hUclosure hz)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.exists_connected_compact_neighborhood_scalar_sublevel_component_with_bound
    (L : G.TerminalLimitMetric) {A B : ℝ}
    (y : G.terminalRegularOpen)
    (hyA : metricScalarAt L.metric y ≤ A) :
    ∃ (U : Set G.terminalRegularOpen) (A' : ℝ),
      IsOpen U ∧ IsConnected U ∧ IsCompact (closure U) ∧
      closure U ⊆ {x : G.terminalRegularOpen | ConnectedComponents.mk x = ConnectedComponents.mk y} ∧
      {x : G.terminalRegularOpen |
        ConnectedComponents.mk x = ConnectedComponents.mk y ∧ metricScalarAt L.metric x ≤ A} ⊆ U ∧
      A < A' ∧ B < A' ∧
      ∀ x ∈ closure U, metricScalarAt L.metric x ≤ A' := by
  obtain ⟨U, hUopen, hUconn, hUcompact, hUcomponent, hUlow, _⟩ :=
    L.exists_connected_compact_neighborhood_scalar_sublevel_component
      A (ConnectedComponents.mk y) ⟨y, rfl, hyA⟩
  obtain ⟨x₀, hx₀, hmax⟩ := hUcompact.exists_isMaxOn
    ⟨y, subset_closure (hUlow ⟨rfl, hyA⟩)⟩
    ((metricScalar_smooth L.metric).continuous.continuousOn)
  let A' := max (A + 1) (max (B + 1) (metricScalarAt L.metric x₀ + 1))
  have hAA' : A < A' := by
    dsimp [A']
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hBA' : B < A' := by
    dsimp [A']
    exact lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
  refine ⟨U, A', hUopen, hUconn, hUcompact, hUcomponent, hUlow, hAA', hBA', ?_⟩
  intro x hx
  exact (hmax hx).trans (by
    dsimp [A']
    exact (le_add_of_nonneg_right (by norm_num)).trans
      ((le_max_right _ _).trans (le_max_right _ _)))

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.exists_connected_compact_region_covering_scalar_sublevel_of_compact_connected_neighborhood
    (L : G.TerminalLimitMetric) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ ≤ η →
      ∃ C2 q : ℝ, 1 ≤ C2 ∧ 0 < q ∧
        ∀ (A : ℝ) (y : G.terminalRegularOpen), 0 < A →
          metricScalarAt L.metric y ≤ A → ¬ IsCompact (connectedComponent y) →
          ∃ U : Set G.terminalRegularOpen, ∃ A' : ℝ, ∃ C : Set G.terminalRegularOpen,
            IsOpen U ∧ IsConnected U ∧ IsCompact (closure U) ∧
            closure U ⊆ {x | ConnectedComponents.mk x = ConnectedComponents.mk y} ∧
            {x | ConnectedComponents.mk x = ConnectedComponents.mk y ∧
              metricScalarAt L.metric x ≤ A} ⊆ U ∧
            A < A' ∧ q < 4 * C2 * A' ∧
            IsCompact C ∧ IsConnected C ∧ IsConnected (interior C) ∧
            closure (interior C) = C ∧ y ∈ interior C ∧
            {x | x ∈ connectedComponent y ∧ metricScalarAt L.metric x ≤ A} ⊆ interior C ∧
            closure U ⊆ interior C ∧ C ⊆ connectedComponent y ∧
            (∀ x ∈ C, metricScalarAt L.metric x ≤ 8 * C2^2 * A') := by
  obtain ⟨η, hη, hregion⟩ := L.exists_connected_spherical_region
  refine ⟨η, hη, ?_⟩
  intro δ hδ hδη
  obtain ⟨C2, q, hC2, hq, hregion⟩ := hregion δ hδ hδη
  refine ⟨C2, q, hC2, hq, ?_⟩
  intro A y hA hyA hnoncompact
  obtain ⟨U, A', hUopen, hUconn, hUcompact, hUcomponent, hUlow, hAA', hApos⟩ :=
    L.exists_connected_compact_neighborhood_scalar_sublevel_component_with_bound
      (B := q + 1) y hyA
  have hA'pos : 0 < A' := lt_trans hA hAA'
  have hqA' : q < 4 * C2 * A' := by
    have hC2pos : 0 < C2 := lt_of_lt_of_le zero_lt_one hC2
    nlinarith
  obtain ⟨ι, v, neck, level, b, C, hb, hcompact, hconn, hinteriorconn,
    hregular, hyint, hcomponent, hscalar, hdisjoint, hfrontier,
    hfrontierscalar, hatlas, hnecks⟩ :=
      hregion A' y hA'pos hqA' (hyA.trans hAA'.le) hnoncompact
  have hUscalar : ∀ x ∈ U, metricScalarAt L.metric x ≤ A' := by
    intro x hx
    exact hApos.2 x (subset_closure hx)
  have hyU : y ∈ U := hUlow ⟨rfl, hyA⟩
  have hyC : y ∈ C := interior_subset hyint
  have hdisj : Disjoint U (frontier C) := by
    apply disjoint_left.mpr
    intro x hxU hxfront
    nlinarith [hUscalar x hxU, hfrontierscalar x hxfront]
  have hUint : U ⊆ interior C :=
    DifferentialGeometry.Topology.isPreconnected_subset_interior_of_meets_of_disjoint_frontier
      hUconn.isPreconnected ⟨y, hyU, hyC⟩ hdisj
  have hCsub : closure U ⊆ C := by
    rw [← hregular]
    exact closure_mono hUint
  have hUclosureInterior : closure U ⊆ interior C := by
    intro x hx
    by_contra hxint
    have hxfront : x ∈ frontier C :=
      ⟨subset_closure (hCsub hx), hxint⟩
    nlinarith [hApos.2 x hx, hfrontierscalar x hxfront]
  have hlowA : {x : G.terminalRegularOpen |
      x ∈ connectedComponent y ∧ metricScalarAt L.metric x ≤ A} ⊆ interior C := by
    intro x hx
    have hxU := hUlow ⟨ConnectedComponents.coe_eq_coe'.mpr hx.1, hx.2⟩
    exact hUint hxU
  exact ⟨U, A', C, hUopen, hUconn, hUcompact, hUcomponent, hUlow, hAA', hqA',
    hcompact, hconn, hinteriorconn, hregular, hyint, hlowA, hUclosureInterior,
    hcomponent, hscalar⟩

open DifferentialGeometry.Topology in
theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.exists_connected_spherical_region_with_signed_collar
    (L : G.TerminalLimitMetric) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ ≤ η →
      ∃ C2 q : ℝ, 1 ≤ C2 ∧ 0 < q ∧
        ∀ (A : ℝ) (y : G.terminalRegularOpen), 0 < A → q < 4 * C2 * A →
          metricScalarAt L.metric y ≤ A → ¬ IsCompact (connectedComponent y) →
          ∃ (ι : Type u) (v : ι → G.terminalRegularOpen)
            (neck : ∀ i, Geometry.Neck.SpatialNeck L.metric δ (v i)) (level : ι → ℝ)
            (b : Finset ι) (C : Set G.terminalRegularOpen),
            b.Nonempty ∧ IsCompact C ∧ IsConnected C ∧ IsConnected (interior C) ∧
            closure (interior C) = C ∧
            y ∈ interior C ∧ C ⊆ connectedComponent y ∧
            (∀ x ∈ C, metricScalarAt L.metric x ≤ 8 * C2^2 * A) ∧
            (b : Set ι).PairwiseDisjoint
              (fun i => range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck i).map (z, level i))) ∧
            frontier C = ⋃ i ∈ b, range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck i).map (z, level i)) ∧
            (∀ x ∈ frontier C, 2 * A < metricScalarAt L.metric x) ∧
            (∃ charts : ChartedSpace (EuclideanHalfSpace 3) C,
              let _ := charts
              IsManifold (𝓡∂ 3) ∞ C ∧
                IsSmoothEmbedding (𝓡∂ 3) CapCore.ThreeSpaceModel ∞ (Subtype.val : C → G.terminalRegularOpen) ∧
                Subtype.val '' ((𝓡∂ 3).boundary C) = frontier C ∧
                Subtype.val '' ((𝓡∂ 3).interior C) = interior C) ∧
            ∀ i ∈ b, |level i| ≤ 3 ∧
              IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.SphereModel CapCore.ThreeSpaceModel ∞ (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck i).map (z, level i)) ∧
              (∀ z ∈ (univ ×ˢ Icc (-101 : ℝ) 101 : Set Geometry.Neck.Cylinder),
                2 * A < metricScalarAt L.metric ((neck i).map z) ∧
                  metricScalarAt L.metric ((neck i).map z) ≤ 8 * C2^2 * A) ∧
              (neck i).cylindricalChart.metricCloseOn L.metric δ
                {z : (neck i).cylindricalChart.domain | z.val.2 ∈ Icc (-101 : ℝ) 101} ∧
              (∀ z t, t ∈ Icc (-101 : ℝ) 101 → (z, t) ∈ (neck i).cylindricalChart.domain) ∧
              ∃ r σ : ℝ, 0 < r ∧ r ≤ 1 ∧ (σ = 1 ∨ σ = -1) ∧
                (∀ z, ∀ t ∈ Ioo (-r) r, (z, level i + σ * t) ∈ (neck i).map.source) ∧
                (∀ z, ∀ t ∈ Ioo (-r) r,
                  (neck i).map (z, level i + σ * t) ∈ C ↔ t ≤ 0) ∧
                ∀ z, ∀ t ∈ Ioo (-r) r,
                  (neck i).map (z, level i + σ * t) ∈ interior C ↔ t < 0 := by
  obtain ⟨η, hη, hregion⟩ := L.exists_disjoint_spherical_region_with_boundary_atlas
  refine ⟨η, hη, ?_⟩
  intro δ hδ hδη
  obtain ⟨C2, q, hC2, hq, hregion⟩ := hregion δ hδ hδη
  refine ⟨C2, q, hC2, hq, ?_⟩
  intro A y hA hqA hyA hnoncompact
  obtain ⟨ι, v, neck, level, b, K, hb, hK, hregular, hlow, hcomponent, hscalar,
    hdisjoint, hfrontier, hfrontier_scalar, hatlas, hnecks⟩ :=
    hregion A y hA hqA hyA hnoncompact
  obtain ⟨charts, hmanifold, _, hboundary, hinterior⟩ := hatlas
  let _ : ChartedSpace (EuclideanHalfSpace 3) K := charts
  let _ : IsManifold (𝓡∂ 3) ∞ K := hmanifold
  let _ : LocallyConnectedSpace G.terminalRegularOpen :=
    ChartedSpace.locallyConnectedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace G.terminalRegularOpen
  let C := connectedComponentIn K y
  let F : ι → Set G.terminalRegularOpen := fun i =>
    range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck i).map (z, level i))
  classical
  let b' := b.filter fun i => (F i ∩ C).Nonempty
  have hsub : C ⊆ K := connectedComponentIn_subset K y
  have hyK : y ∈ interior K := hlow ⟨mem_connectedComponent, hyA⟩
  have hyC : y ∈ C := mem_connectedComponentIn (interior_subset hyK)
  have hfrontsub : frontier C ⊆ frontier K := frontier_connectedComponentIn_subset K y
  have hyint : y ∈ interior C :=
    (mem_interior_iff_notMem_frontier hyC).mpr fun hyfront => (hfrontsub hyfront).2 hyK
  have hs : ∀ i : {i // i ∈ b}, IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞
      (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck i.val).map (z, level i.val)) :=
    fun i => (hnecks i.val i.property).2.1
  have hfrontall : frontier K =
      ⋃ i : {i // i ∈ b}, range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck i.val).map (z, level i.val)) := by
    simpa only [iUnion_subtype] using hfrontier
  have hatlasCore : ∃ charts : ChartedSpace (EuclideanHalfSpace 3) K,
      let _ := charts
      IsManifold (𝓡∂ 3) ∞ K ∧
        Subtype.val '' ((𝓡∂ 3).boundary K) = frontier K ∧
        Subtype.val '' ((𝓡∂ 3).interior K) = interior K :=
    ⟨charts, hmanifold, hboundary, hinterior⟩
  obtain ⟨hcompact, hconn, hreg, hconnint, hfrontC⟩ :=
    connectedComponentIn_spherical_boundary hK hregular
    (fun (i : {i // i ∈ b}) (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) => (neck i.val).map (z, level i.val)) hs hfrontall hyK hatlasCore
  have hfront : frontier C = ⋃ i ∈ b', F i := by
    change frontier (connectedComponentIn K y) = ⋃ i ∈ b', F i
    rw [hfrontC]
    ext z
    simp only [b', Finset.mem_filter, mem_iUnion, Subtype.exists, exists_prop, F]
    tauto
  have hb' : b'.Nonempty := by
    by_contra hn
    have hfrontempty : frontier C = ∅ := by
      rw [hfront, Finset.not_nonempty_iff_eq_empty.mp hn]
      simp
    have hall : connectedComponent y ⊆ interior C :=
      isPreconnected_subset_interior_of_meets_of_disjoint_frontier isPreconnected_connectedComponent
        ⟨y, mem_connectedComponent, hyC⟩
        (by rw [hfrontempty]; exact disjoint_empty _)
    exact hnoncompact (hcompact.of_isClosed_subset isClosed_connectedComponent
      (hall.trans interior_subset))
  have hb'sub : b' ⊆ b := Finset.filter_subset _ _
  have hselected : (b' : Set ι).PairwiseDisjoint F := by
    intro i hi j hj hij
    exact hdisjoint (hb'sub hi) (hb'sub hj) hij
  have hatlasC : ∃ charts : ChartedSpace (EuclideanHalfSpace 3) C,
      let _ := charts
      IsManifold (𝓡∂ 3) ∞ C ∧
        IsSmoothEmbedding (𝓡∂ 3) CapCore.ThreeSpaceModel ∞ (Subtype.val : C → G.terminalRegularOpen) ∧
        Subtype.val '' ((𝓡∂ 3).boundary C) = frontier C ∧
        Subtype.val '' ((𝓡∂ 3).interior C) = interior C := by
    have hlevel (i : {i // i ∈ b'}) : |level i.val| < δ⁻¹ := by
      have hlen : (3 : ℝ) < δ⁻¹ :=
        (lt_inv_comm₀ (by norm_num) (neck i.val).eps_pos).mpr
          (by linarith only [(neck i.val).eps_small])
      exact ((hnecks i.val (hb'sub i.property)).1).trans_lt hlen
    apply Geometry.Neck.exists_isManifold_of_finite_spatial_neck_levels L.metric
      (fun i : {i // i ∈ b'} => v i.val) (fun i => neck i.val)
      (fun i => level i.val) hlevel (fun _ => Diffeomorph.refl DifferentialGeometry.Geometry.Neck.SphereModel (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) ∞)
    · intro i j hij
      simpa only [Diffeomorph.coe_refl, id_eq] using
        hselected i.property j.property (fun heq => hij (Subtype.ext heq))
    · exact hreg
    · intro x hx
      obtain ⟨i, hi, z, hz⟩ := mem_iUnion₂.mp (hfront ▸ hx)
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, z, hz⟩
  refine ⟨ι, v, neck, level, b', C, hb', hcompact, hconn, hconnint, hreg, hyint,
    hsub.trans hcomponent, (fun x hx => hscalar x (hsub hx)), hselected, hfront,
    (fun x hx => hfrontier_scalar x (hfrontsub hx)), hatlasC, ?_⟩
  intro i hi
  obtain ⟨hlevel, hsmooth, hscalar, hclose, hsource, r, σ, hr, hr1, hσ,
    hsrc, hside, hinside⟩ := hnecks i (hb'sub hi)
  have hzero (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) : (neck i).map (z, level i) ∈ C := by
    have hzfront : (neck i).map (z, level i) ∈ frontier C :=
      hfront.symm ▸ mem_iUnion₂.mpr ⟨i, hi, mem_range_self z⟩
    exact hcompact.isClosed.frontier_subset hzfront
  obtain ⟨hsideC, hinsideC⟩ := (neck i).signed_collar_connectedComponentIn
    hsrc hside hinside hzero
  exact ⟨hlevel, hsmooth, hscalar, hclose, hsource, r, σ, hr, hr1, hσ, hsrc,
    hsideC, hinsideC⟩

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.exists_smoothSphericalRegion_terminal_component_with_signed_collar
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
            frontier C = ⋃ i ∈ b, range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck i).map (z, level i)) ∧
            (∀ x ∈ frontier C, 2 * A < metricScalarAt L.metric x) ∧
            (∀ i z, (S.sphere (label i) z).val = ((neck i.val).map (z, level i.val)).val) ∧
            ∀ i ∈ b, |level i| ≤ 3 ∧
              IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.SphereModel ThreeManifold.CapCore.ThreeSpaceModel ∞ (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (neck i).map (z, level i)) ∧
              (∀ z ∈ (univ ×ˢ Icc (-101 : ℝ) 101 : Set Geometry.Neck.Cylinder),
                2 * A < metricScalarAt L.metric ((neck i).map z) ∧
                  metricScalarAt L.metric ((neck i).map z) ≤ 8 * C2^2 * A) ∧
              (neck i).cylindricalChart.metricCloseOn L.metric δ
                {z : (neck i).cylindricalChart.domain | z.val.2 ∈ Icc (-101 : ℝ) 101} ∧
              (∀ z t, t ∈ Icc (-101 : ℝ) 101 → (z, t) ∈ (neck i).cylindricalChart.domain) ∧
              ∃ r σ : ℝ, 0 < r ∧ r ≤ 1 ∧ (σ = 1 ∨ σ = -1) ∧
                (∀ z, ∀ t ∈ Ioo (-r) r, (z, level i + σ * t) ∈ (neck i).map.source) ∧
                (∀ z, ∀ t ∈ Ioo (-r) r,
                  (neck i).map (z, level i + σ * t) ∈ C ↔ t ≤ 0) ∧
                (∀ z, ∀ t ∈ Ioo (-r) r,
                  (neck i).map (z, level i + σ * t) ∈ interior C ↔ t < 0) ∧
                ∃ c : SmoothTwoSidedCollar DifferentialGeometry.Geometry.Neck.SphereModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
                    (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => ((neck i).map (z, level i)).val),
                  c.radius < r ∧
                  ∀ q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × symmetricOpenInterval c.radius,
                    c.toFun q = ((neck i).map (q.1, level i + σ * (q.2 : ℝ))).val ∧
                    (c.toFun q ∈ S.region ↔ (q.2 : ℝ) ≤ 0) ∧
                    (c.toFun q ∈ interior S.region ↔ (q.2 : ℝ) < 0) := by
  obtain ⟨η, hη, hregion⟩ := L.exists_connected_spherical_region_with_signed_collar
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
  have hmem (i : {i // i ∈ b}) (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) : (neck i.val).map (z, level i.val) ∈ C :=
    hcompact.isClosed.frontier_subset
      (hfrontier.symm ▸ mem_iUnion₂.mpr ⟨i.val, i.property, mem_range_self z⟩)
  let sphere : {i // i ∈ b} → C(DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, C) := fun i =>
    ⟨fun z => ⟨(neck i.val).map (z, level i.val), hmem i z⟩,
      ((hnecks i.val i.property).2.1.contMDiff.continuous).subtype_mk _⟩
  have hsphere : ∀ i, IsSmoothEmbedding (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => (sphere i z).val) := fun i => (hnecks i.val i.property).2.1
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
  refine ⟨ι, v, neck, level, b, C, S, label, hb, hinteriorconnected, hy, hyambient,
    hcomponent, hSregion, hscalar, hfrontier, hfrontierscalar, hSsphere, ?_⟩
  intro i hi
  obtain ⟨hl, hsmooth, hscalar, hclose, hdomain, r, σ, hr, hr1, hσ,
    hsource, hside, hinside⟩ := hnecks i hi
  have hslice (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) : (z, level i) ∈ (neck i).map.source := by
    simpa only [mul_zero, add_zero] using hsource z 0 ⟨neg_lt_zero.mpr hr, hr⟩
  obtain ⟨c₀, hcr, _, hcoord⟩ :=
    DifferentialGeometry.Topology.exists_smoothTwoSidedCollar_of_signed_partialDiffeomorph_graph
      (neck i).map (fun _ => level i) contMDiff_const hslice σ hσ hr
  let c := c₀.mapAmbient (Subtype.val : G.terminalRegularOpen → P.Carrier)
    (DifferentialGeometry.isLocalDiffeomorph_subtype_val G.terminalRegularOpen)
    Subtype.val_injective
  refine ⟨hl, hsmooth, hscalar, hclose, hdomain, r, σ, hr, hr1, hσ,
    hsource, hside, hinside, c, hcr, ?_⟩
  intro q
  have ht : (q.2 : ℝ) ∈ Ioo (-r) r := by
    have hq : -c₀.radius < (q.2 : ℝ) ∧ (q.2 : ℝ) < c₀.radius := q.2.property
    constructor <;> linarith
  have hmap : c.toFun q = ((neck i).map (q.1, level i + σ * (q.2 : ℝ))).val :=
    congrArg Subtype.val (hcoord q)
  refine ⟨hmap, ?_, ?_⟩
  · rw [hmap, hSregion, Subtype.val_injective.mem_set_image]
    exact hside q.1 q.2 ht
  · rw [hmap, hSregion, DifferentialGeometry.Topology.Embedding.interior_image_of_isOpenEmbedding
      G.terminalRegularOpen.isOpenEmbedding', Subtype.val_injective.mem_set_image]
    exact hinside q.1 q.2 ht

end OrientedThreeStage.IncomingSlab

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric

module

public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.ZeroDomains
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryWholeFiberCharts
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesStageSubmersion
public import DifferentialGeometry.Geometry.Fibration.EdgeRimFibre
public import DifferentialGeometry.Topology.Manifold.OneManifold.Embedding

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Handle

namespace DifferentialGeometry.Geometry.Collapse.BoundaryStage

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold
attribute [local instance] DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc
attribute [local instance] DifferentialGeometry.Geometry.Collapse.connectedSpace_pieceInterior_top

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
  {M : BoundaryCompletion W g}
  {Bscale : BoundaryScale W g w Λ}
  {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM}
  {Φ : Slots P M F}
  {D : AugmentedData P M Bscale F Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

namespace Chain

variable (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)

theorem edgeData_eq_of_stageMap_zero_eq (h0 : Φ.stageTags 0 = Finset.univ) {p q : W.Carrier}
    (h : C.stageMap 0 q = C.stageMap 0 p) :
    C.stageMap 1 q = C.stageMap 1 p ∧ C.heightRatio q = C.heightRatio p := by
  have hE : C.E q = C.E p := by
    rw [← C.stageMap_zero_eq_E h0, ← C.stageMap_zero_eq_E h0]
    exact h
  refine ⟨?_, ?_⟩
  · change Φ.stageProj 1 (C.E q) = Φ.stageProj 1 (C.E p)
    rw [hE]
  · change heightCoord M Bscale F P (C.E q) / scaleMarker M Bscale F P (C.E q) =
      heightCoord M Bscale F P (C.E p) / scaleMarker M Bscale F P (C.E p)
    rw [hE]

end Chain

structure BoundarySmoothWholeFiberSpec (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (Bs : Bases C) : Prop where
  circle_chart : ∀ y ∈ Bs.base 0, SmoothProductChartAt W.model (𝓡 1) (F := Circle) 2
    (C.stageMap 0) (Bs.source 0) (Bs.base 0) y
  slim_chart : ∀ y ∈ Bs.base 2,
    SmoothProductChartAt W.model (𝓡 2) (F := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.ClosureSphere.{0}) 1
        (C.stageMap 2) (Bs.source 2) (Bs.base 2) y ∨
      SmoothProductChartAt W.model ((𝓡 1).prod (𝓡 1)) (F := Circle × Circle) 1
        (C.stageMap 2) (Bs.source 2) (Bs.base 2) y
  edge_chart : ∀ y ∈ Bs.base 1, SmoothDiskChartAt W.model 1 (C.stageMap 1) C.heightRatio
    (4 * Δ) (Bs.source 1) (Bs.base 1) y
  source_buffered : ∀ st, Bs.source st ⊆ {p | ENNReal.ofReal 5 < distanceToBoundary W g p}

namespace BoundarySmoothWholeFiberSpec

variable {C : Chain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
  (WF : BoundarySmoothWholeFiberSpec C Bs)
include WF

theorem circle_fibre : ∀ y ∈ Bs.base 0, Nonempty (Bs.fibre 0 y ≃ₜ Circle) :=
  fun y hy => (WF.circle_chart y hy).nonempty_fibre_homeomorph

theorem slim_fibre : ∀ y ∈ Bs.base 2,
    Nonempty (Bs.fibre 2 y ≃ₜ Metric.sphere (0 : E3) 1) ∨
      Nonempty (Bs.fibre 2 y ≃ₜ Circle × Circle) := by
  intro y hy
  rcases WF.slim_chart y hy with h | h
  · obtain ⟨e⟩ := h.nonempty_fibre_homeomorph
    exact Or.inl ⟨e.trans Homeomorph.ulift⟩
  · exact Or.inr h.nonempty_fibre_homeomorph

theorem edge_fibre : ∀ y ∈ Bs.base 1, ∃ ed : Bs.fibre 1 y ≃ₜ ClosedCell 2,
    Subtype.val '' (ed ⁻¹' {x : ClosedCell 2 | ‖x.1‖ = 1}) =
      Bs.fibre 1 y ∩ {p | C.heightRatio p = 4 * Δ} :=
  fun y hy => (WF.edge_chart y hy).fibre_disk_rim

omit WF in
theorem circleFibre_subset_rim (h0 : Φ.stageTags 0 = Finset.univ)
    {y : BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
      (Fin P.cusp.count)} (hy : y ∈ Bs.base 1)
    {p : W.Carrier} (hp : p ∈ Bs.fibre 1 y) (hT : C.heightRatio p = 4 * Δ) :
    Bs.fibre 0 (C.stageMap 0 p) ⊆ Bs.fibre 1 y ∩ {q | C.heightRatio q = 4 * Δ} := by
  intro q hq
  have hpy : C.stageMap 1 p = y := hp.2
  have hqp : C.stageMap 0 q = C.stageMap 0 p := hq.2
  obtain ⟨h1, h2⟩ := C.edgeData_eq_of_stageMap_zero_eq h0 hqp
  have hqy : C.stageMap 1 q = y := h1.trans hpy
  have hqT : C.heightRatio q = 4 * Δ := h2.trans hT
  refine ⟨⟨?_, hqy⟩, hqT⟩
  rw [Bs.edge_source_eq]
  exact ⟨by rw [mem_preimage, hqy]; exact hy, le_of_eq hqT⟩

theorem rim_eq_circleFibre_of_mem_source (h0 : Φ.stageTags 0 = Finset.univ)
    {y : BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
      (Fin P.cusp.count)} (hy : y ∈ Bs.base 1)
    {p : W.Carrier} (hp : p ∈ Bs.fibre 1 y) (hT : C.heightRatio p = 4 * Δ)
    (h0p : p ∈ Bs.source 0) :
    Bs.fibre 1 y ∩ {q | C.heightRatio q = 4 * Δ} = Bs.fibre 0 (C.stageMap 0 p) := by
  have hb0 : C.stageMap 0 p ∈ Bs.base 0 := by
    rw [← Bs.image_eq 0]
    exact mem_image_of_mem _ h0p
  obtain ⟨ec⟩ := WF.circle_fibre _ hb0
  obtain ⟨ed, hed⟩ := WF.edge_fibre y hy
  let f : Circle → W.Carrier := fun z => (ec.symm z).val
  let d : CellBoundary 2 → W.Carrier := fun x => (ed.symm (cellBoundaryInclusion 2 x)).val
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp ec.symm.isEmbedding
  have hd : IsEmbedding d := IsEmbedding.subtypeVal.comp
    (ed.symm.isEmbedding.comp ((show Isometry (cellBoundaryInclusion 2) from fun _ _ => rfl).isEmbedding))
  have hrf : range f = Bs.fibre 0 (C.stageMap 0 p) := by
    ext q
    constructor
    · rintro ⟨z, rfl⟩
      exact (ec.symm z).2
    · intro hq
      exact ⟨ec ⟨q, hq⟩, by simp [f]⟩
  have hrd : range d = Bs.fibre 1 y ∩ {q | C.heightRatio q = 4 * Δ} := by
    rw [← hed]
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨ed.symm (cellBoundaryInclusion 2 x), ?_, rfl⟩
      change ‖(ed (ed.symm (cellBoundaryInclusion 2 x))).1‖ = 1
      rw [Homeomorph.apply_symm_apply]
      exact x.2
    · rintro ⟨u, hu, rfl⟩
      refine ⟨⟨(ed u).1, hu⟩, ?_⟩
      change (ed.symm ⟨(ed u).1, _⟩).val = u.val
      have : (⟨(ed u).1, le_of_eq hu⟩ : ClosedCell 2) = ed u := rfl
      rw [this, Homeomorph.symm_apply_apply]
  have hsub : range f ⊆ range d := by
    rw [hrf, hrd]
    exact circleFibre_subset_rim (C := C) (Bs := Bs) h0 hy hp hT
  rw [← hrd, ← hrf]
  exact (DifferentialGeometry.Topology.Manifold.OneManifold.circle_range_eq_cellBoundary_range hf hd hsub).symm

theorem diskRim_of_rim_subset_source (h0 : Φ.stageTags 0 = Finset.univ)
    (hrim : ∀ y ∈ Bs.base 1, ∀ p ∈ Bs.fibre 1 y, C.heightRatio p = 4 * Δ → p ∈ Bs.source 0) :
    ∀ y ∈ Bs.base 1, ∀ p ∈ Bs.fibre 1 y, C.heightRatio p = 4 * Δ → p ∈ Bs.source 0 ∧
      Bs.fibre 1 y ∩ {q | C.heightRatio q = 4 * Δ} = Bs.fibre 0 (C.stageMap 0 p) :=
  fun y hy p hp hT => ⟨hrim y hy p hp hT,
    WF.rim_eq_circleFibre_of_mem_source h0 hy hp hT (hrim y hy p hp hT)⟩

end BoundarySmoothWholeFiberSpec

end DifferentialGeometry.Geometry.Collapse.BoundaryStage

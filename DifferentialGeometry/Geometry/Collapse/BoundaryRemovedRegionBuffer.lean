module

public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.Chain
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceDecomposition
public import DifferentialGeometry.Topology.MetricSpace.BoundaryNeighbourhood

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

namespace BoundaryCollar

variable {W : CompactCarrier.{0}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ}
  {A : ℝ → ℝ} {w₀ ε : ℝ} (P : BoundaryCollar W g K A w₀ ε)

theorem isOpen_cuspNeighbourhood (b : Fin P.cusp.count) : IsOpen (P.cuspNeighborhood b) :=
  letI : EMetricSpace W.Carrier := inducedEMetricSpace g
  show IsOpen (P.cuspNeighborhood b) from by
    have hset : P.cuspNeighborhood b =
        Metric.thickening 35 (P.cusp.component b) := by
      ext x
      rw [Metric.mem_thickening_iff_exists_edist_lt]
      simp only [cuspNeighborhood]
      constructor
      · rintro ⟨y, hy, hxy⟩
        exact ⟨y, hy, by
          rw [edist_comm]
          exact hxy⟩
      · rintro ⟨y, hy, hxy⟩
        exact ⟨y, hy, by
          change edist y x < ENNReal.ofReal 35
          simpa only [edist_comm] using hxy⟩
    rw [hset]
    have h := DifferentialGeometry.Topology.compl_interior_union_subset_of_ball_cover
      (Bd := P.cusp.component b) (C := Metric.thickening 35 (P.cusp.component b))
      (Z := ∅) (r := 35) subset_rfl
    have hsub : Metric.thickening 35 (P.cusp.component b) ⊆
        interior (Metric.thickening 35 (P.cusp.component b)) := by
      intro x hx
      by_contra hxi
      exact (h (by rw [empty_union]; exact hxi)) hx
    rw [Set.Subset.antisymm hsub interior_subset]
    exact isOpen_interior

theorem mem_cuspNeighbourhood_of_distanceToBoundary_lt {p : W.Carrier}
    (hp : distanceToBoundary W g p < ENNReal.ofReal 35) :
    ∃ b : Fin P.cusp.count, p ∈ P.cuspNeighborhood b :=
  letI : EMetricSpace W.Carrier := inducedEMetricSpace g
  show ∃ b : Fin P.cusp.count, p ∈ P.cuspNeighborhood b from by
    have hdist : distanceToBoundary W g p = Metric.infEDist p (W.model.boundary W.Carrier) := by
      rw [distanceToBoundary, Metric.infEDist, iInf_subtype]
      rfl
    rw [hdist] at hp
    have hmem : p ∈ Metric.thickening 35 (W.model.boundary W.Carrier) := by
      rwa [Metric.mem_thickening_iff_infEDist_lt]
    have hC : Metric.thickening 35 (W.model.boundary W.Carrier) ⊆
        ⋃ i, Metric.thickening 35 (P.cusp.component i) := by
      rw [← P.cusp.covers, Metric.thickening_iUnion]
    have h := DifferentialGeometry.Topology.compl_interior_union_subset_of_ball_cover
      (Bd := W.model.boundary W.Carrier)
      (C := ⋃ i, Metric.thickening 35 (P.cusp.component i)) (Z := ∅) (r := 35) hC
    have hpint : p ∈ interior (⋃ i, Metric.thickening 35 (P.cusp.component i)) := by
      by_contra hpni
      have hpcompl : p ∈ (interior (∅ ∪ ⋃ i,
          Metric.thickening 35 (P.cusp.component i)))ᶜ := by
        rw [empty_union]
        exact hpni
      exact (h hpcompl) hmem
    have hpC : p ∈ ⋃ i, Metric.thickening 35 (P.cusp.component i) := interior_subset hpint
    rw [mem_iUnion] at hpC
    obtain ⟨b, hb⟩ := hpC
    refine ⟨b, ?_⟩
    rw [Metric.mem_thickening_iff_exists_edist_lt] at hb
    obtain ⟨y, hy, hpy⟩ := hb
    exact ⟨y, hy, by
      change edist y p < ENNReal.ofReal 35
      simpa only [edist_comm] using hpy⟩

end BoundaryCollar

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

namespace BoundaryStageChain

variable (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)

theorem M₁_subset_buffer (Z : Set W.Carrier) :
    (interior (Z ∪ C.cuspCores))ᶜ ⊆
      {p | ENNReal.ofReal 35 ≤ distanceToBoundary W g p} :=
  letI : EMetricSpace W.Carrier := inducedEMetricSpace g
  show (interior (Z ∪ C.cuspCores))ᶜ ⊆
      {p | ENNReal.ofReal 35 ≤ distanceToBoundary W g p} from by
    have hdist : ∀ x, distanceToBoundary W g x =
        Metric.infEDist x (W.model.boundary W.Carrier) := by
      intro x
      rw [distanceToBoundary, Metric.infEDist, iInf_subtype]
      rfl
    intro p hp
    change ENNReal.ofReal 35 ≤ distanceToBoundary W g p
    rw [hdist p]
    have hcomp : p ∈ (Metric.thickening 35 (W.model.boundary W.Carrier))ᶜ := by
      refine DifferentialGeometry.Topology.compl_interior_union_subset_of_ball_cover
        (Bd := W.model.boundary W.Carrier) (C := C.cuspCores) (Z := Z) (r := 35) ?_ hp
      intro x hx
      have hx' : distanceToBoundary W g x < ENNReal.ofReal 35 := by
        rw [hdist x]
        rwa [Metric.mem_thickening_iff_infEDist_lt] at hx
      obtain ⟨i, hi⟩ := S.boundaryCollar.toBoundaryCollar.mem_cuspNeighbourhood_of_distanceToBoundary_lt
        hx'
      exact mem_iUnion.mpr ⟨i, Or.inl hi⟩
    have hnot : ¬ Metric.infEDist p (W.model.boundary W.Carrier) < ENNReal.ofReal 35 := by
      simpa only [mem_compl_iff, Metric.mem_thickening_iff_infEDist_lt] using hcomp
    exact not_lt.mp hnot

end BoundaryStageChain

theorem BoundaryInitialCoresSpec.M₁_subset_buffer
    {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} (ZC : BoundaryInitialCoresSpec C) :
    ZC.M₁ ⊆ {p | ENNReal.ofReal 35 ≤ distanceToBoundary W g p} :=
  C.M₁_subset_buffer ZC.union

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Collapse.BoundaryStage

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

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
  {Φ : Slots P M F} {D : AugmentedData P M Bscale F Φ}
  {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

namespace BoundaryRemovedRegionBuffer

theorem M₁_subset_buffer
    (C : Chain (D := D) Kj Ξ Sg eg c cw bcut bder κ) (Z : Set W.Carrier) :
    (interior (Z ∪ C.cuspCores))ᶜ ⊆
      {p | ENNReal.ofReal 35 ≤ distanceToBoundary W g p} :=
  letI : EMetricSpace W.Carrier := inducedEMetricSpace g
  show (interior (Z ∪ C.cuspCores))ᶜ ⊆
      {p | ENNReal.ofReal 35 ≤ distanceToBoundary W g p} from by
    have hdist : ∀ x, distanceToBoundary W g x =
        Metric.infEDist x (W.model.boundary W.Carrier) := by
      intro x
      rw [distanceToBoundary, Metric.infEDist, iInf_subtype]
      rfl
    intro p hp
    change ENNReal.ofReal 35 ≤ distanceToBoundary W g p
    rw [hdist p]
    have hcomp : p ∈ (Metric.thickening 35 (W.model.boundary W.Carrier))ᶜ := by
      refine DifferentialGeometry.Topology.compl_interior_union_subset_of_ball_cover
        (Bd := W.model.boundary W.Carrier) (C := C.cuspCores) (Z := Z) (r := 35) ?_ hp
      intro x hx
      have hx' : distanceToBoundary W g x < ENNReal.ofReal 35 := by
        rw [hdist x]
        rwa [Metric.mem_thickening_iff_infEDist_lt] at hx
      obtain ⟨i, hi⟩ :=
        BoundaryCollar.mem_cuspNeighbourhood_of_distanceToBoundary_lt P.toBoundaryCollar hx'
      exact mem_iUnion.mpr ⟨i, Or.inl hi⟩
    have hnot : ¬ Metric.infEDist p (W.model.boundary W.Carrier) < ENNReal.ofReal 35 := by
      simpa only [mem_compl_iff, Metric.mem_thickening_iff_infEDist_lt] using hcomp
    exact not_lt.mp hnot

end BoundaryRemovedRegionBuffer

end DifferentialGeometry.Geometry.Collapse.BoundaryStage

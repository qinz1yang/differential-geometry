module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesLocalizationEdgeB
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesStageRank

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Analysis
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open scoped ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

def circleRatioSet : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :=
  ⋃ j : S.CircleIdx,
    ratioPiece (S.circleKappa j) (S.circleMarker j) (S.rho j.1) 1

def edgeRatioSet : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :=
  ⋃ j : S.EdgeIdx,
    ratioPiece (S.edgeKappa j) (S.edgeMarker j) (S.rho j.1) Δ

def slimRatioSet : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :=
  ⋃ j : S.SlimIdx,
    ratioPiece (S.slimKappa j) (S.slimMarker j) (S.rho j.1) (10 ^ 5 * Δ)

def ratioSet : Fin 3 → Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :=
  ![S.circleRatioSet, S.edgeRatioSet, S.slimRatioSet]

theorem isOpen_ratioSet (st : Fin 3) : IsOpen (S.ratioSet st) := by
  fin_cases st
  · exact isOpen_iUnion fun j => isOpen_ratioPiece _ _ _ _
  · exact isOpen_iUnion fun j => isOpen_ratioPiece _ _ _ _
  · exact isOpen_iUnion fun j => isOpen_ratioPiece _ _ _ _

end BoundarySupplyCore

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

def baseSource (st : Fin 3) : Set W.Carrier :=
  {p | C.toChain.stageMap st p ∈ S.ratioSet st ∧
    (st = 1 → C.toChain.heightRatio p ≤ 4 * Δ)}

def baseSet (st : Fin 3) :
    Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :=
  C.toChain.stageMap st '' C.baseSource st

include C in
theorem baseSource_zero_eq : C.baseSource 0 = C.toChain.stageMap 0 ⁻¹' S.ratioSet 0 := by
  ext p
  simp [baseSource]

include C in
theorem baseSource_two_eq : C.baseSource 2 = C.toChain.stageMap 2 ⁻¹' S.ratioSet 2 := by
  ext p
  simp [baseSource]

include C in
theorem baseSource_one_eq : C.baseSource 1 =
    C.toChain.stageMap 1 ⁻¹' S.ratioSet 1 ∩ {p | C.toChain.heightRatio p ≤ 4 * Δ} := by
  ext p
  simp [baseSource]

include C in
theorem baseSource_eq_preimage {st : Fin 3} (hst : st ≠ 1) :
    C.baseSource st = C.toChain.stageMap st ⁻¹' C.baseSet st := by
  ext p
  constructor
  · intro hp
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p', hp', hfp⟩
    refine ⟨?_, fun h => absurd h hst⟩
    rw [← hfp]
    exact hp'.1

include C in
theorem baseSource_one_eq_preimage : C.baseSource 1 =
    C.toChain.stageMap 1 ⁻¹' C.baseSet 1 ∩ {p | C.toChain.heightRatio p ≤ 4 * Δ} := by
  ext p
  constructor
  · intro hp
    exact ⟨⟨p, hp, rfl⟩, hp.2 rfl⟩
  · rintro ⟨⟨p', hp', hfp⟩, hT⟩
    refine ⟨?_, fun _ => hT⟩
    rw [← hfp]
    exact hp'.1

include C in
theorem circle_source_loc {p : W.Carrier} (hp : p ∈ C.baseSource 0) :
    ∃ (j : S.CircleIdx) (q : W.pieceInterior ⊤), q.val = p ∧
      (letI := inducedMetricSpace S.completion.metric; dist q j.1 < 200 * S.rho j.1) ∧
      ‖S.circleEta j.1 q‖ < 401 / 100 := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp.1
  obtain ⟨q, hq, hd, hη⟩ := C.circle_loc j hj
  exact ⟨j, q, hq, hd, hη⟩

include C in
theorem slim_source_loc {p : W.Carrier} (hp : p ∈ C.baseSource 2) :
    ∃ (j : S.SlimIdx) (q : W.pieceInterior ⊤), q.val = p ∧
      (letI := inducedMetricSpace S.completion.metric;
        dist q j.1 < 1000000 * Δ * S.rho j.1) ∧
      |S.slimEta j.1 q| < 401 / 100 * (10 ^ 5 * Δ) := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp.1
  obtain ⟨q, hq, hd, hη⟩ := C.slim_loc j hj
  exact ⟨j, q, hq, hd, hη⟩

include C in
theorem edge_source_loc {p : W.Carrier} (hp : p ∈ C.baseSource 1) :
    ∃ (j : S.EdgeIdx) (q : W.pieceInterior ⊤), q.val = p ∧
      (letI := inducedMetricSpace S.completion.metric; dist q j.1 < 100 * Δ * S.rho j.1) ∧
      |S.edgeEta j.1 q| < 401 / 100 * Δ ∧ S.edgeHeightRaw q < 401 / 100 * Δ := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp.1
  obtain ⟨q, hq, hd, hη, ht⟩ := C.edge_loc j hj (hp.2 rfl)
  exact ⟨j, q, hq, hd, hη, ht⟩

include C in
theorem baseSource_plateau (st : Fin 3) {p : W.Carrier} (hp : p ∈ C.baseSource st) :
    (actualSlots S).cutoff st (C.toChain.stage st.castSucc p) = 1 := by
  obtain ⟨-, hΔ, -⟩ := C.std
  fin_cases st
  · obtain ⟨j, q, rfl, hd, hη⟩ := C.circle_source_loc hp
    exact C.circle_plateau_cutoff j hd (by linarith)
  · obtain ⟨j, q, rfl, hd, hη, ht⟩ := C.edge_source_loc hp
    exact C.edge_plateau_cutoff j hd (by linarith) (by linarith)
  · obtain ⟨j, q, rfl, hd, hη⟩ := C.slim_source_loc hp
    exact C.slim_plateau_cutoff j hd (by linarith)

include C in
theorem baseSet_eq_later_native (st : Fin 3) :
    C.baseSet st = C.toChain.later st ''
      (C.toChain.nativeStageMap st '' C.baseSource st) := by
  rw [Set.image_image]
  exact Set.image_congr fun p _ => C.toChain.factor st p

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

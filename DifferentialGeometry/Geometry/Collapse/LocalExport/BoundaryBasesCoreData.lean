import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesLocalizationEdgeB
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesStageRank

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

attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  connectedSpace_interior_BDRY2

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

def circleRatioSet_BBP : Set (BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)) :=
  ⋃ j : S.CircleIdx_BAUGD,
    ratioPiece_BBP (S.circleKappa_BBP j) (S.circleMarker_BAUGD j) (S.rho j.1) 1

def edgeRatioSet_BBP : Set (BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)) :=
  ⋃ j : S.EdgeIdx_BAUGD,
    ratioPiece_BBP (S.edgeKappa_BBP j) (S.edgeMarker_BAUGD j) (S.rho j.1) Δ

def slimRatioSet_BBP : Set (BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)) :=
  ⋃ j : S.SlimIdx_BAUGD,
    ratioPiece_BBP (S.slimKappa_BBP j) (S.slimMarker_BAUGD j) (S.rho j.1) (10 ^ 5 * Δ)

def ratioSet_BBP : Fin 3 → Set (BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)) :=
  ![S.circleRatioSet_BBP, S.edgeRatioSet_BBP, S.slimRatioSet_BBP]

theorem isOpen_ratioSet_BBP (st : Fin 3) : IsOpen (S.ratioSet_BBP st) := by
  fin_cases st
  · exact isOpen_iUnion fun j => isOpen_ratioPiece_BBP _ _ _ _
  · exact isOpen_iUnion fun j => isOpen_ratioPiece_BBP _ _ _ _
  · exact isOpen_iUnion fun j => isOpen_ratioPiece_BBP _ _ _ _

end BoundarySupplyCore

namespace BoundaryGaf02ChainE

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedDataPV3 S (actualSlotsV2_BAUGD S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryGaf02ChainE DP Kj Ξ c cw bcut bder κ cadj)

def baseSource_BBP (st : Fin 3) : Set W.Carrier :=
  {p | C.toChain.stageMap st p ∈ S.ratioSet_BBP st ∧
    (st = 1 → C.toChain.heightRatio p ≤ 4 * Δ)}

def baseSet_BBP (st : Fin 3) :
    Set (BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)) :=
  C.toChain.stageMap st '' C.baseSource_BBP st

include C in
theorem baseSource_zero_eq_BBP : C.baseSource_BBP 0 = C.toChain.stageMap 0 ⁻¹' S.ratioSet_BBP 0 := by
  ext p
  simp [baseSource_BBP]

include C in
theorem baseSource_two_eq_BBP : C.baseSource_BBP 2 = C.toChain.stageMap 2 ⁻¹' S.ratioSet_BBP 2 := by
  ext p
  simp [baseSource_BBP]

include C in
theorem baseSource_one_eq_BBP : C.baseSource_BBP 1 =
    C.toChain.stageMap 1 ⁻¹' S.ratioSet_BBP 1 ∩ {p | C.toChain.heightRatio p ≤ 4 * Δ} := by
  ext p
  simp [baseSource_BBP]

include C in
theorem baseSource_eq_preimage_BBP {st : Fin 3} (hst : st ≠ 1) :
    C.baseSource_BBP st = C.toChain.stageMap st ⁻¹' C.baseSet_BBP st := by
  ext p
  constructor
  · intro hp
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p', hp', hfp⟩
    refine ⟨?_, fun h => absurd h hst⟩
    rw [← hfp]
    exact hp'.1

include C in
theorem baseSource_one_eq_preimage_BBP : C.baseSource_BBP 1 =
    C.toChain.stageMap 1 ⁻¹' C.baseSet_BBP 1 ∩ {p | C.toChain.heightRatio p ≤ 4 * Δ} := by
  ext p
  constructor
  · intro hp
    exact ⟨⟨p, hp, rfl⟩, hp.2 rfl⟩
  · rintro ⟨⟨p', hp', hfp⟩, hT⟩
    refine ⟨?_, fun _ => hT⟩
    rw [← hfp]
    exact hp'.1

include C in
theorem circle_source_loc_BBP {p : W.Carrier} (hp : p ∈ C.baseSource_BBP 0) :
    ∃ (j : S.CircleIdx_BAUGD) (q : W.pieceInterior ⊤), q.val = p ∧
      (letI := inducedMetricSpace S.completion.metric; dist q j.1 < 200 * S.rho j.1) ∧
      ‖S.circleEta_BIF j.1 q‖ < 401 / 100 := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp.1
  obtain ⟨q, hq, hd, hη⟩ := C.circle_final_loc_BBP j hj
  exact ⟨j, q, hq, hd, hη⟩

include C in
theorem slim_source_loc_BBP {p : W.Carrier} (hp : p ∈ C.baseSource_BBP 2) :
    ∃ (j : S.SlimIdx_BAUGD) (q : W.pieceInterior ⊤), q.val = p ∧
      (letI := inducedMetricSpace S.completion.metric;
        dist q j.1 < 1000000 * Δ * S.rho j.1) ∧
      |S.slimEta_BIF j.1 q| < 401 / 100 * (10 ^ 5 * Δ) := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp.1
  obtain ⟨q, hq, hd, hη⟩ := C.slim_final_loc_BBP j hj
  exact ⟨j, q, hq, hd, hη⟩

include C in
theorem edge_source_loc_BBP {p : W.Carrier} (hp : p ∈ C.baseSource_BBP 1) :
    ∃ (j : S.EdgeIdx_BAUGD) (q : W.pieceInterior ⊤), q.val = p ∧
      (letI := inducedMetricSpace S.completion.metric; dist q j.1 < 100 * Δ * S.rho j.1) ∧
      |S.edgeEta_BIF j.1 q| < 401 / 100 * Δ ∧ S.edgeHeightRaw q < 401 / 100 * Δ := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp.1
  obtain ⟨q, hq, hd, hη, ht⟩ := C.edge_final_loc_BBP j hj (hp.2 rfl)
  exact ⟨j, q, hq, hd, hη, ht⟩

include C in
theorem baseSource_plateau_BBP (st : Fin 3) {p : W.Carrier} (hp : p ∈ C.baseSource_BBP st) :
    (actualSlotsV2_BAUGD S).cutoff st (C.toChain.stage st.castSucc p) = 1 := by
  obtain ⟨-, hΔ, -⟩ := C.std
  fin_cases st
  · obtain ⟨j, q, rfl, hd, hη⟩ := C.circle_source_loc_BBP hp
    exact C.circle_plateau_cutoff_BBP j hd (by linarith)
  · obtain ⟨j, q, rfl, hd, hη, ht⟩ := C.edge_source_loc_BBP hp
    exact C.edge_plateau_cutoff_BBP j hd (by linarith) (by linarith)
  · obtain ⟨j, q, rfl, hd, hη⟩ := C.slim_source_loc_BBP hp
    exact C.slim_plateau_cutoff_BBP j hd (by linarith)

include C in
theorem baseSet_eq_later_native_BBP (st : Fin 3) :
    C.baseSet_BBP st = C.toChain.laterV2_BAUGD st ''
      (C.toChain.nativeStageMap_BIFc st '' C.baseSource_BBP st) := by
  rw [Set.image_image]
  exact Set.image_congr fun p _ => C.toChain.final_factor_V2_BAUGD st p

end BoundaryGaf02ChainE

end DifferentialGeometry.Geometry.Collapse

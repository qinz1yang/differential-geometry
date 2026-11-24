module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesCoreData
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesEdgeParentData
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeParentOfCore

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

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

include C in
theorem rank_eq_src (hβ2 : β 2 ≤ 1 / 10000000) (hγ : γ ≤ 1 / 2) (hσ : σc ≤ 1 / 4)
    (hb : b ≤ 1 / (1000 * Δ)) (st : Fin 3) {p : W.Carrier} (hp : p ∈ C.baseSource st) :
    C.toChain.stageRank st p = gafStageDim st := by
  have hΔ : 0 < Δ := C.std.2.1
  have hratio : (401 / 100 : ℝ) < 6 := by norm_num
  fin_cases st
  · obtain ⟨j, q, rfl, hd, hη⟩ := C.circle_source_loc hp
    exact C.stage_rank_eq_circle hβ2 hγ j hd (hη.trans hratio)
  · obtain ⟨j, q, rfl, hd, hη, ht⟩ := C.edge_source_loc hp
    exact C.stage_rank_eq_edge hσ hb j hd
      (hη.trans (mul_lt_mul_of_pos_right hratio hΔ))
      (ht.trans (mul_lt_mul_of_pos_right hratio hΔ))
  · obtain ⟨j, q, rfl, hd, hη⟩ := C.slim_source_loc hp
    exact C.stage_rank_eq_slim j hd
      (hη.trans (mul_lt_mul_of_pos_right hratio (mul_pos (by norm_num) hΔ)))

include C in
def basesCore (hβ2 : β 2 ≤ 1 / 10000000) (hγ : γ ≤ 1 / 2) (hσ : σc ≤ 1 / 4)
    (hb : b ≤ 1 / (1000 * Δ)) : BoundaryStageBasesCore C.toChain where
  source := C.baseSource
  isOpen_source := fun st hst => by
    fin_cases st
    · change IsOpen (C.baseSource 0)
      rw [C.baseSource_zero_eq]
      exact (S.isOpen_ratioSet 0).preimage (C.continuous_stageMap 0)
    · exact absurd rfl hst
    · change IsOpen (C.baseSource 2)
      rw [C.baseSource_two_eq]
      exact (S.isOpen_ratioSet 2).preimage (C.continuous_stageMap 2)
  base := C.baseSet
  image_eq := fun _ => rfl
  circle_source_eq := C.baseSource_eq_preimage (by decide)
  edge_source_eq := C.baseSource_one_eq_preimage
  slim_source_eq := C.baseSource_eq_preimage (by decide)
  circle_original_subset := by
    intro q j hj hd hη
    let _ := inducedMetricSpace S.completion.metric
    let _ := S.completion.complete
    have hj' : j ∈ S.family.circle.centres := hj
    let jj : S.CircleIdx := ⟨j, (Set.Finite.mem_toFinset _).mpr hj'⟩
    exact ⟨Set.mem_iUnion.mpr ⟨jj, C.circle_orig_piece jj hd hη⟩, fun h => absurd h (by decide)⟩
  edge_original_subset := by
    intro q j hj hd hη hh
    let _ := inducedMetricSpace S.completion.metric
    let _ := S.completion.complete
    obtain ⟨-, hΔ, -⟩ := C.std
    have hj' : j ∈ S.family.edgeB.centres := hj
    let jj : S.EdgeIdx := ⟨j, (Set.Finite.mem_toFinset _).mpr hj'⟩
    have hpc := C.edge_orig_piece jj hd hη (by linarith)
    have hT := C.edge_orig_height hh
    refine mem_interior.mpr ⟨{p | C.toChain.stageMap 1 p ∈ S.ratioSet 1} ∩
      {p | C.toChain.heightRatio p < 4 * Δ}, ?_, ?_, ⟨Set.mem_iUnion.mpr ⟨jj, hpc⟩, hT⟩⟩
    · exact fun p hp => ⟨hp.1, fun _ => hp.2.le⟩
    · exact ((S.isOpen_ratioSet 1).preimage (C.continuous_stageMap 1)).inter
        (isOpen_lt C.continuous_heightRatio continuous_const)
  slim_original_subset := by
    intro q j hj hd hη
    let _ := inducedMetricSpace S.completion.metric
    let _ := S.completion.complete
    have hj' : j ∈ S.family.slim.centres := hj
    let jj : S.SlimIdx := ⟨j, (Set.Finite.mem_toFinset _).mpr hj'⟩
    have hη' : |S.slimEta j q| ≤ 7 / 2 * (10 ^ 5 * Δ) := by linarith
    exact ⟨Set.mem_iUnion.mpr ⟨jj, C.slim_orig_piece jj hd hη'⟩, fun h => absurd h (by decide)⟩
  edge_entry := by
    intro q j hj hd hη hh hT
    let _ := inducedMetricSpace S.completion.metric
    let _ := S.completion.complete
    obtain ⟨-, hΔ, -⟩ := C.std
    have hj' : j ∈ S.family.edgeB.centres := hj
    let jj : S.EdgeIdx := ⟨j, (Set.Finite.mem_toFinset _).mpr hj'⟩
    exact ⟨Set.mem_iUnion.mpr ⟨jj, C.edge_orig_piece jj hd hη (by linarith)⟩, fun _ => hT⟩
  heightRatio_continuous := C.continuous_heightRatio
  circle_localization := by
    intro p hp
    obtain ⟨j, q, hq, hd, hη⟩ := C.circle_source_loc hp
    exact ⟨q, hq, j.1, (Set.Finite.mem_toFinset _).mp j.2, hd, hη⟩
  edge_localization := by
    intro p hp
    obtain ⟨j, q, hq, hd, hη, ht⟩ := C.edge_source_loc hp
    exact ⟨q, hq, j.1, (Set.Finite.mem_toFinset _).mp j.2, hd, hη, ht⟩
  slim_localization := by
    intro p hp
    obtain ⟨j, q, hq, hd, hη⟩ := C.slim_source_loc hp
    exact ⟨q, hq, j.1, (Set.Finite.mem_toFinset _).mp j.2, hd, hη⟩
  proper := C.proper_of_source_eq C.baseSource C.baseSet
    (C.baseSource_eq_preimage (by decide)) C.baseSource_one_eq_preimage
    (C.baseSource_eq_preimage (by decide))
  rank_eq := fun st p hp => C.rank_eq_src hβ2 hγ hσ hb st hp
  inactive_empty := by
    intro st hc he hslot
    obtain ⟨-, hΔ, -⟩ := C.std
    have hempty : C.baseSource st = ∅ := by
      ext p
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hp
      fin_cases st
      · obtain ⟨j, q, rfl, hd, hη⟩ := C.circle_source_loc hp
        have hmem : q ∈ (actualSlots S).stageCore 0 :=
          Set.mem_iUnion₂.mpr ⟨Sum.inl j, rfl, hd, by linarith⟩
        exact (Set.eq_empty_iff_forall_notMem.mp hc) q hmem
      · obtain ⟨j, q, rfl, hd, hη, ht⟩ := C.edge_source_loc hp
        have hmem : q ∈ (actualSlots S).stageCore 1 :=
          Set.mem_iUnion₂.mpr ⟨Sum.inr (Sum.inr j), rfl, hd, by linarith, by linarith⟩
        exact (Set.eq_empty_iff_forall_notMem.mp hc) q hmem
      · obtain ⟨j, q, rfl, hd, hη⟩ := C.slim_source_loc hp
        have hmem : q ∈ (actualSlots S).stageCore 2 :=
          Set.mem_iUnion₂.mpr ⟨Sum.inr (Sum.inl j), rfl, hd, by linarith⟩
        exact (Set.eq_empty_iff_forall_notMem.mp hc) q hmem
    refine ⟨hempty, ?_⟩
    change C.toChain.stageMap st '' C.baseSource st = ∅
    rw [hempty, Set.image_empty]

include C in
theorem exists_basesCore_noEmb (hβ2 : β 2 ≤ 1 / 10000000) (hγ : γ ≤ 1 / 2)
    (hσ : σc ≤ 1 / 4) (hb : b ≤ 1 / (1000 * Δ)) :
    ∃ Bc : BoundaryStageBasesCore C.toChain,
      (∀ st, ∀ p ∈ Bc.source st,
        (actualSlots S).cutoff st (C.toChain.stage st.castSucc p) = 1) ∧
      (∀ st, Bc.base st = C.toChain.later st ''
        (C.toChain.nativeStageMap st '' Bc.source st)) :=
  ⟨C.basesCore hβ2 hγ hσ hb, fun st _ hp => C.baseSource_plateau st hp,
    fun st => C.baseSet_eq_later_native st⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

section BasesCoreExistenceBody

set_option autoImplicit false


open Set Function Metric Bundle Manifold Filter Topology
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

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

include C in
theorem nonempty_boundaryLaterSplit_of_later_isEmbedding
    (hemb : ∀ st, IsEmbedding (fun x : C.toChain.nativeStageMap st '' C.baseSource st =>
      C.toChain.later st x)) :
    Nonempty (BoundaryLaterSplit C.toChain C.baseSource C.baseSet) :=
  ⟨C.toChain.laterSplit C.baseSource C.baseSet
    (fun st _ hp => C.baseSource_plateau st hp) (fun st => C.baseSet_eq_later_native st)
    hemb⟩

include C in
theorem basesCore_source_eq_baseSource_and_base_eq_baseSet (hβ2 : β 2 ≤ 1 / 10000000) (hγ : γ ≤ 1 / 2)
    (hσ : σc ≤ 1 / 4) (hb : b ≤ 1 / (1000 * Δ)) :
    (C.basesCore hβ2 hγ hσ hb).source = C.baseSource ∧
      (C.basesCore hβ2 hγ hσ hb).base = C.baseSet :=
  ⟨rfl, rfl⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
end BasesCoreExistenceBody

section EdgeParentExistenceBody

set_option autoImplicit false


open Set Function Metric Bundle Manifold Filter Topology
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

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

include C in
theorem nonempty_boundaryEdgeParent_of_basesCore (hβ2 : β 2 ≤ 1 / 10000000) (hγ : γ ≤ 1 / 2)
    (hσ : σc ≤ 1 / 4) (hb : b ≤ 1 / (1000 * Δ)) (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000)
    (hsub : C.edgeParentSet ⊆ C.toChain.stageMap 1 ⁻¹' C.baseSet 1) :
    Nonempty (BoundaryEdgeParent C.toChain (C.basesCore hβ2 hγ hσ hb).source
      (C.basesCore hβ2 hγ hσ hb).base) :=
  C.exists_edgeParent_of_core hc hC hε0 hε hγc hγc1 hβc1 (C.basesCore hβ2 hγ hσ hb)
    C.edgeParentSet C.isOpen_edgeParentSet C.baseSource_one_eq_edgeParent hsub
    (fun _ hp => C.edgeParent_rank hσ hb hp)

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
end EdgeParentExistenceBody

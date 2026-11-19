module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesCore
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesEdgeParentData
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeFibreLevel

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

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

def edgeParentSet_near_four_delta : Set W.Carrier :=
  {p | C.toChain.stageMap 1 p ∈ S.ratioSet 1 ∧ C.toChain.heightRatio p < 41 / 10 * Δ}

include C in
theorem isOpen_edgeParentSet_near_four_delta : IsOpen C.edgeParentSet_near_four_delta :=
  ((S.isOpen_ratioSet 1).preimage (C.continuous_stageMap 1)).inter
    (isOpen_lt C.continuous_heightRatio continuous_const)

include C in
theorem baseSource_one_eq_edgeParentSet_near_four_delta_inter_height_le : C.baseSource 1 =
    C.edgeParentSet_near_four_delta ∩ {p | C.toChain.heightRatio p ≤ 4 * Δ} := by
  obtain ⟨-, hΔ, -⟩ := C.std
  ext p
  constructor
  · rintro ⟨hp, hT⟩
    exact ⟨⟨hp, by linarith only [hΔ, hT rfl]⟩, hT rfl⟩
  · rintro ⟨⟨hp, -⟩, hT⟩
    exact ⟨hp, fun _ => hT⟩

include C in
theorem edgeParent_rank_near_four_delta (hσ : σc ≤ 1 / 4) (hb : b ≤ 1 / (1000 * Δ)) {p : W.Carrier}
    (hp : p ∈ C.edgeParentSet_near_four_delta) : C.toChain.stageRank 1 p = 1 := by
  obtain ⟨-, hΔ, -⟩ := C.std
  exact C.edgeParent_rank hσ hb ⟨hp.1, by linarith only [hΔ, hp.2]⟩

include C in
theorem exists_active_of_edgeSource (j : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hq : q ∈ S.edgeSource j) :
    ∃ O : CloudManifold (gafStageDim 1) Kj (Ξ 1) (cw 1)
      ((actualSlots S).stageCloud 1) ((actualSlots S).stageCloudEnlarged 1)
      (DP.stageRadius 1 (Sg 1)) (DP.stagePlane 1), C.toChain.slot 1 = .active O := by
  obtain ⟨-, hΔ, -⟩ := C.std
  obtain ⟨hd, hη, ht⟩ := hq
  rcases hsl : C.toChain.slot 1 with O | ⟨hc, he⟩
  · exact ⟨O, rfl⟩
  · exfalso
    have hmem : q ∈ (actualSlots S).stageCore 1 :=
      Set.mem_iUnion₂.mpr ⟨Sum.inr (Sum.inr j), rfl, hd,
        by linarith only [hΔ, hη], by linarith only [hΔ, ht]⟩
    exact (Set.eq_empty_iff_forall_notMem.mp hc) q hmem

include C in
theorem edge_localization_near_four_delta (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (j : S.EdgeIdx) {p : W.Carrier}
    (hp : C.toChain.stageMap 1 p ∈
      ratioPiece (S.edgeKappa j) (S.edgeMarker j) (S.rho j.1) Δ)
    (hT : C.toChain.heightRatio p < 41 / 10 * Δ) :
    ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ S.edgeSource j ∧
      |S.edgeEta j.1 q| < 401 / 100 * Δ := by
  obtain ⟨-, hΔ0, -, -, -, -, -, -, -, hΔ1, -⟩ := C.std
  obtain ⟨q, rfl, hd, hη, ht6⟩ := C.edge_loc5 j hp
    (by linarith only [hΔ0, hT])
  obtain ⟨-, hhigh⟩ := C.edge_height_band hc hC j hd
    (by linarith only [hΔ0, hη]) ht6
  have ht5 : S.edgeHeightRaw q < 5 * Δ := by
    rcases le_or_gt (S.edgeHeightRaw q) (2 * Δ) with h2 | h2
    · linarith only [hΔ0, h2]
    · have := (abs_lt.mp (hhigh h2.le)).1
      linarith only [hΔ1, hT, this]
  exact ⟨q, rfl, ⟨hd, by linarith only [hΔ0, hη], ht5⟩, hη⟩

include C in
theorem edgeParent_sub (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b ≤ 1 / (1000 * Δ)) (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000) :
    C.edgeParentSet_near_four_delta ⊆ C.toChain.stageMap 1 ⁻¹' C.baseSet 1 := by
  obtain ⟨-, hΔ0, -⟩ := C.std
  intro p hp
  by_cases hT4 : C.toChain.heightRatio p ≤ 4 * Δ
  · exact ⟨p, ⟨hp.1, fun _ => hT4⟩, rfl⟩
  push Not at hT4
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp.1
  obtain ⟨q, rfl, hqY, hη⟩ := C.edge_localization_near_four_delta hc hC j hj hp.2
  set a := S.edgeKappa j (C.toChain.stageMap 1 q.val) with ha_def
  have hga : S.edgeRatio j (C.toChain.E q.val) = a := (C.edgeKappa_stageMap j _).symm
  have ha : |a| < 81 / 20 * Δ := by
    have hcl := C.edge_value_close j hqY.1
      (by linarith only [hΔ0, hqY.2.1]) (by linarith only [hΔ0, hqY.2.2])
    rw [← hga]
    have h1 := abs_sub_abs_le_abs_sub (S.edgeRatio j (C.toChain.E q.val))
      (S.edgeEta j.1 q)
    obtain ⟨-, -, -, -, -, -, -, -, -, hΔ1, -⟩ := C.std
    linarith only [hcl, h1, hη, hΔ1]
  set δ' := C.toChain.heightRatio q.val - 4 * Δ with hδ'
  have hδ0 : 0 ≤ δ' := by linarith only [hT4, hδ']
  have hδ1 : δ' ≤ Δ / 10 := by linarith only [hp.2, hδ']
  obtain ⟨hpc, -⟩ := C.edgeDisk_preconnected_nonempty hμ hτ hσc hb hc hC hε0 hε hγc hγc1
    hβc1 j ha hδ0 hδ1
  obtain ⟨-, ⟨q₀, hq₀⟩⟩ := C.edgeDisk_preconnected_nonempty hμ hτ hσc hb hc hC hε0 hε hγc
    hγc1 hβc1 j ha le_rfl (by positivity)
  obtain ⟨O, hO⟩ := C.exists_active_of_edgeSource j hqY
  have hconst := C.edge_native_const (by linarith only [hσc]) hb O hO j hpc (fun x hx => hx.1)
    (a := a) (fun x hx => by rw [C.edgeKappa_stageMap]; exact hx.2.1)
  have hqD : q ∈ {x | x ∈ S.edgeSource j ∧ S.edgeRatio j (C.toChain.E x.val) = a ∧
      C.toChain.heightRatio x.val - δ' ≤ 4 * Δ} := ⟨hqY, hga, by linarith only [hδ']⟩
  have hq₀D : q₀ ∈ {x | x ∈ S.edgeSource j ∧ S.edgeRatio j (C.toChain.E x.val) = a ∧
      C.toChain.heightRatio x.val - δ' ≤ 4 * Δ} :=
    ⟨hq₀.1, hq₀.2.1, by linarith only [hδ0, hq₀.2.2]⟩
  have h := hconst q hqD q₀ hq₀D
  have hff : C.toChain.stageMap 1 q.val = C.toChain.stageMap 1 q₀.val := by
    rw [C.toChain.factor 1 q.val, h, ← C.toChain.factor 1 q₀.val]
  refine ⟨q₀.val, ⟨?_, fun _ => by linarith only [hq₀.2.2]⟩, hff.symm⟩
  rw [← hff]
  exact hp.1

theorem basesCore_hemb (hβ2 : β 2 ≤ 1 / 10000000) (hγ : γ ≤ 1 / 2) (hd : γ + β 2 < 1 / 10)
    (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000)
    (hb : b ≤ 1 / (1000 * Δ)) (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000) :
    ∀ st, Topology.IsEmbedding (fun x : C.toChain.nativeStageMap st ''
        (C.basesCore hβ2 hγ (by linarith) hb).source st =>
      C.toChain.later st x) := by
  intro st
  fin_cases st
  · exact C.circle_later_isEmbedding (by linarith) hβ2 hγ hd
  · exact C.edge_later_isEmbedding hμ hτ hσc hb hc hC hε0 hε hγc hγc1 hβc1
  · exact Topology.IsEmbedding.subtypeVal

theorem basesCore_edgeParent (hβ2 : β 2 ≤ 1 / 10000000) (hγ : γ ≤ 1 / 2)
    (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000)
    (hb : b ≤ 1 / (1000 * Δ)) (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000) :
    IsOpen C.edgeParentSet_near_four_delta ∧
      (C.basesCore hβ2 hγ (by linarith) hb).source 1 =
        C.edgeParentSet_near_four_delta ∩ {p | C.toChain.heightRatio p ≤ 4 * Δ} ∧
      C.edgeParentSet_near_four_delta ⊆
        C.toChain.stageMap 1 ⁻¹' (C.basesCore hβ2 hγ (by linarith) hb).base 1 ∧
      ∀ p ∈ C.edgeParentSet_near_four_delta, C.toChain.stageRank 1 p = 1 :=
  ⟨C.isOpen_edgeParentSet_near_four_delta, C.baseSource_one_eq_edgeParentSet_near_four_delta_inter_height_le,
    C.edgeParent_sub hμ hτ hσc hb hc hC hε0 hε hγc hγc1 hβc1,
    fun _ hp => C.edgeParent_rank_near_four_delta (by linarith) hb hp⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

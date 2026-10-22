import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesEdgeParentData
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeFibreLevelOWF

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

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  connectedSpace_interior_BDRY2

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundaryGaf02ChainE

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedDataPV3 S (actualSlotsV2_BAUGD S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryGaf02ChainE DP Kj Ξ c cw bcut bder κ cadj)

def edgeParentSet_OWF : Set W.Carrier :=
  {p | C.toChain.stageMap 1 p ∈ S.ratioSet_BBP 1 ∧ C.toChain.heightRatio p < 41 / 10 * Δ}

include C in
theorem isOpen_edgeParentSet_OWF : IsOpen C.edgeParentSet_OWF :=
  ((S.isOpen_ratioSet_BBP 1).preimage (C.continuous_stageMap_V2_BAUGD 1)).inter
    (isOpen_lt C.continuous_heightRatio_BAUGD continuous_const)

include C in
theorem baseSource_one_eq_edgeParent_OWF : C.baseSource_BBP 1 =
    C.edgeParentSet_OWF ∩ {p | C.toChain.heightRatio p ≤ 4 * Δ} := by
  obtain ⟨-, hΔ, -⟩ := C.std
  ext p
  constructor
  · rintro ⟨hp, hT⟩
    exact ⟨⟨hp, by linarith only [hΔ, hT rfl]⟩, hT rfl⟩
  · rintro ⟨⟨hp, -⟩, hT⟩
    exact ⟨hp, fun _ => hT⟩

include C in
theorem edgeParent_rank_OWF (hσ : σc ≤ 1 / 4) (hb : b ≤ 1 / (1000 * Δ)) {p : W.Carrier}
    (hp : p ∈ C.edgeParentSet_OWF) : C.toChain.stageRank_BIFc 1 p = 1 := by
  obtain ⟨-, hΔ, -⟩ := C.std
  exact C.edgeParent_rank_BBP hσ hb ⟨hp.1, by linarith only [hΔ, hp.2]⟩

include C in
theorem exists_active_of_edgeSource_OWF (j : S.EdgeIdx_BAUGD) {q : W.pieceInterior ⊤}
    (hq : q ∈ S.edgeSource_OWF j) :
    ∃ O : Cfs15StageOutput (gafStageDim 1) Kj (Ξ 1) (cw 1)
      ((actualSlotsV2_BAUGD S).stageCloud 1) ((actualSlotsV2_BAUGD S).stageCloudEnlarged 1)
      (DP.stageRadius 1 (Sg 1)) (DP.stagePlane 1), C.toChain.slot 1 = .active O := by
  obtain ⟨-, hΔ, -⟩ := C.std
  obtain ⟨hd, hη, ht⟩ := hq
  rcases hsl : C.toChain.slot 1 with O | ⟨hc, he⟩
  · exact ⟨O, rfl⟩
  · exfalso
    have hmem : q ∈ (actualSlotsV2_BAUGD S).stageCore 1 :=
      Set.mem_iUnion₂.mpr ⟨Sum.inr (Sum.inr j), rfl, hd,
        by linarith only [hΔ, hη], by linarith only [hΔ, ht]⟩
    exact (Set.eq_empty_iff_forall_notMem.mp hc) q hmem

include C in
theorem edge_loc41_OWF (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (j : S.EdgeIdx_BAUGD) {p : W.Carrier}
    (hp : C.toChain.stageMap 1 p ∈
      ratioPiece_BBP (S.edgeKappa_BBP j) (S.edgeMarker_BAUGD j) (S.rho j.1) Δ)
    (hT : C.toChain.heightRatio p < 41 / 10 * Δ) :
    ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ S.edgeSource_OWF j ∧
      |S.edgeEta_BIF j.1 q| < 401 / 100 * Δ := by
  obtain ⟨-, hΔ0, -, -, -, -, -, -, -, hΔ1, -⟩ := C.std
  obtain ⟨q, rfl, hd, hη, ht6⟩ := C.edge_final_loc5_BBP j hp
    (by linarith only [hΔ0, hT])
  obtain ⟨-, hhigh⟩ := C.edge_height_band_OWF hc hC j hd
    (by linarith only [hΔ0, hη]) ht6
  have ht5 : S.edgeHeightRaw q < 5 * Δ := by
    rcases le_or_gt (S.edgeHeightRaw q) (2 * Δ) with h2 | h2
    · linarith only [hΔ0, h2]
    · have := (abs_lt.mp (hhigh h2.le)).1
      linarith only [hΔ1, hT, this]
  exact ⟨q, rfl, ⟨hd, by linarith only [hΔ0, hη], ht5⟩, hη⟩

include C in
theorem edgeParent_sub_OWF (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b ≤ 1 / (1000 * Δ)) (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000) :
    C.edgeParentSet_OWF ⊆ C.toChain.stageMap 1 ⁻¹' C.baseSet_BBP 1 := by
  obtain ⟨-, hΔ0, -⟩ := C.std
  intro p hp
  by_cases hT4 : C.toChain.heightRatio p ≤ 4 * Δ
  · exact ⟨p, ⟨hp.1, fun _ => hT4⟩, rfl⟩
  push Not at hT4
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp.1
  obtain ⟨q, rfl, hqY, hη⟩ := C.edge_loc41_OWF hc hC j hj hp.2
  set a := S.edgeKappa_BBP j (C.toChain.stageMap 1 q.val) with ha_def
  have hga : S.edgeRatio_BAUGD j (C.toChain.E q.val) = a := (C.edgeKappa_stageMap_OWF j _).symm
  have ha : |a| < 81 / 20 * Δ := by
    have hcl := C.edge_value_close_OWF j hqY.1
      (by linarith only [hΔ0, hqY.2.1]) (by linarith only [hΔ0, hqY.2.2])
    rw [← hga]
    have h1 := abs_sub_abs_le_abs_sub (S.edgeRatio_BAUGD j (C.toChain.E q.val))
      (S.edgeEta_BIF j.1 q)
    obtain ⟨-, -, -, -, -, -, -, -, -, hΔ1, -⟩ := C.std
    linarith only [hcl, h1, hη, hΔ1]
  set δ' := C.toChain.heightRatio q.val - 4 * Δ with hδ'
  have hδ0 : 0 ≤ δ' := by linarith only [hT4, hδ']
  have hδ1 : δ' ≤ Δ / 10 := by linarith only [hp.2, hδ']
  obtain ⟨hpc, -⟩ := C.edgeDisk_preconnected_nonempty_OWF hμ hτ hσc hb hc hC hε0 hε hγc hγc1
    hβc1 j ha hδ0 hδ1
  obtain ⟨-, ⟨q₀, hq₀⟩⟩ := C.edgeDisk_preconnected_nonempty_OWF hμ hτ hσc hb hc hC hε0 hε hγc
    hγc1 hβc1 j ha le_rfl (by positivity)
  obtain ⟨O, hO⟩ := C.exists_active_of_edgeSource_OWF j hqY
  have hconst := C.edge_native_const_OWF (by linarith only [hσc]) hb O hO j hpc (fun x hx => hx.1)
    (a := a) (fun x hx => by rw [C.edgeKappa_stageMap_OWF]; exact hx.2.1)
  have hqD : q ∈ {x | x ∈ S.edgeSource_OWF j ∧ S.edgeRatio_BAUGD j (C.toChain.E x.val) = a ∧
      C.toChain.heightRatio x.val - δ' ≤ 4 * Δ} := ⟨hqY, hga, by linarith only [hδ']⟩
  have hq₀D : q₀ ∈ {x | x ∈ S.edgeSource_OWF j ∧ S.edgeRatio_BAUGD j (C.toChain.E x.val) = a ∧
      C.toChain.heightRatio x.val - δ' ≤ 4 * Δ} :=
    ⟨hq₀.1, hq₀.2.1, by linarith only [hδ0, hq₀.2.2]⟩
  have h := hconst q hqD q₀ hq₀D
  have hff : C.toChain.stageMap 1 q.val = C.toChain.stageMap 1 q₀.val := by
    rw [C.toChain.final_factor_V2_BAUGD 1 q.val, h, ← C.toChain.final_factor_V2_BAUGD 1 q₀.val]
  refine ⟨q₀.val, ⟨?_, fun _ => by linarith only [hq₀.2.2]⟩, hff.symm⟩
  rw [← hff]
  exact hp.1

end BoundaryGaf02ChainE

end DifferentialGeometry.Geometry.Collapse

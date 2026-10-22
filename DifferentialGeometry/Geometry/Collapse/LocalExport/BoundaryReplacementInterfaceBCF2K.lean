import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceDecomposition
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryReplacementOriginalBCF2K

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
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
    Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots_BIF S} {D : BoundaryAugmentedData S Φ}
  {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ}
  {Bs : BoundaryGaf02Bases C} {ZC : BoundaryInitialCoresSpec C}

namespace BoundaryCompactSlimChoice

theorem M₂_subset_D35_BCF2K (Kc : BoundaryCompactSlimChoice Bs ZC) :
    Kc.M₂ ⊆ {p | ENNReal.ofReal 35 ≤ distanceToBoundary W g p} := by
  intro x hx
  by_contra h35
  have hlt : distanceToBoundary W g x < ENNReal.ofReal 35 := not_le.mp h35
  obtain ⟨q, hq⟩ := iInf_lt_iff.mp hlt
  have hqb : (q : W.Carrier) ∈ ⋃ i, S.packet.toBoundaryCollarPacket.cusp.component i := by
    rw [S.packet.toBoundaryCollarPacket.cusp.covers]
    exact q.2
  obtain ⟨i, hi⟩ := mem_iUnion.mp hqb
  set N : Set W.Carrier := S.packet.toBoundaryCollarPacket.cuspNbhd35_BCG6K i with hN
  have hNopen : IsOpen N := by
    have hU : N = ⋃ y ∈ S.packet.toBoundaryCollarPacket.cusp.component i,
        {z | riemannianEDistOf g y z < ENNReal.ofReal 35} := by
      ext z
      simp only [hN, BoundaryCollarPacket.cuspNbhd35_BCG6K, mem_ofPred_eq, mem_iUnion,
        exists_prop]
    rw [hU]
    exact isOpen_biUnion fun y _ => isOpen_lt (continuous_riemannianEDist g y) continuous_const
  have hxN : x ∈ N := by
    refine ⟨q, hi, ?_⟩
    rw [riemannianEDistOf_comm]
    exact hq
  have hNsub : N ⊆ ZC.union ∪ C.cuspCores_BIF := by
    intro z hz
    refine Or.inr (mem_iUnion.mpr ⟨i, ?_⟩)
    exact Or.inl hz
  have hint : x ∈ interior (ZC.union ∪ C.cuspCores_BIF) :=
    interior_maximal hNsub hNopen hxN
  exact hx.1 hint

theorem slim_exclusion_of_mem_M₂_BCF2K (Kc : BoundaryCompactSlimChoice Bs ZC) (hΔ : 0 ≤ Δ)
    (hσs : 0 ≤ σs) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    ∀ q : W.pieceInterior ⊤, q.val ∈ Kc.M₂ →
      ∀ k (hk : k ∈ S.family.slim.centres), dist q k < 9 * Δ * S.rho k →
        10 * Δ ≤ |(S.family.slim.centre k hk).coord_BCG2 q| := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  intro q hqM k hk hqk
  by_contra hη
  push Not at hη
  have hrk := S.rho_pos k
  set R : Set (W.pieceInterior ⊤) := {p | dist p k < 9 * Δ * S.rho k ∧
    |(S.family.slim.centre k hk).coord_BCG2 p| < 10 * Δ} with hR
  have hcoord : Continuous (S.family.slim.centre k hk).coord_BCG2 := by
    have hc0 : 0 ≤ (1 + σs) * (S.rho k)⁻¹ :=
      mul_nonneg (add_nonneg zero_le_one hσs) (inv_nonneg.mpr hrk.le)
    have hL : LipschitzWith (Real.toNNReal ((1 + σs) * (S.rho k)⁻¹))
        (S.family.slim.centre k hk).coord_BCG2 :=
      LipschitzWith.of_dist_le_mul fun y z => by
        rw [Real.coe_toNNReal _ hc0, Real.dist_eq]
        exact (S.family.slim.centre k hk).abs_coord_sub_le_BCF2K hσs y z
    exact hL.continuous
  have hRopen : IsOpen R :=
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const).inter
      (isOpen_lt (continuous_abs.comp hcoord) continuous_const)
  have hqR : q ∈ R := ⟨hqk, hη⟩
  have hkc : k ∈ S.stageCentres_BIF 2 := hk
  have hslab : ∀ p ∈ R, p ∈ S.slimSlabs_BIF := by
    rintro p ⟨hp1, hp2⟩
    refine ⟨k, hkc, ?_, ?_⟩
    · exact hp1.trans_le (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num : (9 : ℝ) ≤ 1000000) hΔ) hrk.le)
    · have he : S.slimEta_BIF k p = (S.family.slim.centre k hk).coord_BCG2 p := by
        unfold BoundarySupplyCore.slimEta_BIF
        rw [dite_eq_left hk]
      rw [he]
      linarith
  have hX₃ : ∀ p ∈ R, p.val ∈ Bs.source 2 := by
    intro p hp
    obtain ⟨j, hj, hpj, hpη⟩ := hslab p hp
    exact Bs.slim_original_subset p j hj hpj hpη
  have hK₃ : ∀ p ∈ R, C.stageMap 2 p.val ∈ Kc.K₃ := by
    intro p hp
    have h := Kc.slabs_subset ⟨p.val, ⟨p, hslab p hp, rfl⟩, rfl⟩
    obtain ⟨y, hy, hyeq⟩ := h
    rw [← hyeq]
    have hy' := interior_subset hy
    exact hy'
  have hRS : ∀ p ∈ R, p.val ∈ ZC.M₁ → p.val ∈ Kc.piece := by
    intro p hp hpM
    refine ⟨hX₃ p hp, hK₃ p hp, ⟨p.val, ⟨hpM, hX₃ p hp⟩, rfl⟩⟩
  have hRW : IsOpen (Subtype.val '' R : Set W.Carrier) :=
    (W.pieceInterior ⊤).isOpen.isOpenMap_subtype_val R hRopen
  have hqM₁ : q.val ∈ ZC.M₁ := hqM.1
  have hrel : q.val ∈ relInterior_BIF ZC.M₁ Kc.piece := by
    refine ⟨⟨q.val, hqM₁⟩, ?_, rfl⟩
    refine mem_interior.mpr ⟨Subtype.val ⁻¹' (Subtype.val '' R), ?_,
      hRW.preimage continuous_subtype_val, ⟨q, hqR, rfl⟩⟩
    rintro ⟨y, hyM⟩ ⟨p, hp, hpy⟩
    have hpy' : p.val = y := hpy
    change y ∈ Kc.piece
    subst hpy'
    exact hRS p hp hyM
  exact hqM.2 hrel

theorem M₂_original_consequences_BCF2K (Kc : BoundaryCompactSlimChoice Bs ZC) (hΔ : 0 ≤ Δ)
    (hσs : 0 ≤ σs) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    ∀ q : W.pieceInterior ⊤, q.val ∈ Kc.M₂ →
      ENNReal.ofReal 35 ≤ distanceToBoundary W g q ∧
      ∀ k (hk : k ∈ S.family.slim.centres), dist q k < 9 * Δ * S.rho k →
        10 * Δ ≤ |(S.family.slim.centre k hk).coord_BCG2 q| := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  intro q hq
  exact ⟨Kc.M₂_subset_D35_BCF2K hq, Kc.slim_exclusion_of_mem_M₂_BCF2K hΔ hσs q hq⟩

end BoundaryCompactSlimChoice

end DifferentialGeometry.Geometry.Collapse

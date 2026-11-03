module

public import DifferentialGeometry.Geometry.Fibration.SegmentLocalization

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

section Blocks

variable (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
  (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)

def gafEdgeVector (j : L.edge.finite_centres.toFinset) :
    BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) →L[ℝ] ℝ² :=
  blockVectorCLM (V := fun _ : GlobalBlockIndex L Z => ℝ²) (.inr (.inr (.inl j)))

def gafEdgeMarker (j : L.edge.finite_centres.toFinset) :
    BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : GlobalBlockIndex L Z => ℝ²) (.inr (.inr (.inl j)))

def gafSlimVector (j : L.slim.finite_centres.toFinset) :
    BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) →L[ℝ] ℝ² :=
  blockVectorCLM (V := fun _ : GlobalBlockIndex L Z => ℝ²) (.inr (.inl j))

def gafSlimMarker (j : L.slim.finite_centres.toFinset) :
    BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : GlobalBlockIndex L Z => ℝ²) (.inr (.inl j))

def gafScaleMarker : BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : GlobalBlockIndex L Z => ℝ²) (cgpScaleTag L Z)

def gafHeightVector : BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) →L[ℝ] ℝ² :=
  blockVectorCLM (V := fun _ : GlobalBlockIndex L Z => ℝ²) (cgpEdgeTag L Z)

def gafHeightMarker : BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : GlobalBlockIndex L Z => ℝ²) (cgpEdgeTag L Z)

def gafStageTwoCutoff : BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) → ℝ :=
  cfsBufferedEdgeCutoff edgeTransition Δ (fun j : L.edge.finite_centres.toFinset => ρ j.1)
    (gafEdgeVector L Z) (gafEdgeMarker L Z) (gafScaleMarker L Z) (gafHeightVector L Z)
    (gafHeightMarker L Z)

def gafStageThreeCutoff : BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) → ℝ :=
  cfsUniformAxisCutoff edgeTransition (10 ^ 5 * Δ)
    (fun j : L.slim.finite_centres.toFinset => ρ j.1) (gafSlimVector L Z) (gafSlimMarker L Z)

theorem gafEdge_block (j : L.edge.finite_centres.toFinset) (p : X) :
    gafEdgeVector L Z j (cgpGlobalMap L Z p) =
        (ρ j.1 * L.edge.cutoff j.1 p) • planeAxis (L.edge.coord j.1 p) ∧
      gafEdgeMarker L Z j (cgpGlobalMap L Z p) = ρ j.1 * L.edge.cutoff j.1 p :=
  cgpGlobalMap_edgeBlock L Z j p

theorem gafSlim_block (j : L.slim.finite_centres.toFinset) (p : X) :
    gafSlimVector L Z j (cgpGlobalMap L Z p) =
        (ρ j.1 * L.slim.cutoff j.1 p) •
          planeAxis ((L.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p) ∧
      gafSlimMarker L Z j (cgpGlobalMap L Z p) = ρ j.1 * L.slim.cutoff j.1 p :=
  ⟨rfl, rfl⟩

theorem gafScaleMarker_globalMap (p : X) :
    gafScaleMarker L Z (cgpGlobalMap L Z p) = ρ p :=
  cgpGlobalMap_scale L Z p

theorem gafHeight_block (p : X) :
    ‖gafHeightVector L Z (cgpGlobalMap L Z p)‖ = ρ p * cgpHeight L p *
        (cgpEdgeH (cgpHeight L p / Δ) * cfsRamp edgeTransition (1 / 2) 1
          (∑ j : L.edge.finite_centres.toFinset, L.edge.cutoff j.1 p)) ∧
      gafHeightMarker L Z (cgpGlobalMap L Z p) = ρ p *
        (cgpEdgeH (cgpHeight L p / Δ) * cfsRamp edgeTransition (1 / 2) 1
          (∑ j : L.edge.finite_centres.toFinset, L.edge.cutoff j.1 p)) :=
  ⟨norm_cgpGlobalMap_edgeCoord L Z p, cgpGlobalMap_edgeMarker L Z p⟩

end Blocks

local instance instMetricNST
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNST
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCST
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem gafEdge_count
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (p : X) :
    (Finset.univ.filter fun j : P.edge.finite_centres.toFinset =>
      0 < P.edge.cutoff j.1 p).card ≤ gafMultiplicity := by
  classical
  have h := cgp_active_edge_card_le_active_bound P hΛ hΔ hμ hτ hLΛ hLmax he hT p
  have hsub : (Finset.univ.filter fun j : P.edge.finite_centres.toFinset =>
      0 < P.edge.cutoff j.1 p) ⊆ (Finset.univ.filter fun j : P.edge.finite_centres.toFinset =>
      p ∈ tsupport (P.edge.cutoff j)) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact subset_tsupport _ hj.ne'
  have hcard := Finset.card_le_card hsub
  refine Nat.le_floor ?_
  calc ((Finset.univ.filter fun j : P.edge.finite_centres.toFinset =>
        0 < P.edge.cutoff j.1 p).card : ℝ) ≤
      ((Finset.univ.filter fun j : P.edge.finite_centres.toFinset =>
        p ∈ tsupport (P.edge.cutoff j)).card : ℝ) := by exact_mod_cast hcard
    _ ≤ activeSupportBound := h

theorem gafSlim_count
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (p : X) :
    (Finset.univ.filter fun j : P.slim.finite_centres.toFinset =>
      0 < P.slim.cutoff j.1 p).card ≤ gafMultiplicity := by
  have hN := cgp_active_tags_ncard_le_active_bound P hΛ hΔ hμ hτ hLΛ hLmax he hT p
  set A : Set (GlobalBlockIndex P.toLocalChartFamily P.zero) :=
    {i | i ≠ cgpScaleTag P.toLocalChartFamily P.zero ∧
      i ≠ cgpEdgeTag P.toLocalChartFamily P.zero ∧
      p ∈ tsupport (cgpCutoff P.toLocalChartFamily P.zero i)} with hA
  let S := Finset.univ.filter fun j : P.slim.finite_centres.toFinset => 0 < P.slim.cutoff j.1 p
  let emb : P.slim.finite_centres.toFinset ↪ GlobalBlockIndex P.toLocalChartFamily P.zero :=
    ⟨fun j => .inr (.inl j), fun a b h => by
      simp only [Sum.inr.injEq, Sum.inl.injEq] at h
      exact h⟩
  have hsub : ((S.map emb : Finset (GlobalBlockIndex P.toLocalChartFamily P.zero)) : Set _) ⊆ A := by
    intro i hi
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hi
    obtain ⟨j, hjS, rfl⟩ := hi
    have hpos : 0 < P.slim.cutoff j.1 p := (Finset.mem_filter.mp hjS).2
    refine ⟨fun h => ?_, fun h => ?_, subset_tsupport _ ?_⟩
    · change (Sum.inr (Sum.inl j) : GlobalBlockIndex P.toLocalChartFamily P.zero) = _ at h
      simp at h
    · change (Sum.inr (Sum.inl j) : GlobalBlockIndex P.toLocalChartFamily P.zero) = _ at h
      simp at h
    · exact hpos.ne'
  have hcard : (S.card : ℝ) ≤ A.ncard := by
    have := Set.ncard_le_ncard hsub (Set.toFinite A)
    rw [Set.ncard_coe_finset, Finset.card_map] at this
    exact_mod_cast this
  exact Nat.le_floor (hcard.trans hN)

theorem stageTwo_cutoff
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (f : X → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hpert : ∀ p, ‖f p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ ≤
      4 * gafKappa / 5 * ρ p)
    (hZM : ∀ (j : P.edge.finite_centres.toFinset) p, P.edge.cutoff j.1 p = 0 →
      |gafEdgeMarker P.toLocalChartFamily P.zero j (f p)| ≤ ρ j.1 / 32) :
    ContDiffOn ℝ ∞ (gafStageTwoCutoff P.toLocalChartFamily P.zero)
        {z | 0 < gafScaleMarker P.toLocalChartFamily P.zero z} ∧
      (∀ z, gafStageTwoCutoff P.toLocalChartFamily P.zero z ∈ Icc (0 : ℝ) 1) ∧
      (∀ p, (∃ j : P.edge.finite_centres.toFinset, p ∈ ball j.1 (100 * Δ * ρ j.1) ∧
          |P.edge.coord j.1 p| < 6 * Δ ∧ cgpHeight P.toLocalChartFamily p < 6 * Δ) →
        gafStageTwoCutoff P.toLocalChartFamily P.zero (f p) = 1) ∧
      (∀ p, f p ∈ tsupport (gafStageTwoCutoff P.toLocalChartFamily P.zero) →
        ∃ j : P.edge.finite_centres.toFinset, p ∈ ball j.1 (100 * Δ * ρ j.1) ∧
          |P.edge.coord j.1 p| < 7 * Δ ∧ cgpHeight P.toLocalChartFamily p < 7 * Δ) ∧
      (∀ p, ∀ t ∈ Icc (0 : ℝ) 1,
        0 < gafScaleMarker P.toLocalChartFamily P.zero
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • f p) ∧
        ‖fderiv ℝ (gafStageTwoCutoff P.toLocalChartFamily P.zero)
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • f p)‖ ≤
            gafCutoffConstant / ρ p) := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ
  have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := by nlinarith only [hLΛ]
  have hζU : ∀ (j : P.edge.finite_centres.toFinset) p, p ∉ ball j.1 (100 * Δ * ρ j.1) →
      P.edge.cutoff j.1 p = 0 := by
    intro j p hp
    by_contra h
    exact hp (cgpMarkerCutoff_ne_zero P.toLocalChartFamily hΔ0 (.inr (.inr j)) p h)
  have hcomp : ∀ (j : P.edge.finite_centres.toFinset) p, 0 < P.edge.cutoff j.1 p →
      3 / 4 * ρ j.1 ≤ ρ p ∧ ρ p ≤ 5 / 4 * ρ j.1 ∧
        ‖planeAxis (P.edge.coord j.1 p)‖ ≤ 9 * Δ := by
    intro j p hpos
    obtain ⟨h1, h2⟩ := cgpMarkerCutoff_scale P.toLocalChartFamily P.zero hΔ hσs hσs1 hΛ
      hsmall (.inr (.inr j)) p hpos
    obtain ⟨-, -, h3, -⟩ := P.edge.mem_of_cutoff_ne_zero hΔ0 hpos.ne'
    change 3 * ρ j.1 / 4 ≤ ρ p at h1
    change ρ p ≤ 5 * ρ j.1 / 4 at h2
    refine ⟨by linarith only [h1], by linarith only [h2], ?_⟩
    rw [norm_planeAxis]
    exact h3.le
  have hedge : ∀ (j : P.edge.finite_centres.toFinset) p, p ∈ ball j.1 (100 * Δ * ρ j.1) →
      ‖planeAxis (P.edge.coord j.1 p)‖ < 8 * Δ →
      P.edge.cutoff j.1 p = 1 - cfsRamp edgeTransition 8 9 (cgpHeight P.toLocalChartFamily p / Δ) := by
    intro j p hp hη
    rw [norm_planeAxis] at hη
    exact edge_identity P.toLocalChartFamily ((Set.Finite.mem_toFinset _).mp j.2) hp hη hΔ0
  have hkappa : gafKappa = 1 / (1000 * ((gafMultiplicity : ℝ) + 1) * cgpProfileBound ^ 2) := rfl
  have hC : gafCutoffConstant = 10 ^ 4 * ((gafMultiplicity : ℝ) + 1) ^ 2 * cgpProfileBound ^ 4 :=
    rfl
  rw [hkappa] at hpert
  obtain ⟨h1, h2, h3, h4, h5⟩ := bufferedEdgeCutoff_row (fun j : P.edge.finite_centres.toFinset => ρ j.1)
    (gafEdgeVector P.toLocalChartFamily P.zero) (gafEdgeMarker P.toLocalChartFamily P.zero)
    (gafScaleMarker P.toLocalChartFamily P.zero) (gafHeightVector P.toLocalChartFamily P.zero)
    (gafHeightMarker P.toLocalChartFamily P.zero) edgeTransition_contDiff
    (fun _ ht => edgeTransition_eq_zero ht) (fun _ ht => edgeTransition_eq_one ht)
    edgeTransition_mem_Icc edgeTransition_monotone cgpProfileBound_spec.1
    abs_deriv_edgeTransition_le_cgpProfileBound gafMultiplicity (fun _ => norm_blockVectorCLM_le _)
    (fun _ => norm_blockMarkerCLM_le _) (norm_blockMarkerCLM_le _) (norm_blockVectorCLM_le _)
    (norm_blockMarkerCLM_le _) hΔ (fun _ => hρ _) ρ hρ
    (fun j => ball j.1 (100 * Δ * ρ j.1)) (fun j p => planeAxis (P.edge.coord j.1 p))
    (fun j p => P.edge.cutoff j.1 p) (fun j p => cgpEdgeCutoff_mem_Icc P.toLocalChartFamily hΔ0 j.1 p)
    (cgpGlobalMap P.toLocalChartFamily P.zero) f hζU
    (gafEdge_block P.toLocalChartFamily P.zero)
    (gafEdge_count P hΛ hΔ hμ hτ hLΛ hLmax he hT) hcomp hpert hZM
    (cgpHeight P.toLocalChartFamily) cgpEdgeH cgpEdgeH_mem_Icc (fun _ hs => cgpEdgeH_eq_of_le hs)
    (gafScaleMarker_globalMap P.toLocalChartFamily P.zero)
    (fun p _ => gafHeight_block P.toLocalChartFamily P.zero p) hedge
  refine ⟨h1, h2, fun p hp => h3 p ?_, fun p hp => ?_, fun p t ht => ?_⟩
  · obtain ⟨j, hj, hη, ht⟩ := hp
    exact ⟨j, hj, by rw [norm_planeAxis]; exact hη, ht⟩
  · obtain ⟨j, hj, hη, ht⟩ := h4 p hp
    rw [norm_planeAxis] at hη
    exact ⟨j, hj, hη, ht⟩
  · obtain ⟨ha, hb⟩ := h5 p t ht
    exact ⟨ha, by rw [hC]; exact hb⟩

theorem stageThree_cutoff
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (f : X → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hpert : ∀ p, ‖f p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ ≤
      4 * gafKappa / 5 * ρ p)
    (hZM : ∀ (j : P.slim.finite_centres.toFinset) p, P.slim.cutoff j.1 p = 0 →
      |gafSlimMarker P.toLocalChartFamily P.zero j (f p)| ≤ ρ j.1 / 32) :
    ContDiff ℝ ∞ (gafStageThreeCutoff P.toLocalChartFamily P.zero) ∧
      (∀ z, gafStageThreeCutoff P.toLocalChartFamily P.zero z ∈ Icc (0 : ℝ) 1) ∧
      (∀ p, (∃ j : P.slim.finite_centres.toFinset, p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
          |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 6 * (10 ^ 5 * Δ)) →
        gafStageThreeCutoff P.toLocalChartFamily P.zero (f p) = 1) ∧
      (∀ p, f p ∈ tsupport (gafStageThreeCutoff P.toLocalChartFamily P.zero) →
        ∃ j : P.slim.finite_centres.toFinset, p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
          |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| <
            7 * (10 ^ 5 * Δ)) ∧
      (∀ p, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖fderiv ℝ (gafStageThreeCutoff P.toLocalChartFamily P.zero)
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • f p)‖ ≤
            gafCutoffConstant / ρ p) := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ
  have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := by nlinarith only [hLΛ]
  have hℓ : (1 : ℝ) ≤ 10 ^ 5 * Δ := by nlinarith only [hΔ]
  have hζI : ∀ (j : P.slim.finite_centres.toFinset) p, P.slim.cutoff j.1 p ∈ Icc (0 : ℝ) 1 := by
    intro j p
    have hj := (Set.Finite.mem_toFinset _).mp j.2
    rw [slimFamily_cutoff_eq P.toLocalChartFamily hj]
    exact (P.slim.centre j.1 hj).cutoff_mem_Icc p
  have hζU : ∀ (j : P.slim.finite_centres.toFinset) p, p ∉ ball j.1 (1000000 * Δ * ρ j.1) →
      P.slim.cutoff j.1 p = 0 := by
    intro j p hp
    by_contra h
    exact hp (cgpMarkerCutoff_ne_zero P.toLocalChartFamily hΔ0 (.inr (.inl j)) p h)
  have hcomp : ∀ (j : P.slim.finite_centres.toFinset) p, 0 < P.slim.cutoff j.1 p →
      3 / 4 * ρ j.1 ≤ ρ p ∧ ρ p ≤ 5 / 4 * ρ j.1 ∧
        ‖planeAxis ((P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p)‖ ≤
          9 * (10 ^ 5 * Δ) := by
    intro j p hpos
    have hj := (Set.Finite.mem_toFinset _).mp j.2
    obtain ⟨h1, h2⟩ := cgpMarkerCutoff_scale P.toLocalChartFamily P.zero hΔ hσs hσs1 hΛ
      hsmall (.inr (.inl j)) p hpos
    change 3 * ρ j.1 / 4 ≤ ρ p at h1
    change ρ p ≤ 5 * ρ j.1 / 4 at h2
    have hpos' : 0 < (P.slim.centre j.1 hj).cutoff p := by
      rw [← slimFamily_cutoff_eq P.toLocalChartFamily hj]
      exact hpos
    have h3 := (P.slim.centre j.1 hj).abs_coord_le_of_mem_tsupport (subset_tsupport _ hpos'.ne')
    refine ⟨by linarith only [h1], by linarith only [h2], ?_⟩
    rw [norm_planeAxis]
    linarith only [h3, hΔ]
  have hplateau : ∀ (j : P.slim.finite_centres.toFinset) p, p ∈ ball j.1 (1000000 * Δ * ρ j.1) →
      ‖planeAxis ((P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p)‖ <
        6 * (10 ^ 5 * Δ) → P.slim.cutoff j.1 p = 1 := by
    intro j p hp hη
    have hj := (Set.Finite.mem_toFinset _).mp j.2
    rw [norm_planeAxis] at hη
    rw [slimFamily_cutoff_eq P.toLocalChartFamily hj]
    refine (P.slim.centre j.1 hj).cutoff_eq_one_of_abs_coord_le ?_ (by linarith only [hη, hΔ])
    convert hp using 2
    norm_num
  have hkappa : gafKappa = 1 / (1000 * ((gafMultiplicity : ℝ) + 1) * cgpProfileBound ^ 2) := rfl
  have hC : gafCutoffConstant = 10 ^ 4 * ((gafMultiplicity : ℝ) + 1) ^ 2 * cgpProfileBound ^ 4 :=
    rfl
  rw [hkappa] at hpert
  obtain ⟨h1, h2, h3, h4, h5⟩ := uniformAxisCutoff_plateau_support_derivative_bound edgeTransition_contDiff
    (fun _ ht => edgeTransition_eq_zero ht) (fun _ ht => edgeTransition_eq_one ht)
    edgeTransition_mem_Icc cgpProfileBound_spec.1 abs_deriv_edgeTransition_le_cgpProfileBound
    gafMultiplicity (gafSlimVector P.toLocalChartFamily P.zero)
    (gafSlimMarker P.toLocalChartFamily P.zero) (fun _ => norm_blockVectorCLM_le _)
    (fun _ => norm_blockMarkerCLM_le _) hℓ (fun j : P.slim.finite_centres.toFinset => ρ j.1)
    (fun _ => hρ _) ρ hρ (fun j => ball j.1 (1000000 * Δ * ρ j.1))
    (fun j p => planeAxis ((P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p))
    (fun j p => P.slim.cutoff j.1 p) hζI (cgpGlobalMap P.toLocalChartFamily P.zero) f hζU
    (gafSlim_block P.toLocalChartFamily P.zero)
    (gafSlim_count P hΛ hΔ hμ hτ hLΛ hLmax he hT) hcomp hplateau hpert hZM
  refine ⟨h1, h2, fun p hp => h3 p ?_, fun p hp => ?_, fun p t ht => ?_⟩
  · obtain ⟨j, hj, hη⟩ := hp
    exact ⟨j, hj, by rw [norm_planeAxis]; exact hη⟩
  · obtain ⟨j, hj, hη⟩ := h4 p hp
    rw [norm_planeAxis] at hη
    exact ⟨j, hj, hη⟩
  · rw [hC]
    exact h5 p t ht

end DifferentialGeometry.Geometry.Collapse

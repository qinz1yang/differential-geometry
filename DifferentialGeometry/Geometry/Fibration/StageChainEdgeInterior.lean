module

public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeRatio
public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeRemainder
public import DifferentialGeometry.Geometry.Fibration.StageChainEdpHeight
public import DifferentialGeometry.Topology.Maps.RelativeInteriorRemoval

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
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem abs_proj_zero_le_norm (v : ℝ²) : |EuclideanSpace.proj (0 : Fin 2) v| ≤ ‖v‖ := by
  have h := PiLp.norm_apply_le v (0 : Fin 2)
  rw [Real.norm_eq_abs] at h
  exact h

theorem mem_relInterior_iff_of_mem_interior {M : Type*} [TopologicalSpace M] {M₂ X' : Set M}
    {x : M} (hx : x ∈ interior M₂) :
    x ∈ Subtype.val '' interior (Subtype.val ⁻¹' (M₂ ∩ X') : Set M₂) ↔ x ∈ interior X' := by
  rw [DifferentialGeometry.Topology.mem_image_interior_preimage_val_iff]
  constructor
  · rintro ⟨-, O, hO, hxO, hOA⟩
    refine mem_interior.mpr ⟨O ∩ interior M₂, fun y hy => (hOA ⟨hy.1,
      interior_subset hy.2⟩).2, hO.inter isOpen_interior, hxO, hx⟩
  · intro hxX
    exact ⟨interior_subset hx, interior X', isOpen_interior, hxX,
      fun y hy => ⟨hy.2, interior_subset hy.1⟩⟩

namespace StageChainWithPlanes

theorem height_lt_of_mem_interior
    {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz} (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (hΔ : 2 ≤ Δ) (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000) {Y : Set X}
    (hY : ∀ y ∈ Y, EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
        (Ĉ.toChain.E y)) / Ĉ.toChain.scale y ≤ 4 * Δ ∧
      ∃ k : L.edge.finite_centres.toFinset,
        9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) (Ĉ.toChain.E y) ∧
        ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) (Ĉ.toChain.E y)‖ <
          4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k))) (Ĉ.toChain.E y))
    {x : X} (hx : x ∈ interior Y) :
    EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
      (Ĉ.toChain.E x)) / Ĉ.toChain.scale x < 4 * Δ := by
  have hT := (hY x (interior_subset hx)).1
  obtain ⟨k, hv, hu⟩ := (hY x (interior_subset hx)).2
  rcases lt_or_eq_of_le hT with hlt | hT4
  · exact hlt
  exfalso
  have hV : x ∈ {p | L.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
        (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ} :=
    Or.inr ⟨(Ĉ.toChain.scale_pos x).2, hT⟩
  obtain ⟨hball, hη, ht, -⟩ := Ĉ.toChain.ratio_localization hΔ k hv hu hV
  have hmk : blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
      (.inr (.inr (.inl k))) (Ĉ.toChain.E x) = ρ k.1 :=
    Ĉ.edge_plateau k hball (by linarith)
      (by change L.edge.smoothing x / ρ x < 6 * Δ; linarith)
  have hrk := hρ k.1
  have hk := (Set.Finite.mem_toFinset _).mp k.2
  have hg : |EuclideanSpace.proj (0 : Fin 2) (gafEdgeVector L.toLocalChartFamily L.zero
      ⟨k.1, (Set.Finite.mem_toFinset _).mpr hk⟩ (Ĉ.toChain.E x)) / ρ k.1| < 4 * Δ := by
    rw [abs_div, abs_of_pos hrk, div_lt_iff₀ hrk]
    have h1 := abs_proj_zero_le_norm (blockVectorCLM (V := fun _ : GlobalBlockIndex
      L.toLocalChartFamily L.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x))
    rw [hmk] at hu
    exact lt_of_le_of_lt h1 hu
  have hR := Ĉ.toChain.edge_vertical_rank (L := L) (Ĉ.rough.cw_nonneg 0)
    (Ĉ.rough.sigma_le 0).le hc hϑ hε0 hε hγc hγc1 hβc1 hk x hball (by linarith) (by linarith)
    hg hT4
  obtain ⟨W, hW⟩ := hR.2.2.2.2 id 1 (hasDerivAt_id _) one_ne_zero ((0 : ℝ), (1 : ℝ))
  have hW2 : mvfderiv 𝓘(ℝ, E3) (fun z => EuclideanSpace.proj (0 : Fin 2)
      (gafHeightVector L.toLocalChartFamily L.zero (Ĉ.toChain.E z)) / Ĉ.toChain.scale z) x W =
      1 := congrArg Prod.snd hW
  have hmax : IsLocalMax (fun z => EuclideanSpace.proj (0 : Fin 2)
      (gafHeightVector L.toLocalChartFamily L.zero (Ĉ.toChain.E z)) / Ĉ.toChain.scale z) x := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    rw [hT4]
    exact (hY y (interior_subset hy)).1
  rw [hmax.mvfderiv_eq_zero (I := 𝓘(ℝ, E3)) BoundarylessManifold.isInteriorPoint] at hW2
  exact zero_ne_one hW2

theorem edgeBase_ratio
    {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz} (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) {y : X}
    (hy : y ∈ {x | (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x) ∈
        Ĉ.toChain.finalBase 1 ∧
        ∃ k : L.edge.finite_centres.toFinset,
          9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k)))
            ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x)) ∧
          ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k)))
            ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x))‖ <
          4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k)))
            ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x))} ∩
      ({p | L.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
          (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ})) :
    EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
        (Ĉ.toChain.E y)) / Ĉ.toChain.scale y ≤ 4 * Δ ∧
      ∃ k : L.edge.finite_centres.toFinset,
        9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) (Ĉ.toChain.E y) ∧
        ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) (Ĉ.toChain.E y)‖ <
          4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k))) (Ĉ.toChain.E y) := by
  have hV := hy.2
  rw [Ĉ.toChain.vertical_eq] at hV
  obtain ⟨k, hv, hu⟩ := hy.1.2
  rw [gafStageQ_edgeMarker] at hv hu
  rw [gafStageQ_edgeVector] at hu
  exact ⟨hV, k, hv, hu⟩

theorem interior_edgeBase_eq
    {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz} (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (hΔ : 2 ≤ Δ) (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000) :
    interior ({x | (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x) ∈
        Ĉ.toChain.finalBase 1 ∧
        ∃ k : L.edge.finite_centres.toFinset,
          9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k)))
            ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x)) ∧
          ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k)))
            ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x))‖ <
          4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k)))
            ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x))} ∩
      ({p | L.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
          (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ})) =
    {x | EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
        (Ĉ.toChain.E x)) / Ĉ.toChain.scale x < 4 * Δ} ∩
      {x | ∃ k : L.toLocalChartFamily.edge.finite_centres.toFinset,
        blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) (Ĉ.toChain.E x) = ρ k.1 ∧
        ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) (Ĉ.toChain.E x)‖ < 4 * Δ * ρ k.1} := by
  apply Subset.antisymm
  · intro x hx
    have hxT := Ĉ.height_lt_of_mem_interior hΔ hc hϑ hε0 hε hγc hγc1 hβc1
      (fun y hy => Ĉ.edgeBase_ratio hy) hx
    obtain ⟨hT, k, hv, hu⟩ := Ĉ.edgeBase_ratio (interior_subset hx)
    have hV : x ∈ {p | L.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
          (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ} :=
      Or.inr ⟨(Ĉ.toChain.scale_pos x).2, hT⟩
    obtain ⟨hball, hη, ht, -⟩ := Ĉ.toChain.ratio_localization hΔ k hv hu hV
    have hΔpos : 0 < Δ := lt_of_lt_of_le (by norm_num) hΔ
    have h46 : (401 / 100 : ℝ) * Δ < 6 * Δ :=
      mul_lt_mul_of_pos_right (by norm_num) hΔpos
    have hmk : blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl k))) (Ĉ.toChain.E x) = ρ k.1 :=
      Ĉ.edge_plateau k hball (lt_trans hη h46) (lt_trans ht h46)
    exact ⟨hxT, k, hmk,
      lt_of_lt_of_eq hu (congrArg (fun r : ℝ => 4 * Δ * r) hmk)⟩
  · refine interior_maximal (fun x hx => ?_) Ĉ.isOpen_edgeCandidate
    obtain ⟨hxT, k, hv, hu⟩ := hx
    have hxT' : EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
        (Ĉ.toChain.E x)) / Ĉ.toChain.scale x < 4 * Δ := hxT
    have hV : x ∈ {p | L.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
          (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ} :=
      Or.inr ⟨(Ĉ.toChain.scale_pos x).2, hxT'.le⟩
    obtain ⟨hW, h9, h4⟩ := Ĉ.toChain.stageTwo_mem_base k hv hu hV
    exact ⟨⟨hW, k, h9, h4⟩, hV⟩

theorem edgeCandidate_subset_interior
    {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz} (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) :
    {x | EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
        (Ĉ.toChain.E x)) / Ĉ.toChain.scale x < 4 * Δ} ∩
      {x | ∃ k : L.toLocalChartFamily.edge.finite_centres.toFinset,
        blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) (Ĉ.toChain.E x) = ρ k.1 ∧
        ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) (Ĉ.toChain.E x)‖ < 4 * Δ * ρ k.1} ⊆
    interior ({x | (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x) ∈
        Ĉ.toChain.finalBase 1 ∧
        ∃ k : L.edge.finite_centres.toFinset,
          9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k)))
            ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x)) ∧
          ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k)))
            ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x))‖ <
          4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k)))
            ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x))} ∩
      ({p | L.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
          (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ})) := by
  refine interior_maximal (fun x hx => ?_) Ĉ.isOpen_edgeCandidate
  obtain ⟨hxT, k, hv, hu⟩ := hx
  have hxT' : EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
      (Ĉ.toChain.E x)) / Ĉ.toChain.scale x < 4 * Δ := hxT
  have hV : x ∈ {p | L.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
        (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ} :=
    Or.inr ⟨(Ĉ.toChain.scale_pos x).2, hxT'.le⟩
  obtain ⟨hW, h9, h4⟩ := Ĉ.toChain.stageTwo_mem_base k hv hu hV
  exact ⟨⟨hW, k, h9, h4⟩, hV⟩

theorem smallerSet_subset_interior_edgeBase
    {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz} (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw)
    (k : L.toLocalChartFamily.edge.finite_centres.toFinset) {x : X}
    (hball : x ∈ ball k.1 (100 * Δ * ρ k.1)) (hη : |L.edge.coord k.1 x| ≤ 35 / 10 * Δ)
    (ht : L.edge.smoothing x / ρ x ≤ 35 / 10 * Δ) :
    x ∈ interior ({x | (gafStageQ L.toLocalChartFamily L.zero 1).starProjection
          (Ĉ.toChain.E x) ∈ Ĉ.toChain.finalBase 1 ∧
        ∃ k : L.edge.finite_centres.toFinset,
          9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k)))
            ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x)) ∧
          ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k)))
            ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x))‖ <
          4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k)))
            ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x))} ∩
      ({p | L.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
          (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ})) := by
  exact Ĉ.edgeCandidate_subset_interior
    (interior_subset (Ĉ.smaller_set_interior k hball hη ht))

end StageChainWithPlanes

end DifferentialGeometry.Geometry.Collapse

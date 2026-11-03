module

public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeBaseExact
public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeSublevel
public import DifferentialGeometry.Geometry.Fibration.StageChainSubmersion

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

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
  {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz}

namespace StageChainWithPlanes

theorem edgeBase_eq_inter (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) :
    ∃ O : Set (BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)), IsOpen O ∧
      Ĉ.edgeMarkedBase = Ĉ.toChain.finalBase 1 ∩ O := by
  refine ⟨⋃ k : L.edge.finite_centres.toFinset,
    {w | 9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl k))) w ∧
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl k))) w‖ <
        4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) w}, isOpen_iUnion fun k => ?_, ?_⟩
  · have hv := (blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
      (.inr (.inr (.inl k)))).continuous
    have hu := (blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
      (.inr (.inr (.inl k)))).continuous
    exact (isOpen_lt continuous_const hv).inter (isOpen_lt hu.norm (continuous_const.mul hv))
  · ext w
    simp only [mem_inter_iff, mem_iUnion, mem_ofPred_eq]
    exact Iff.rfl

theorem edgeBase_patch_eq (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (hΔ : 2 ≤ Δ)
    (i : L.edge.finite_centres.toFinset) :
    {w | w ∈ Ĉ.toChain.finalBase 1 ∧
      9 / 10 * ρ i.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl i))) w ∧
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl i))) w‖ <
        4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl i))) w} =
      (Ĉ.toChain.finalBase 1 ∩ markedCondition
        (axisCoordCLM.comp (gafEdgeVector L.toLocalChartFamily L.zero i))
        (gafEdgeMarker L.toLocalChartFamily L.zero i) (ρ i.1) Δ) ∩
        {w | ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl i))) w‖ < 4 * Δ * ρ i.1} ∧
    ∀ w ∈ {w | w ∈ Ĉ.toChain.finalBase 1 ∧
      9 / 10 * ρ i.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl i))) w ∧
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl i))) w‖ <
        4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl i))) w},
      blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl i))) w = ρ i.1 := by
  refine ⟨?_, fun w hw => (Ĉ.edgeBase_mem_patch hΔ i hw.1 hw.2.1 hw.2.2).2.1⟩
  ext w
  constructor
  · rintro ⟨hW, hv, hu⟩
    obtain ⟨hmem, -, hu'⟩ := Ĉ.edgeBase_mem_patch hΔ i hW hv hu
    exact ⟨hmem, hu'⟩
  · rintro ⟨hmem, hu⟩
    obtain ⟨hB, hm⟩ := Ĉ.mem_edgeMarkedBase_of_mem_markedPatch i hmem hu
    obtain ⟨-, k, hv, hu'⟩ := hB
    refine ⟨hmem.1, ?_, ?_⟩
    · rw [hm]
      have hrk := hρ i.1
      linarith
    · rw [hm]
      exact hu

theorem edgeTotal_eq_witnessed (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (hΔ : 2 ≤ Δ) :
    Ĉ.edgeTotal =
      {x | EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
          (Ĉ.toChain.E x)) / Ĉ.toChain.scale x ≤ 4 * Δ} ∩
      {x | ∃ k : L.edge.finite_centres.toFinset,
        blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) (Ĉ.toChain.E x) = ρ k.1 ∧
        ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) (Ĉ.toChain.E x)‖ < 4 * Δ * ρ k.1} := by
  have hV := Ĉ.toChain.vertical_eq
  ext x
  constructor
  · rintro ⟨⟨hW, k, hv, hu⟩, hxV⟩
    have hT : x ∈ {p | EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily
        L.zero (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ} := hV ▸ hxV
    have hv' := hv
    have hu' := hu
    rw [gafStageQ_edgeMarker] at hv' hu'
    rw [gafStageQ_edgeVector] at hu'
    have hm := Ĉ.marker_eq_of_ratio_ge hΔ k hv'.le hu' hxV
    refine ⟨hT, k, hm, ?_⟩
    rw [hm] at hu'
    exact hu'
  · rintro ⟨hT, k, hm, hu⟩
    have hxV : x ∈ {p | L.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
          (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ} :=
      Or.inr ⟨(Ĉ.toChain.scale_pos x).2, hT⟩
    obtain ⟨hW, h9, h4⟩ := Ĉ.toChain.stageTwo_mem_base k hm hu hxV
    exact ⟨⟨hW, k, h9, h4⟩, hxV⟩

theorem edgeTotal_fibre_eq (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (hΔ2 : 2 ≤ Δ)
    (k : L.edge.finite_centres.toFinset)
    {w : BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)}
    (hw : w ∈ Ĉ.toChain.finalBase 1 ∩ markedCondition
      (axisCoordCLM.comp (gafEdgeVector L.toLocalChartFamily L.zero k))
      (gafEdgeMarker L.toLocalChartFamily L.zero k) (ρ k.1) Δ)
    (hu : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
      (.inr (.inr (.inl k))) w‖ < 4 * Δ * ρ k.1) :
    {x | x ∈ Ĉ.edgeTotal ∧ (gafStageQ L.toLocalChartFamily L.zero 1).starProjection
        (Ĉ.toChain.E x) = w} =
      {x | x ∈ ball k.1 (100 * Δ * ρ k.1) ∧ |L.edge.coord k.1 x| < 5 * Δ ∧
        L.edge.smoothing x / ρ x < 5 * Δ ∧
        EuclideanSpace.proj (0 : Fin 2) (gafEdgeVector L.toLocalChartFamily L.zero k
          (Ĉ.toChain.E x)) / ρ k.1 =
          ((ρ k.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector L.toLocalChartFamily L.zero k)) w ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
          (Ĉ.toChain.E x)) / Ĉ.toChain.scale x ≤ 4 * Δ} := by
  have hΔ0 : 0 < Δ := by linarith
  have hrk := hρ k.1
  have hmark : gafEdgeMarker L.toLocalChartFamily L.zero k w = ρ k.1 :=
    Ĉ.edgeBase_marker k w hw
  have hwB : w ∈ Ĉ.edgeMarkedBase := (Ĉ.mem_edgeMarkedBase_of_mem_markedPatch k hw hu).1
  set a : ℝ := ((ρ k.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector L.toLocalChartFamily
    L.zero k)) w with ha_def
  have ha_eq : a = (ρ k.1)⁻¹ * EuclideanSpace.proj (0 : Fin 2)
      (blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl k))) w) := rfl
  have hiff : ∀ x : X, EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily
      L.zero (Ĉ.toChain.E x)) / Ĉ.toChain.scale x ≤ 4 * Δ →
      ((x ∈ ball k.1 (100 * Δ * ρ k.1) ∧ |L.edge.coord k.1 x| < 5 * Δ ∧
        L.edge.smoothing x / ρ x < 5 * Δ ∧
        EuclideanSpace.proj (0 : Fin 2) (gafEdgeVector L.toLocalChartFamily L.zero k
          (Ĉ.toChain.E x)) / ρ k.1 = a) ↔
        (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x) = w) := by
    intro x hTx
    have hvec : blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl k))) ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection
          (Ĉ.toChain.E x)) = blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero
            => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x) :=
      gafStageQ_edgeVector L.toLocalChartAtlas k (Ĉ.toChain.E x)
    constructor
    · rintro ⟨hp, hη, ht, hga⟩
      have hmem := Ĉ.toChain.submersion_edge Ĉ.rough k hp hη ht
      refine ((Ĉ.edgeBase_chart k).2.1).injOn hmem.1 hw ?_
      change (ρ k.1)⁻¹ * EuclideanSpace.proj (0 : Fin 2) (blockVectorCLM (V := fun _ :
        GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) (.inr (.inr (.inl k)))
          ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x))) = a
      rw [hvec, ← hga, div_eq_inv_mul]
      rfl
    · intro hxw
      have hv : 9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily
          L.zero => ℝ²) (.inr (.inr (.inl k))) ((gafStageQ L.toLocalChartFamily L.zero 1
          ).starProjection (Ĉ.toChain.E x)) := by
        rw [hxw]
        exact hw.2.1
      have hu' : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection
            (Ĉ.toChain.E x))‖ < 4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily
              L.zero => ℝ²) (.inr (.inr (.inl k))) ((gafStageQ L.toLocalChartFamily L.zero 1
          ).starProjection (Ĉ.toChain.E x)) := by
        rw [hxw]
        change ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) w‖ < 4 * Δ * gafEdgeMarker L.toLocalChartFamily L.zero k w
        rw [hmark]
        exact hu
      obtain ⟨hball, hη, ht, -⟩ := Ĉ.toChain.stageTwo_ratio_localization hΔ2 k hv hu'
        (Or.inr ⟨(Ĉ.toChain.scale_pos x).2, hTx⟩)
      refine ⟨hball, by linarith, by linarith, ?_⟩
      rw [hxw] at hvec
      change EuclideanSpace.proj (0 : Fin 2) (blockVectorCLM (V := fun _ :
        GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x)) /
          ρ k.1 = a
      rw [← hvec, ha_eq, div_eq_inv_mul]
  have hVeq := Ĉ.toChain.vertical_eq
  ext x
  constructor
  · rintro ⟨⟨-, hxV⟩, hxw⟩
    have hT : EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
        (Ĉ.toChain.E x)) / Ĉ.toChain.scale x ≤ 4 * Δ := by
      have h : x ∈ {p | EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily
        L.zero (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ} := hVeq ▸ hxV
      exact h
    obtain ⟨hp, hη, ht, hga⟩ := (hiff x hT).mpr hxw
    exact ⟨hp, hη, ht, hga, hT⟩
  · rintro ⟨hp, hη, ht, hga, hT⟩
    have hxw := (hiff x hT).mp ⟨hp, hη, ht, hga⟩
    have hxB : (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x) ∈
        Ĉ.edgeMarkedBase := by
      rw [hxw]
      exact hwB
    have hxV : x ∈ {p | L.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
          (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ} :=
      Or.inr ⟨(Ĉ.toChain.scale_pos x).2, hT⟩
    exact ⟨⟨hxB, hxV⟩, hxw⟩

theorem row (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (hΔ : 2 ≤ Δ) :
    (∃ O : Set (BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)), IsOpen O ∧
      Ĉ.edgeMarkedBase = Ĉ.toChain.finalBase 1 ∩ O) ∧
    (∀ i : L.edge.finite_centres.toFinset, type_of% (Ĉ.edgeBase_patch_eq hΔ i)) ∧
    type_of% (Ĉ.edgeBase_ge_eq_base hΔ) ∧
    (∀ q ∈ Ĉ.edgeTotal, ∀ i : L.edge.finite_centres.toFinset,
      9 / 10 * ρ i.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl i))) ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection
          (Ĉ.toChain.E q)) →
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl i))) ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection
          (Ĉ.toChain.E q))‖ <
        4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl i))) ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection
            (Ĉ.toChain.E q)) →
      q ∈ ball i.1 (100 * Δ * ρ i.1) ∧ |L.edge.coord i.1 q| < 401 / 100 * Δ ∧
        L.edge.smoothing q / ρ q < 401 / 100 * Δ ∧ L.edge.cutoff i.1 q = 1) ∧
    (∀ (k : L.edge.finite_centres.toFinset) (x : X), x ∈ ball k.1 (100 * Δ * ρ k.1) →
      |L.edge.coord k.1 x| ≤ 35 / 10 * Δ → L.edge.smoothing x / ρ x ≤ 35 / 10 * Δ →
      x ∈ interior Ĉ.edgeTotal) ∧
    Ĉ.edgeTotal = {x | (gafStageQ L.toLocalChartFamily L.zero 1).starProjection
        (Ĉ.toChain.E x) ∈ Ĉ.edgeMarkedBase} ∩
      {x | EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
        (Ĉ.toChain.E x)) / Ĉ.toChain.scale x ≤ 4 * Δ} ∧
    type_of% (Ĉ.edgeTotal_eq_witnessed hΔ) ∧
    (∀ (k : L.edge.finite_centres.toFinset)
      (w : BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)),
      w ∈ Ĉ.toChain.finalBase 1 ∩ markedCondition
        (axisCoordCLM.comp (gafEdgeVector L.toLocalChartFamily L.zero k))
        (gafEdgeMarker L.toLocalChartFamily L.zero k) (ρ k.1) Δ →
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl k))) w‖ < 4 * Δ * ρ k.1 →
      {x | x ∈ Ĉ.edgeTotal ∧ (gafStageQ L.toLocalChartFamily L.zero 1).starProjection
          (Ĉ.toChain.E x) = w} =
        {x | x ∈ ball k.1 (100 * Δ * ρ k.1) ∧ |L.edge.coord k.1 x| < 5 * Δ ∧
          L.edge.smoothing x / ρ x < 5 * Δ ∧
          EuclideanSpace.proj (0 : Fin 2) (gafEdgeVector L.toLocalChartFamily L.zero k
            (Ĉ.toChain.E x)) / ρ k.1 =
            ((ρ k.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector L.toLocalChartFamily L.zero k)) w ∧
          EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
            (Ĉ.toChain.E x)) / Ĉ.toChain.scale x ≤ 4 * Δ}) := by
  refine ⟨Ĉ.edgeBase_eq_inter, fun i => Ĉ.edgeBase_patch_eq hΔ i,
    Ĉ.edgeBase_ge_eq_base hΔ, fun q hq i hv hu => ?_,
    fun k x hball hη ht => Ĉ.smallerSet_subset_interior_edgeBase k hball hη ht, ?_,
    Ĉ.edgeTotal_eq_witnessed hΔ, fun k w hw hu => Ĉ.edgeTotal_fibre_eq hΔ k hw hu⟩
  · exact Ĉ.toChain.stageTwo_ratio_localization hΔ i hv hu hq.2
  · exact Ĉ.edgeBase_eq_heightSublevel

end StageChainWithPlanes

end DifferentialGeometry.Geometry.Collapse

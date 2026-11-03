module

public import DifferentialGeometry.Geometry.Fibration.CircleSlimEdgeMarkerBounds
public import DifferentialGeometry.Geometry.Fibration.StageChainWitness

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

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

theorem norm_axis_comp_blockVector_le {κ : Type*} [Fintype κ] (t : κ) :
    ‖axisCoordCLM.comp (blockVectorCLM (V := fun _ : κ => ℝ²) t)‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by nlinarith [norm_axisCoordCLM_le, norm_blockVectorCLM_le (V := fun _ : κ => ℝ²) t,
      norm_nonneg axisCoordCLM, norm_nonneg (blockVectorCLM (V := fun _ : κ => ℝ²) t)])

namespace StageChain

variable {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem axis_coordinate_lt_of_ratio_on_segment (C : StageChain P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000) {ℓ : ℝ}
    (hℓ : 1 ≤ ℓ) (i : RetainedMarkerIndex P.toLocalChartFamily) :
    ∀ p, ∀ t ∈ Icc (0 : ℝ) 1,
      9 / 10 * ρ (cgpMarkerCentre P.toLocalChartFamily i) <
        blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero i)
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.E p) →
      ‖(axisCoordCLM.comp (blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero =>
          ℝ²) (cgpMarkerTag P.toLocalChartFamily P.zero i)))
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.E p)‖ ≤
        4 * ℓ * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero i)
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.E p) →
      0 < cgpMarkerCutoff P.toLocalChartFamily i p ∧
        p ∈ ball (cgpMarkerCentre P.toLocalChartFamily i)
          (cgpMarkerDomain P.toLocalChartFamily i * ρ (cgpMarkerCentre P.toLocalChartFamily i)) ∧
        ‖axisCoordCLM
          (cgpCoord P.toLocalChartFamily P.zero (cgpMarkerTag P.toLocalChartFamily P.zero i) p)‖ <
          401 / 100 * ℓ := by
  intro p t ht hmark hratio
  obtain ⟨hΛ, hΔ, -, -, -, -, -, -, hσs, hσs1, -, -, -⟩ := C.std
  have hΔ0 : 0 < Δ := by linarith
  have hblock : ∀ q, (axisCoordCLM.comp (blockVectorCLM
      (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero i)))
          (cgpGlobalMap P.toLocalChartFamily P.zero q) =
        (ρ (cgpMarkerCentre P.toLocalChartFamily i) * cgpMarkerCutoff P.toLocalChartFamily i q) •
          axisCoordCLM
            (cgpCoord P.toLocalChartFamily P.zero (cgpMarkerTag P.toLocalChartFamily P.zero i) q) ∧
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero i)
          (cgpGlobalMap P.toLocalChartFamily P.zero q) =
        ρ (cgpMarkerCentre P.toLocalChartFamily i) * cgpMarkerCutoff P.toLocalChartFamily i q := by
    intro q
    obtain ⟨h1, h2⟩ := cgpGlobalMap_markerBlock P.toLocalChartFamily P.zero i q
    refine ⟨?_, h2⟩
    rw [ContinuousLinearMap.comp_apply, h1, map_smul]
  obtain ⟨hpos, hη⟩ := norm_coordinate_lt_of_ratio_on_segment
    (cgpGlobalMap P.toLocalChartFamily P.zero) C.E
    (axisCoordCLM.comp (blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (cgpMarkerTag P.toLocalChartFamily P.zero i)))
    (blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero i))
    (norm_axis_comp_blockVector_le _) (norm_blockMarkerCLM_le _)
    (cgpMarkerCutoff P.toLocalChartFamily i) ρ
    (fun q => axisCoordCLM
      (cgpCoord P.toLocalChartFamily P.zero (cgpMarkerTag P.toLocalChartFamily P.zero i) q))
    (hρ _) hℓ hc hblock
    (fun q => (cgpMarkerCutoff_mem_Icc P.toLocalChartFamilyQ hΔ0 i q).1)
    (C.segment_am0_param i)
    (cgpMarkerCutoff_scale P.toLocalChartFamily P.zero hΔ hσs hσs1 hΛ C.small_scale_bound i)
    C.stage_error_lt.2.2 p t ht hmark hratio
  exact ⟨hpos, cgpMarkerCutoff_ne_zero P.toLocalChartFamily hΔ0 i p hpos.ne', hη⟩

theorem slim_axis (C : StageChain P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (j : P.slim.finite_centres.toFinset) :
    ∀ p, ∀ t ∈ Icc (0 : ℝ) 1,
      9 / 10 * ρ j.1 < gafSlimMarker P.toLocalChartFamily P.zero j
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.E p) →
      ‖(axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.E p)‖ ≤
        4 * (10 ^ 5 * Δ) * gafSlimMarker P.toLocalChartFamily P.zero j
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.E p) →
      p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
        |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| <
          401 / 100 * (10 ^ 5 * Δ) ∧
        P.slim.cutoff j.1 p = 1 := by
  intro p t ht hmark hratio
  obtain ⟨-, hΔ, -⟩ := C.std
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hℓ : (1 : ℝ) ≤ 10 ^ 5 * Δ := by nlinarith
  obtain ⟨-, hdom, hη⟩ := C.axis_coordinate_lt_of_ratio_on_segment hc hℓ (.inr (.inl j)) p t ht hmark hratio
  have hp : p ∈ ball j.1 (1000000 * Δ * ρ j.1) := hdom
  change ‖axisCoordCLM (planeAxis ((P.slim.centre j.1 hj).coord p))‖ <
    401 / 100 * (10 ^ 5 * Δ) at hη
  rw [axisCoordCLM_planeAxis, Real.norm_eq_abs] at hη
  refine ⟨hp, hη, ?_⟩
  rw [slimFamily_cutoff_eq P.toLocalChartFamily hj]
  refine (P.slim.centre j.1 hj).cutoff_eq_one_of_abs_coord_le ?_ ?_
  · convert hp using 2
    norm_num
  · nlinarith

theorem edge_axis (C : StageChain P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (j : P.edge.finite_centres.toFinset) :
    ∀ p, ∀ t ∈ Icc (0 : ℝ) 1,
      9 / 10 * ρ j.1 < gafEdgeMarker P.toLocalChartFamily P.zero j
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.E p) →
      ‖(axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.E p)‖ ≤
        4 * Δ * gafEdgeMarker P.toLocalChartFamily P.zero j
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.E p) →
      0 < P.edge.cutoff j.1 p ∧ p ∈ ball j.1 (100 * Δ * ρ j.1) ∧
        |P.edge.coord j.1 p| < 401 / 100 * Δ := by
  intro p t ht hmark hratio
  obtain ⟨-, hΔ, -⟩ := C.std
  obtain ⟨hpos, hdom, hη⟩ := C.axis_coordinate_lt_of_ratio_on_segment hc hΔ (.inr (.inr j)) p t ht hmark hratio
  change ‖axisCoordCLM (planeAxis (P.edge.coord j.1 p))‖ < 401 / 100 * Δ at hη
  rw [axisCoordCLM_planeAxis, Real.norm_eq_abs] at hη
  exact ⟨hpos, hdom, hη⟩

theorem segment_one (C : StageChain P Kj Ξ Γ S eg c cw) (p : X) :
    (1 - (1 : ℝ)) • cgpGlobalMap P.toLocalChartFamily P.zero p + (1 : ℝ) • C.E p = C.E p := by
  rw [sub_self, zero_smul, zero_add, one_smul]

theorem slim_cutoff_and_coordinate_of_axis_marker (C : StageChain P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (j : P.slim.finite_centres.toFinset) (p : X)
    (hm : 9 / 10 * ρ j.1 < gafSlimMarker P.toLocalChartFamily P.zero j (C.E p))
    (hr : ‖(axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) (C.E p)‖ ≤
      4 * (10 ^ 5 * Δ) * gafSlimMarker P.toLocalChartFamily P.zero j (C.E p)) :
    p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
      |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| <
        401 / 100 * (10 ^ 5 * Δ) ∧
      P.slim.cutoff j.1 p = 1 :=
  C.slim_axis hc j p 1 ⟨zero_le_one, le_rfl⟩ (by rw [C.segment_one]; exact hm)
    (by rw [C.segment_one]; exact hr)

theorem edge_cutoff_and_coordinate_of_axis_marker (C : StageChain P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (j : P.edge.finite_centres.toFinset) (p : X)
    (hm : 9 / 10 * ρ j.1 < gafEdgeMarker P.toLocalChartFamily P.zero j (C.E p))
    (hr : ‖(axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) (C.E p)‖ ≤
      4 * Δ * gafEdgeMarker P.toLocalChartFamily P.zero j (C.E p)) :
    0 < P.edge.cutoff j.1 p ∧ p ∈ ball j.1 (100 * Δ * ρ j.1) ∧
      |P.edge.coord j.1 p| < 401 / 100 * Δ :=
  C.edge_axis hc j p 1 ⟨zero_le_one, le_rfl⟩ (by rw [C.segment_one]; exact hm)
    (by rw [C.segment_one]; exact hr)

end StageChain

end DifferentialGeometry.Geometry.Collapse

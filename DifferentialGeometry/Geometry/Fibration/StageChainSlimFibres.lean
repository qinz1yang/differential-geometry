module

public import DifferentialGeometry.Geometry.Fibration.BaseImages
public import DifferentialGeometry.Geometry.Fibration.SlimLevelSet
public import DifferentialGeometry.Geometry.Fibration.StageChainMarkerPlateaus

@[expose] public section

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold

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

namespace StageChainWithPlanes

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem stageMap_two_eq (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (p : X) :
    C.toChain.stageMap 2 p =
      (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p) := by
  rw [C.toChain.factor 2 p, C.toChain.theta_two_eq_id]
  rfl

theorem slimPatch_marker (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset) :
    ∀ w ∈ C.toChain.slimPatch i, gafSlimMarker P.toLocalChartFamily P.zero i w = ρ i.1 := by
  intro w hw
  obtain ⟨p, ⟨hp, hη⟩, hpw⟩ := (C.toChain.slim_chart_one_sheet C.rough i).2.1 w hw
  rw [← hpw, C.stageMap_two_eq]
  have hmk := marker_stageQ P.toLocalChartFamily P.zero (st := 2) (t := .inr (.inl i))
    (slim_marker_mem_cgpSlimProjectionTags P.toLocalChartFamily P.zero i) (C.toChain.E p)
  change blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i))
    ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p)) = ρ i.1
  rw [hmk]
  exact C.slim_plateau i hp hη

theorem slimBase_marker (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset) :
    ∀ w ∈ C.toChain.finalBase 2 ∩ markedCondition
        (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i))
        (gafSlimMarker P.toLocalChartFamily P.zero i) (ρ i.1) (10 ^ 5 * Δ),
      gafSlimMarker P.toLocalChartFamily P.zero i w = ρ i.1 := by
  intro w hw
  rw [C.toChain.finalBase_inter_slim i, C.toChain.theta_two_eq_id, image_id] at hw
  exact C.slimPatch_marker i w hw

theorem slim_onto (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hw : w ∈ C.toChain.finalBase 2) :
    ∃ p, (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p) = w := by
  obtain ⟨w₀, hw₀, rfl⟩ := hw
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hw₀
  obtain ⟨p, -, hp⟩ := (C.toChain.slim_chart_one_sheet C.rough j).2.1 w₀ hj
  refine ⟨p, ?_⟩
  rw [← C.stageMap_two_eq, hp, C.toChain.theta_two_eq_id]
  rfl

theorem slim_fibre_mem_Y (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset)
    (hm : 9 / 10 * ρ i.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inl i)) w)
    (hr : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i))
        w‖ < 4 * (10 ^ 5 * Δ) *
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i)) w)
    (p : X) (hp : (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p) = w) :
    p ∈ slimChartDomain P.toLocalChartAtlas i := by
  have hstd : 0 ≤ Λ ∧ 1 ≤ Δ ∧ μ ≤ 1 / 100 ∧ τ ≤ 1 / 100 ∧ 1000000 * Δ * Λ < 1 / 100000 ∧
      4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax ∧ e < 1 / 40 ∧ 1600 * (1000000 * Δ) ≤ T ∧
      0 ≤ σs ∧ σs ≤ 1 / 100 ∧ σc ∈ Icc (0 : ℝ) 1 ∧ γc ∈ Icc (0 : ℝ) 1 ∧ εr ∈ Icc (0 : ℝ) 1 :=
    StageChain.casesOn C.toChain (fun std _ _ _ _ _ _ _ _ => std)
  obtain ⟨-, hΔ1, -⟩ := hstd
  have ht := slim_marker_mem_cgpSlimProjectionTags P.toLocalChartFamily P.zero i
  have hmk := marker_stageQ P.toLocalChartFamily P.zero (st := 2) (t := .inr (.inl i)) ht
    (C.toChain.E p)
  have hvk := vector_stageQ P.toLocalChartFamily P.zero (st := 2) (t := .inr (.inl i)) ht
    (C.toChain.E p)
  rw [hp] at hmk hvk
  have h1 : (1 - (1 : ℝ)) • cgpGlobalMap P.toLocalChartFamily P.zero p +
      (1 : ℝ) • C.toChain.E p = C.toChain.E p := by
    rw [sub_self, zero_smul, zero_add, one_smul]
  obtain ⟨hpi, hη, -⟩ := C.toChain.slim_cutoff_and_coordinate_of_marker_ratio hc i p 1 ⟨zero_le_one, le_rfl⟩
    (by rw [h1, ← hmk]; exact hm) (by rw [h1, ← hmk, ← hvk]; exact hr.le)
  exact ⟨hpi, by nlinarith only [hΔ1, hη]⟩

theorem slim_retained_coord_eq (i : P.toLocalChartFamily.slim.finite_centres.toFinset)
    (y : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :
    ((ρ i.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i)) y =
      EuclideanSpace.proj (0 : Fin 2) ((ρ i.1)⁻¹ •
        blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inl i)) y) := by
  simp only [smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul]
  rfl

private theorem abs_slim_axis_inv_smul_lt_GAFC {r L : ℝ} {v : ℝ²}
    (hr : 0 < r) (hv : ‖v‖ < L * r) :
    |EuclideanSpace.proj (0 : Fin 2) (r⁻¹ • v)| < L := by
  have hproj : |EuclideanSpace.proj (0 : Fin 2) (r⁻¹ • v)| ≤ ‖r⁻¹ • v‖ := by
    simpa using PiLp.norm_apply_le (r⁻¹ • v) (0 : Fin 2)
  refine hproj.trans_lt ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr]
  simpa only [mul_comm] using hv

theorem slim_whole_fibre (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hW : w ∈ C.toChain.finalBase 2)
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset)
    (hm : 9 / 10 * ρ i.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inl i)) w)
    (hr : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i))
        w‖ < 4 * (10 ^ 5 * Δ) *
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i)) w) :
    |EuclideanSpace.proj (0 : Fin 2) ((ρ i.1)⁻¹ •
        blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i)) w)| <
        4 * (10 ^ 5 * Δ) ∧
      (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p)) ⁻¹' {w} =
        {p | p ∈ slimChartDomain P.toLocalChartAtlas i ∧ C.toChain.slimChartCoord i p =
          EuclideanSpace.proj (0 : Fin 2) ((ρ i.1)⁻¹ •
            blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
              (.inr (.inl i)) w)} ∧
      Nonempty ((fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
          (C.toChain.E p)) ⁻¹' {w} ≃ₜ
        {p | p ∈ slimChartDomain P.toLocalChartAtlas i ∧
          (P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p =
            EuclideanSpace.proj (0 : Fin 2) ((ρ i.1)⁻¹ •
              blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
                (.inr (.inl i)) w)}) ∧
      IsConnected ((fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
        (C.toChain.E p)) ⁻¹' {w}) := by
  have hri := hρ i.1
  have hY := C.slim_fibre_mem_Y hc w i hm hr
  obtain ⟨p₀, hp₀⟩ := C.slim_onto w hW
  have hY₀ := hY p₀ hp₀
  have hV₀ := C.toChain.slim_mem_patch_of_domain5 i hY₀.1 hY₀.2
  rw [C.stageMap_two_eq, hp₀] at hV₀
  have hv : blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inl i)) w = ρ i.1 := C.slimPatch_marker i w hV₀
  have ha : |EuclideanSpace.proj (0 : Fin 2) ((ρ i.1)⁻¹ •
      blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i)) w)| <
      4 * (10 ^ 5 * Δ) := by
    apply abs_slim_axis_inv_smul_lt_GAFC hri
    rw [hv] at hr
    exact hr
  have hcoord := slim_retained_coord_eq (P := P) i
  have hinj := (C.toChain.slim_chart_one_sheet C.rough i).1.injOn
  have heq : (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
      (C.toChain.E p)) ⁻¹' {w} =
      {p | p ∈ slimChartDomain P.toLocalChartAtlas i ∧ C.toChain.slimChartCoord i p =
        EuclideanSpace.proj (0 : Fin 2) ((ρ i.1)⁻¹ •
          blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
            (.inr (.inl i)) w)} := by
    refine Set.ext (fun p => ?_)
    constructor
    · intro hp
      have hp' : (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p) = w := hp
      refine ⟨hY p hp', ?_⟩
      change EuclideanSpace.proj (0 : Fin 2) ((ρ i.1)⁻¹ •
        blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i))
          ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p))) = _
      rw [hp']
    · rintro ⟨hpY, hpa⟩
      have hVp := C.toChain.slim_mem_patch_of_domain5 i hpY.1 hpY.2
      rw [C.stageMap_two_eq] at hVp
      change (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p) = w
      refine hinj hVp hV₀ ?_
      exact (hcoord _).trans (hpa.trans (hcoord w).symm)
  obtain ⟨⟨φ⟩, hconn, -⟩ := C.toChain.slim_level hc i ha
  refine ⟨ha, heq, ⟨(Homeomorph.setCongr heq).trans φ.symm⟩, ?_⟩
  exact heq.symm ▸ hconn

end StageChainWithPlanes

namespace StageChainWithAdjustmentBound

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse

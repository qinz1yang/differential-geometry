module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageClouds
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChain
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainBases
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainMarkerPlateaus
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainCircleCharts
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainWithAdjustmentBound
public import DifferentialGeometry.Geometry.Collapse.Fibration.SmoothCutoffTubes

public section

set_option autoImplicit false

noncomputable section

section MoveTorusStageCloud

open Set Function Metric Bundle DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Cloud

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

theorem gafCloud_zero_nonempty
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) {j : X}
    (hj : j ∈ L.circle.centres) (h0 : ‖cgpCircleCoord L j hj j‖ ≤ 7) :
    j ∈ gafStageCore L Z 0 ∧ (gafCloud L Z 0).Nonempty := by
  have hmem : j ∈ gafStageCore L Z 0 :=
    ⟨⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩, mem_ball_self (mul_pos (by norm_num) (hρ j)), h0⟩
  exact ⟨hmem, ⟨_, j, hmem, rfl⟩⟩

end Cloud

end DifferentialGeometry.Geometry.Collapse

end MoveTorusStageCloud

section MoveTorusStageSlot

open Set Function Metric Bundle DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Slot

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

theorem slot_zero_active
    {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V}
    {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} (C : StageChain P Kj Ξ Γ S eg c cw) {j : X}
    (hj : j ∈ P.circle.centres) :
    ∃ O, C.slot 0 = StageSlot.active O := by
  rcases h : C.slot 0 with O | hempty
  · exact ⟨O, rfl⟩
  · exfalso
    have : j ∈ gafStageCentres P 0 := hj
    rw [hempty] at this
    exact this

end Slot

end DifferentialGeometry.Geometry.Collapse

end MoveTorusStageSlot

section MoveChainCentreRecords

open Set Function Metric Bundle DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace StageChainWithAdjustmentBound

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}

theorem circle_centre_records (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) (hS : 0 < S 0)
    {j : X} (hj : j ∈ P.circle.centres) (h0 : cgpCircleCoord P.toLocalChartFamily j hj j = 0) :
    P.circle.cutoff j j = 1 ∧ j ∈ ball j (200 * ρ j) ∧
    ‖cgpCoord P.toLocalChartFamily P.zero (.inl ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩) j‖ < 5 ∧
    cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0) j ∈
      gafCloud P.toLocalChartFamily P.zero 0 ∧
    (∃ O, C.toChain.slot 0 = StageSlot.active O) ∧
    blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero (.inl ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩))
        ((C.toChain.slot 0).map (cgpProjMap P.toLocalChartFamily P.zero
          (gafStageTags P.toLocalChartFamily P.zero 0) j)) = ρ j ∧
    gafCircleMarker P.toLocalChartAtlas ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩
        (C.toChain.g₁ j) = ρ j ∧
    gafCircleMarker P.toLocalChartAtlas ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩
        (C.toChain.E j) = ρ j ∧
    markerLocalitySourceCutoff edgeTransition (fun i => ρ i.1)
        (gafCircleVector P.toLocalChartAtlas) (gafCircleMarker P.toLocalChartAtlas)
        (cgpGlobalMap P.toLocalChartFamily P.zero j) = 1 ∧
    Nonempty (StageBases C.toChain) ∧
    ∀ w ∈ C.toChain.circlePatch ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩,
      gafCircleMarker P.toLocalChartAtlas ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩ w = ρ j := by
  let i : P.toLocalChartFamily.circle.finite_centres.toFinset :=
    ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩
  have hρj := hρ j
  have hball : j ∈ ball j (200 * ρ j) := mem_ball_self (by positivity)
  have hη : ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) j‖ = 0 := by
    change ‖cgpCircleCoord P.toLocalChartFamily j hj j‖ = 0
    rw [h0, norm_zero]
  have hη5 : ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) j‖ < 5 := by
    rw [hη]
    norm_num
  have hη6 : ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) j‖ < 6 :=
    lt_trans hη5 (by norm_num)
  have hη7 : ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) j‖ ≤ 7 :=
    le_trans hη5.le (by norm_num)
  have hcore := gafCloud_zero_nonempty P.toLocalChartFamily P.zero hj (by
    rw [h0, norm_zero]
    norm_num)
  have hy : cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0) j ∈
      gafCloud P.toLocalChartFamily P.zero 0 := ⟨j, hcore.1, rfl⟩
  have h04 := (C.toStageChainWithPlanes.first i hball hη7).2
  have h05 := C.toStageChainWithPlanes.circle_marker_and_chart i
  have hmarkers := h05.2.2.2 j hball hη6
  have h30 := C.toChain.row_chain |>.1.2.2.1
  refine ⟨P.circle.plateau j hj j (mem_ball_self (by positivity)), hball, hη5,
    hy, slot_zero_active C.toChain hj, h04 _ (mem_ball_self (by
      have := hρ (C.toChain.sel 0 (cgpProjMap P.toLocalChartFamily P.zero
        (gafStageTags P.toLocalChartFamily P.zero 0) j))
      positivity)), hmarkers.1, hmarkers.2,
    h30 j ⟨i, hball, hη6⟩,
    ⟨C.toStageChainWithPlanes.bases⟩, h05.1⟩

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse

end MoveChainCentreRecords

end

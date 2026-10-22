import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusStageCloud
import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusStageSlot
import DifferentialGeometry.Geometry.Fibration.ActualStageChainBases
import DifferentialGeometry.Geometry.Fibration.ActualStageChainEGaf0405
import DifferentialGeometry.Geometry.Fibration.ActualStageChainEGaf05Circle
import DifferentialGeometry.Geometry.Fibration.ActualStageChainEJA
import DifferentialGeometry.Geometry.Fibration.ActualStageChainFc30

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace Gaf02ChainEJA

variable {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}

theorem circle_centre_records_OFC (C : Gaf02ChainEJA P Kj Ξ Γ S eg c cw cadj) (hS : 0 < S 0)
    {j : X} (hj : j ∈ P.circle.centres) (h0 : cgpCircleCoord P.toLocalChartFamily j hj j = 0) :
    P.circle.cutoff j j = 1 ∧ j ∈ ball j (200 * ρ j) ∧
    ‖cgpCoord P.toLocalChartFamily P.zero (.inl ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩) j‖ < 5 ∧
    cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0) j ∈
      gafCloud P.toLocalChartFamily P.zero 0 ∧
    (∃ O, C.toChain.slot 0 = Gaf02StageSlot.active O) ∧
    blockMarkerCLM (V := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero (.inl ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩))
        ((C.toChain.slot 0).map (cgpProjMap P.toLocalChartFamily P.zero
          (gafStageTags P.toLocalChartFamily P.zero 0) j)) = ρ j ∧
    gafCircleMarker P.toLocalChartPackets ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩
        (C.toChain.g₁ j) = ρ j ∧
    gafCircleMarker P.toLocalChartPackets ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩
        (C.toChain.E j) = ρ j ∧
    markerLocalitySourceCutoff lc87EdgeTransition (fun i => ρ i.1)
        (gafCircleVector P.toLocalChartPackets) (gafCircleMarker P.toLocalChartPackets)
        (cgpGlobalMap P.toLocalChartFamily P.zero j) = 1 ∧
    Nonempty (Gaf02Bases C.toChain C.rough) ∧
    ∀ w ∈ C.toChain.circlePatch_BAS ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩,
      gafCircleMarker P.toLocalChartPackets ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩ w = ρ j := by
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
  have hcore := gafCloud_zero_nonempty_FXC1 P.toLocalChartFamily P.zero hj (by
    rw [h0, norm_zero]
    norm_num)
  have hy : cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0) j ∈
      gafCloud P.toLocalChartFamily P.zero 0 := ⟨j, hcore.1, rfl⟩
  have h04 := (C.toGaf02ChainE.gaf04_first_G47 i hball hη7).2
  have h05 := C.toGaf02ChainE.gaf05_circle_GAFC i
  have hmarkers := h05.2.2.2 j hball hη6
  have h30 := C.toChain.fc30_row_chain_G47 |>.1.2.2.1
  refine ⟨P.circle.plateau j hj j (mem_ball_self (by positivity)), hball, hη5,
    hy, slot_zero_active_FXC1 C.toChain hj, h04 _ (mem_ball_self (by
      have := hρ (C.toChain.sel 0 (cgpProjMap P.toLocalChartFamily P.zero
        (gafStageTags P.toLocalChartFamily P.zero 0) j))
      positivity)), hmarkers.1, hmarkers.2,
    h30 j ⟨i, hball, hη6⟩,
    ⟨C.toGaf02ChainE.bases_BAS⟩, h05.1⟩

end Gaf02ChainEJA

end DifferentialGeometry.Geometry.Collapse

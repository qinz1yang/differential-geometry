import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusRegisterPacket
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainJA
import DifferentialGeometry.Geometry.Fibration.ActualStageChainEGaf07Circle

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

section Patch

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem Gaf02ChainE.circle_patch_centre_OFC (C : Gaf02ChainE P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset) :
    ∃ w ∈ C.toChain.finalBase_BAS 0, gafCircleVector P.toLocalChartPackets i w = 0 ∧
      gafCircleMarker P.toLocalChartPackets i w = ρ i.1 ∧
      (∃ w' ∈ C.toChain.circlePatch_BAS i, C.toChain.Θ_BAS 0 w' = w) ∧
      ∃ p : X, (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) = w := by
  have h05 := C.gaf05_circle_GAFC i
  have h0 : (0 : ℝ²) ∈ ball (0 : ℝ²) (11 / 2 * 1) := mem_ball_self (by norm_num)
  obtain ⟨w, hw, hw0⟩ := h05.2.2.1.surjOn h0
  have hρi := hρ i.1
  have hu : gafCircleVector P.toLocalChartPackets i w = 0 := by
    exact (smul_eq_zero.mp
      (show (ρ i.1)⁻¹ • gafCircleVector P.toLocalChartPackets i w = 0 from hw0)).resolve_left
        (inv_ne_zero hρi.ne')
  have hmem : w ∈ C.toChain.Θ_BAS 0 '' C.toChain.circlePatch_BAS i := by
    exact (congrArg (fun s => w ∈ s) (C.toChain.finalBase_inter_circle_BAS i)).mp hw
  obtain ⟨w', hw', hΘ⟩ := hmem
  exact ⟨w, hw.1, hu, h05.2.1 w hw, ⟨w', hw', hΘ⟩, C.gaf07_circle_onto_GAFC w hw.1⟩

end Patch

attribute [local instance] torMS_FXC1

attribute [local instance] LocalChartPackets.instMetricN LocalChartPackets.instChartedN
  LocalChartPackets.instMetricC

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  (R : ClosedRegisterV4 (earlyDataSharedV4 K) T)
  (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
  (hlc : T.lc18 ≤ threeSplittingExclusionThreshold.{0, 0}) {Kf : ℕ} {δ εr Λz : ℝ}
  (C : Gaf02ChainEJA (torRegPackets_OFC R hT hlc Kf δ εr Λz) K
    (fun j => (earlyDataSharedV4 K).Ξ j (R.stage.Γ j)) R.stage.Γ R.stage.Sig R.stage.e R.stage.c
    (stageCwAt_V4C R.stage) (registerCadj_RGC K))

theorem torRegChain_patch_OFC :
    type_of% (C.toGaf02ChainE.circle_patch_centre_OFC ⟨torRegOrigin_OFC R,
      (Set.Finite.mem_toFinset _).mpr (torRegPackets_origin_mem_OFC R hT hlc)⟩) :=
  C.toGaf02ChainE.circle_patch_centre_OFC _

end DifferentialGeometry.Geometry.Collapse

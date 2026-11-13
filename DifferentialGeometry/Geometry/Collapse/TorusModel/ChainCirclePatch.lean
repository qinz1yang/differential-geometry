module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusRegularChartFamily
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRegisterBound
public import DifferentialGeometry.Geometry.Fibration.StageChainCircleFibration

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function _root_.Metric Bundle DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Patch

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem StageChainWithPlanes.circle_patch_centre (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset) :
    ∃ w ∈ C.toChain.finalBase 0, gafCircleVector P.toLocalChartAtlas i w = 0 ∧
      gafCircleMarker P.toLocalChartAtlas i w = ρ i.1 ∧
      (∃ w' ∈ C.toChain.circlePatch i, C.toChain.laterTransport 0 w' = w) ∧
      ∃ p : X, (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) = w := by
  have h05 := C.circle_marker_and_chart i
  have h0 : (0 : ℝ²) ∈ ball (0 : ℝ²) (11 / 2 * 1) := mem_ball_self (by norm_num)
  obtain ⟨w, hw, hw0⟩ := h05.2.2.1.surjOn h0
  have hρi := hρ i.1
  have hu : gafCircleVector P.toLocalChartAtlas i w = 0 := by
    exact (smul_eq_zero.mp
      (show (ρ i.1)⁻¹ • gafCircleVector P.toLocalChartAtlas i w = 0 from hw0)).resolve_left
        (inv_ne_zero hρi.ne')
  have hmem : w ∈ C.toChain.laterTransport 0 '' C.toChain.circlePatch i := by
    exact (congrArg (fun s => w ∈ s) (C.toChain.finalBase_inter_circle i)).mp hw
  obtain ⟨w', hw', hΘ⟩ := hmem
  exact ⟨w, hw.1, hu, h05.2.1 w hw, ⟨w', hw', hΘ⟩, C.circle_onto w hw.1⟩

end Patch

attribute [local instance] DifferentialGeometry.FlatTorus.torusMetricSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  (R : ClosedStaticRegister (earlyDataShared K) T)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hlc : T.threeSplittingExclusionBound ≤ threeSplittingExclusionThreshold.{0, 0}) {Kf : ℕ} {δ εr Λz : ℝ}
  (C : StageChainWithAdjustmentBound (torusRegularChartFamily R hT hlc Kf δ εr Λz) K
    (fun j => (earlyDataShared K).Ξ j (R.stage.Γ j)) R.stage.Γ R.stage.Sig R.stage.e R.stage.c
    (stageCwAt R.stage) (registerCadj K))

theorem torRegChain_patch :
    type_of% (C.toStageChainWithPlanes.circle_patch_centre ⟨torRegOrigin R,
      (Set.Finite.mem_toFinset _).mpr (torusRegularChartFamily_origin_mem_circle R hT hlc)⟩) :=
  C.toStageChainWithPlanes.circle_patch_centre _

end DifferentialGeometry.Geometry.Collapse

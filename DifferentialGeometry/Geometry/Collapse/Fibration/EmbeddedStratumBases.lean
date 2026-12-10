module

public import DifferentialGeometry.Geometry.Collapse.ClosedCollapseValidity
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainBasesKernel
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainE
public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.InverseFunction

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

section

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

theorem StageChain.map_close_to_original
    {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V}
    {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} (C : StageChain P Kj Ξ Γ S eg c cw) {cadj : ℝ}
    (hc : c 2 < cadj) :
    C.E = C.Ψ₃ ∘ C.Ψ₂ ∘ C.Ψ₁ ∘ cgpGlobalMap P.toLocalChartFamily P.zero ∧
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
        C.E ∧
      (∀ p, ‖C.E p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ < cadj * ρ p) ∧
      ∃ Hd : ℝ, Hd < cadj ∧ ∀ p w, ‖mvfderiv 𝓘(ℝ, E3) C.E p w -
        mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤
          Hd * Real.sqrt (g.inner p w w) := by
  obtain ⟨Hd, hHd, hD⟩ := C.stage_derivative_lt.2.2
  exact ⟨rfl, C.stage_smooth.2.2, fun p => (C.stage_error_lt.2.2 p).trans_le
    (mul_le_mul_of_nonneg_right hc.le (hρ p).le), Hd, hHd.trans hc, hD⟩

theorem StageChainWithPlanes.adjusted
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    {cadj : ℝ} (hc : c 2 < cadj) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
        C.E ∧
      (∀ p, ‖C.E p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ < cadj * ρ p) ∧
      ∃ Hd : ℝ, Hd < cadj ∧ ∀ p w, ‖mvfderiv 𝓘(ℝ, E3) C.E p w -
        mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤
          Hd * Real.sqrt (g.inner p w w) :=
  (C.toChain.map_close_to_original hc).2

end

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace StageBases

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
  {C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw} {R : RoughStratumCharts P Ξ S eg cw}

theorem exists_plateau_preimage (B : StageBases C) (st : Fin 3)
    {w : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hw : w ∈ C.markedBase st) :
    ∃ p, p ∈ gafStagePlateau P.toLocalChartAtlas st ∧ C.stageMap st p = w := by
  rcases (by decide : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2) st with rfl | rfl | rfl
  · have hm : w ∈ ⋃ j, C.circlePatch j := hw
    exact (mem_iUnion.mp hm).elim fun j hj =>
      (B.circle.spec.exhaust j w hj).elim fun p hp => ⟨p, ⟨j, hp.1⟩, hp.2⟩
  · have hm : w ∈ ⋃ j, C.edgePatch j := hw
    exact (mem_iUnion.mp hm).elim fun j hj =>
      (B.edge.spec.exhaust j w hj).elim fun p hp => ⟨p, ⟨j, hp.1⟩, hp.2⟩
  · have hm : w ∈ ⋃ j, C.slimPatch j := hw
    exact (mem_iUnion.mp hm).elim fun j hj =>
      (B.slim.spec.exhaust j w hj).elim fun p hp => ⟨p, ⟨j, hp.1⟩, hp.2⟩

theorem finalBase_subset_stageQ (B : StageBases C) (st : Fin 3) :
    C.finalBase st ⊆ (gafStageQ P.toLocalChartFamily P.zero st : Set
      (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨p, -, rfl⟩ := B.exists_plateau_preimage st hw
  rw [← C.factor st p]
  exact Submodule.starProjection_apply_mem _ _

theorem circlePatch_smoothCoveringBall (B : StageBases C)
    (j : P.toLocalChartFamily.circle.finite_centres.toFinset) :
    (((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) '' C.circlePatch j =
        ball (0 : ℝ²) (11 / 2 * 1) ∧
      (∀ K ⊆ ball (0 : ℝ²) (11 / 2 * 1), IsCompact K → IsCompact (C.circlePatch j ∩
        ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) ⁻¹' K)) ∧
      ContDiffOn ℝ ∞ (B.circle.chart j) (ball (0 : ℝ²) (11 / 2 * 1)) ∧
      InvOn (B.circle.chart j) ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j)
        (C.circlePatch j) (ball (0 : ℝ²) (11 / 2 * 1))) ∧
    ∀ y ∈ ball (0 : ℝ²) (11 / 2 * 1), ∃! w, w ∈ C.circlePatch j ∧
      ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) w = y :=
  DifferentialGeometry.Topology.Manifold.smoothPatch_of_bijOn_ball _ _ _ _ _ (B.circle.spec.patch j).1 (B.circle.spec.patch j).2.1
    (B.circle.spec.patch j).2.2.1 (B.circle.spec.proper j)

theorem edgePatch_smoothCoveringBall (B : StageBases C) (j : P.edge.finite_centres.toFinset) :
    (((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) ''
        C.edgePatch j = ball (0 : ℝ) (11 / 2 * Δ) ∧
      (∀ K ⊆ ball (0 : ℝ) (11 / 2 * Δ), IsCompact K → IsCompact (C.edgePatch j ∩
        ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) ⁻¹' K)) ∧
      ContDiffOn ℝ ∞ (B.edge.chart j) (ball (0 : ℝ) (11 / 2 * Δ)) ∧
      InvOn (B.edge.chart j)
        ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
        (C.edgePatch j) (ball (0 : ℝ) (11 / 2 * Δ))) ∧
    ∀ y ∈ ball (0 : ℝ) (11 / 2 * Δ), ∃! w, w ∈ C.edgePatch j ∧
      ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) w = y :=
  DifferentialGeometry.Topology.Manifold.smoothPatch_of_bijOn_ball _ _ _ _ _ (B.edge.spec.patch j).1 (B.edge.spec.patch j).2.1
    (B.edge.spec.patch j).2.2.1 (B.edge.spec.proper j)

theorem slimPatch_smoothCoveringBall (B : StageBases C) (j : P.slim.finite_centres.toFinset) :
    (((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) ''
        C.slimPatch j = ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)) ∧
      (∀ K ⊆ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)), IsCompact K → IsCompact (C.slimPatch j ∩
        ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) ⁻¹' K)) ∧
      ContDiffOn ℝ ∞ (B.slim.chart j) (ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ))) ∧
      InvOn (B.slim.chart j)
        ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (C.slimPatch j) (ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)))) ∧
    ∀ y ∈ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)), ∃! w, w ∈ C.slimPatch j ∧
      ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) w = y :=
  DifferentialGeometry.Topology.Manifold.smoothPatch_of_bijOn_ball _ _ _ _ _ (B.slim.spec.patch j).1 (B.slim.spec.patch j).2.1
    (B.slim.spec.patch j).2.2.1 (B.slim.spec.proper j)

theorem stageQ_eq_iff_stageMap_eq (B : StageBases C) {st : Fin 3} {p p' : X}
    (hp : p ∈ gafStageDomain5 P.toLocalChartAtlas st)
    (hp' : p' ∈ gafStageDomain5 P.toLocalChartAtlas st) :
    (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) =
        (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p') ↔
      C.stageMap st p = C.stageMap st p' := by
  rw [B.later.projection_eq_laterTransport st p, B.later.projection_eq_laterTransport st p']
  exact ⟨fun h => B.later.later_injOn st (C.stageMap_mem_markedBase st hp)
    (C.stageMap_mem_markedBase st hp') h, fun h => by rw [h]⟩

theorem bases_embedded (B : StageBases C) :
    (∀ st, C.finalBase st ⊆ (gafStageQ P.toLocalChartFamily P.zero st : Set
      (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))) ∧
    (∀ st, C.finalBase st = C.laterTransport st '' C.markedBase st) ∧
    (∀ j : P.toLocalChartFamily.circle.finite_centres.toFinset, C.circlePatch j =
      {w | w ∈ (C.slot 0).zeroSet ∧ 9 / 10 * ρ j.1 < gafCircleMarker P.toLocalChartAtlas j w ∧
        ‖gafCircleVector P.toLocalChartAtlas j w‖ < 11 / 2 * 1 * ρ j.1}) ∧
    (∀ j : P.edge.finite_centres.toFinset, C.edgePatch j =
      {w | w ∈ (C.slot 1).zeroSet ∧
        9 / 10 * ρ j.1 < gafEdgeMarker P.toLocalChartFamily P.zero j w ∧
        ‖(axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) w‖ <
          11 / 2 * Δ * ρ j.1}) ∧
    (∀ j : P.slim.finite_centres.toFinset, C.slimPatch j =
      {w | w ∈ (C.slot 2).zeroSet ∧
        9 / 10 * ρ j.1 < gafSlimMarker P.toLocalChartFamily P.zero j w ∧
        ‖(axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) w‖ <
          11 / 2 * (10 ^ 5 * Δ) * ρ j.1}) ∧
    (∀ j : P.toLocalChartFamily.circle.finite_centres.toFinset,
      type_of% (B.circle.spec.base_chart j)) ∧
    (∀ j : P.edge.finite_centres.toFinset, type_of% (B.edge.spec.base_chart j)) ∧
    (∀ j : P.slim.finite_centres.toFinset, type_of% (B.slim.spec.base_chart j)) ∧
    type_of% B.circle.spec.cover ∧ type_of% B.edge.spec.cover ∧ type_of% B.slim.spec.cover := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact B.finalBase_subset_stageQ
  · intro st
    rfl
  · intro j
    rfl
  · intro j
    rfl
  · intro j
    rfl
  · exact fun j => B.circle.spec.base_chart j
  · exact fun j => B.edge.spec.base_chart j
  · exact fun j => B.slim.spec.base_chart j
  · exact B.circle.spec.cover
  · exact B.edge.spec.cover
  · exact B.slim.spec.cover

theorem bases_manifolds (B : StageBases C) :
    type_of% B.toSmoothStageBasis.circle_isManifold ∧
      type_of% B.toSmoothStageBasis.edge_isManifold ∧
      type_of% B.toSmoothStageBasis.slim_isManifold :=
  ⟨B.toSmoothStageBasis.circle_isManifold, B.toSmoothStageBasis.edge_isManifold,
    B.toSmoothStageBasis.slim_isManifold⟩

theorem submersions (B : StageBases C) :
    (∀ st, IsOpen (gafStageDomain5 P.toLocalChartAtlas st)) ∧
    gafStageDomain5 P.toLocalChartAtlas 0 =
      {p | ∃ j : P.toLocalChartFamily.circle.finite_centres.toFinset,
        p ∈ ball j.1 (200 * ρ j.1) ∧ ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ < 5} ∧
    gafStageDomain5 P.toLocalChartAtlas 1 =
      {p | ∃ j : P.edge.finite_centres.toFinset, p ∈ ball j.1 (100 * Δ * ρ j.1) ∧
        |P.edge.coord j.1 p| < 5 * Δ ∧ cgpHeight P.toLocalChartFamily p < 5 * Δ} ∧
    gafStageDomain5 P.toLocalChartAtlas 2 =
      {p | ∃ j : P.slim.finite_centres.toFinset, p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
        |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| <
          5 * (10 ^ 5 * Δ)} ∧
    (∀ st, MapsTo (fun p => (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p))
      (gafStageDomain5 P.toLocalChartAtlas st) (C.finalBase st)) ∧
    type_of% B.circle.spec.submersion ∧ type_of% B.edge.spec.submersion ∧
    type_of% B.slim.spec.submersion :=
  ⟨fun st => isOpen_gafStageDomain5 P.toLocalChartAtlas st, rfl, rfl, rfl,
    B.later.mapsTo_base, B.circle.spec.submersion, B.edge.spec.submersion,
    B.slim.spec.submersion⟩

theorem stagePatchCoverings (B : StageBases C) :
    (∀ j : P.toLocalChartFamily.circle.finite_centres.toFinset, type_of% (B.circlePatch_smoothCoveringBall j)) ∧
    (∀ j : P.edge.finite_centres.toFinset, type_of% (B.edgePatch_smoothCoveringBall j)) ∧
    (∀ j : P.slim.finite_centres.toFinset, type_of% (B.slimPatch_smoothCoveringBall j)) ∧
    (∀ (st : Fin 3) (w : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
      w ∈ C.markedBase st → ∃ p, p ∈ gafStagePlateau P.toLocalChartAtlas st ∧
        C.stageMap st p = w) ∧
    (∀ (st : Fin 3) (p p' : X), p ∈ gafStageDomain5 P.toLocalChartAtlas st →
      p' ∈ gafStageDomain5 P.toLocalChartAtlas st →
      ((gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) =
        (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p') ↔
          C.stageMap st p = C.stageMap st p')) ∧
    (∀ st, InjOn (C.laterTransport st) (C.markedBase st)) :=
  ⟨fun j => B.circlePatch_smoothCoveringBall j, fun j => B.edgePatch_smoothCoveringBall j, fun j => B.slimPatch_smoothCoveringBall j,
    fun st _ hw => B.exists_plateau_preimage st hw,
    fun _ _ _ hp hp' => B.stageQ_eq_iff_stageMap_eq hp hp', B.later.later_injOn⟩

theorem embedded_bases_row (B : StageBases C) {cadj : ℝ} (hc : c 2 < cadj) :
    type_of% (C.map_close_to_original hc) ∧ type_of% B.bases_embedded ∧
      type_of% B.bases_manifolds ∧ type_of% B.submersions ∧
      type_of% B.stagePatchCoverings ∧
      type_of% (fun (st : Fin 3) (p : X) (hp : p ∈ C.carrier st) => B.ker_eq st hp) :=
  ⟨C.map_close_to_original hc, B.bases_embedded, B.bases_manifolds,
    B.submersions, B.stagePatchCoverings, fun st p hp => B.ker_eq st (p := p) hp⟩

end StageBases

namespace StageChain

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem row (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) {cadj : ℝ} (hc : c 2 < cadj) :
    type_of% ((C.bases R).embedded_bases_row hc) :=
  (C.bases R).embedded_bases_row hc

end StageChain

end DifferentialGeometry.Geometry.Collapse

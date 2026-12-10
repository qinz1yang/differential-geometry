module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainSmoothBases
public import DifferentialGeometry.Analysis.Calculus.Manifold.ChainRule
public import DifferentialGeometry.Topology.Manifold.LinearChartAtlas
public import DifferentialGeometry.Topology.Manifold.LinearChartMaps
public import DifferentialGeometry.Topology.Manifold.Submersion

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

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

open scoped Classical in
def finalCorestrict (B : StageBases C) (st : Fin 3) (y₀ : ↥(C.finalBase st)) :
    X → ↥(C.finalBase st) := fun p =>
  if h : p ∈ gafStageDomain5 P.toLocalChartAtlas st then
    ⟨(gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p), B.later.mapsTo_base st h⟩
  else y₀

theorem finalCorestrict_val (B : StageBases C) (st : Fin 3) (y₀ : ↥(C.finalBase st))
    {p : X} (hp : p ∈ gafStageDomain5 P.toLocalChartAtlas st) :
    (B.finalCorestrict st y₀ p :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) =
      (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) := by
  simp [finalCorestrict, hp]

theorem finalCorestrict_eventuallyEq (B : StageBases C) (st : Fin 3)
    (y₀ : ↥(C.finalBase st)) {p : X}
    (hp : p ∈ gafStageDomain5 P.toLocalChartAtlas st) :
    (fun q => (B.finalCorestrict st y₀ q : DifferentialGeometry.Geometry.Metric.BlockSpace
      (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) =ᶠ[𝓝 p]
      fun q => (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E q) :=
  Filter.eventually_of_mem ((isOpen_gafStageDomain5 P.toLocalChartAtlas st).mem_nhds hp)
    fun _ hq => B.finalCorestrict_val st y₀ hq

theorem finalCorestrict_cont (B : StageBases C) (st : Fin 3) (y₀ : ↥(C.finalBase st))
    {p : X} (hp : p ∈ gafStageDomain5 P.toLocalChartAtlas st) :
    ContinuousAt (B.finalCorestrict st y₀) p ∧
      ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
        (fun q => (B.finalCorestrict st y₀ q : DifferentialGeometry.Geometry.Metric.BlockSpace
          (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) p := by
  have hv := ((B.later.contMDiff_projection st).contMDiffAt (x := p)).congr_of_eventuallyEq
    (B.finalCorestrict_eventuallyEq st y₀ hp)
  refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hv.continuousAt, hv⟩

theorem submersion_manifold_circle (B : StageBases C) (y₀ : ↥(C.finalBase 0))
    {p : X} (hp : p ∈ gafStageDomain5 P.toLocalChartAtlas 0) :
    let _ := B.toSmoothStageBasis.circleChartedSpace
    ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) ∞ (B.finalCorestrict 0 y₀) p ∧
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (B.finalCorestrict 0 y₀) p) := by
  intro _
  have hF : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) ∞ (B.finalCorestrict 0 y₀) p :=
    DifferentialGeometry.Topology.Manifold.contMDiffAt_of_linear_charts (fun y => ⟨_, fun z => linearChartedSpace_chartAt_apply _ _ _ _ _ _ _ _ _ _ y z⟩)
      (B.finalCorestrict_cont 0 y₀ hp).1 (B.finalCorestrict_cont 0 y₀ hp).2
  refine ⟨hF, ?_⟩
  have hp' : ∃ j : P.toLocalChartFamily.circle.finite_centres.toFinset,
      p ∈ ball j.1 (200 * ρ j.1) ∧ ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ < 5 := hp
  refine hp'.elim fun j hj => ?_
  have hsub := (B.circle.spec.submersion j hj.1 hj.2).2
  obtain ⟨-, hval, hinj⟩ := B.toSmoothStageBasis.circle_isManifold
  refine surjective_mfderiv_of_immersion (B.finalCorestrict 0 y₀)
    (Subtype.val : ↥(C.finalBase 0) → _) ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j)
    (hF.mdifferentiableAt (by simp)) ((hval _).mdifferentiableAt (by simp)) (hinj _) rfl ?_
  refine DifferentialGeometry.Analysis.surjective_mfderiv_congr_eventually ?_ hsub
  filter_upwards [B.finalCorestrict_eventuallyEq 0 y₀ hp] with q hq
  change ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j)
    (B.finalCorestrict 0 y₀ q).1 = _
  rw [hq]

theorem submersion_manifold_edge (B : StageBases C) (y₀ : ↥(C.finalBase 1))
    {p : X} (hp : p ∈ gafStageDomain5 P.toLocalChartAtlas 1) :
    let _ := B.toSmoothStageBasis.edgeChartedSpace
    ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (B.finalCorestrict 1 y₀) p ∧
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (B.finalCorestrict 1 y₀) p) := by
  intro _
  have hF : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (B.finalCorestrict 1 y₀) p :=
    DifferentialGeometry.Topology.Manifold.contMDiffAt_of_linear_charts (fun y => ⟨_, fun z => linearChartedSpace_chartAt_apply _ _ _ _ _ _ _ _ _ _ y z⟩)
      (B.finalCorestrict_cont 1 y₀ hp).1 (B.finalCorestrict_cont 1 y₀ hp).2
  refine ⟨hF, ?_⟩
  have hp' : ∃ j : P.edge.finite_centres.toFinset, p ∈ ball j.1 (100 * Δ * ρ j.1) ∧
      |P.edge.coord j.1 p| < 5 * Δ ∧ cgpHeight P.toLocalChartFamily p < 5 * Δ := hp
  refine hp'.elim fun j hj => ?_
  have hsub := (B.edge.spec.submersion j hj.1 hj.2.1 hj.2.2).2
  obtain ⟨-, hval, hinj⟩ := B.toSmoothStageBasis.edge_isManifold
  refine surjective_mfderiv_of_immersion (B.finalCorestrict 1 y₀)
    (Subtype.val : ↥(C.finalBase 1) → _)
    ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
    (hF.mdifferentiableAt (by simp)) ((hval _).mdifferentiableAt (by simp)) (hinj _) rfl ?_
  refine DifferentialGeometry.Analysis.surjective_mfderiv_congr_eventually ?_ hsub
  filter_upwards [B.finalCorestrict_eventuallyEq 1 y₀ hp] with q hq
  change ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
    (B.finalCorestrict 1 y₀ q).1 = _
  rw [hq]

theorem submersion_manifold_slim (B : StageBases C) (y₀ : ↥(C.finalBase 2))
    {p : X} (hp : p ∈ gafStageDomain5 P.toLocalChartAtlas 2) :
    let _ := B.toSmoothStageBasis.slimChartedSpace
    ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (B.finalCorestrict 2 y₀) p ∧
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (B.finalCorestrict 2 y₀) p) := by
  intro _
  have hF : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (B.finalCorestrict 2 y₀) p :=
    DifferentialGeometry.Topology.Manifold.contMDiffAt_of_linear_charts (fun y => ⟨_, fun z => linearChartedSpace_chartAt_apply _ _ _ _ _ _ _ _ _ _ y z⟩)
      (B.finalCorestrict_cont 2 y₀ hp).1 (B.finalCorestrict_cont 2 y₀ hp).2
  refine ⟨hF, ?_⟩
  have hp' : ∃ j : P.slim.finite_centres.toFinset, p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
      |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| <
        5 * (10 ^ 5 * Δ) := hp
  refine hp'.elim fun j hj => ?_
  have hsub := (B.slim.spec.submersion j hj.1 hj.2).2
  obtain ⟨-, hval, hinj⟩ := B.toSmoothStageBasis.slim_isManifold
  refine surjective_mfderiv_of_immersion (B.finalCorestrict 2 y₀)
    (Subtype.val : ↥(C.finalBase 2) → _)
    ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
    (hF.mdifferentiableAt (by simp)) ((hval _).mdifferentiableAt (by simp)) (hinj _) rfl ?_
  refine DifferentialGeometry.Analysis.surjective_mfderiv_congr_eventually ?_ hsub
  filter_upwards [B.finalCorestrict_eventuallyEq 2 y₀ hp] with q hq
  change ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
    (B.finalCorestrict 2 y₀ q).1 = _
  rw [hq]

end StageBases

namespace SmoothStageBasis

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
  {C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw}

theorem edge_later_embedding (A : SmoothStageBasis C) (j : P.edge.finite_centres.toFinset)
    {w : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hw : w ∈ C.edgePatch j) :
    C.laterTransport 1 w = (C.laterTransport 1 ∘ A.edgeChart j) (((ρ j.1)⁻¹ • axisCoordCLM.comp
        (gafEdgeVector P.toLocalChartFamily P.zero j)) w) ∧
      C.laterTransport 1 w ∈ C.finalBase 1 ∩ markedCondition
        (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
        (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ ∧
      A.edgeChart j (((ρ j.1)⁻¹ • axisCoordCLM.comp
        (gafEdgeVector P.toLocalChartFamily P.zero j)) (C.laterTransport 1 w)) = w := by
  obtain ⟨hb, hcw⟩ := A.charts.edge_patch j w hw
  have hpar := A.charts.edge_param j _ hb
  rw [hcw] at hpar
  refine ⟨by rw [Function.comp_apply, hcw], hpar.1, ?_⟩
  rw [hpar.2, hcw]

theorem slim_later_embedding (A : SmoothStageBasis C) (j : P.slim.finite_centres.toFinset)
    {w : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hw : w ∈ C.slimPatch j) :
    C.laterTransport 2 w = (C.laterTransport 2 ∘ A.slimChart j) (((ρ j.1)⁻¹ • axisCoordCLM.comp
        (gafSlimVector P.toLocalChartFamily P.zero j)) w) ∧
      C.laterTransport 2 w ∈ C.finalBase 2 ∩ markedCondition
        (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ) ∧
      A.slimChart j (((ρ j.1)⁻¹ • axisCoordCLM.comp
        (gafSlimVector P.toLocalChartFamily P.zero j)) (C.laterTransport 2 w)) = w := by
  obtain ⟨hb, hcw⟩ := A.charts.slim_patch j w hw
  have hpar := A.charts.slim_param j _ hb
  rw [hcw] at hpar
  refine ⟨by rw [Function.comp_apply, hcw], hpar.1, ?_⟩
  rw [hpar.2, hcw]

end SmoothStageBasis

end DifferentialGeometry.Geometry.Collapse

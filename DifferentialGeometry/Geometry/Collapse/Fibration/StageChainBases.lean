module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainE
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainSubmersion
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainBases.Defs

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

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace StageChain

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem markedBase_subset_zeroSet (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (st : Fin 3) : C.markedBase st ⊆ (C.slot st).zeroSet := by
  fin_cases st
  · exact iUnion_subset fun _ _ hw => hw.1
  · exact iUnion_subset fun _ _ hw => hw.1
  · exact iUnion_subset fun _ _ hw => hw.1

theorem contMDiff (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (st : Fin 3) : ContMDiff 𝓘(ℝ, E3)
      𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
      (fun p => (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p)) :=
  ((gafStageQ P.toLocalChartFamily P.zero st).starProjection).contMDiff.comp C.stage_smooth.2.2

theorem theta_contDiffAt_markedBase (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (st : Fin 3) :
    ∀ w ∈ C.markedBase st, ContDiffAt ℝ ∞ (C.laterTransport st) w := by
  fin_cases st
  · intro w hw
    exact (mem_iUnion.mp hw).elim fun j hj => C.theta_contDiffAt_circlePatch R j w hj
  · intro w hw
    exact (mem_iUnion.mp hw).elim fun j hj => C.theta_contDiffAt_edgePatch R j w hj
  · intro _ _
    exact contDiffAt_id

theorem circleBasesSpec (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) :
    CircleBasesSpec C (fun j => Classical.choose (C.circle_chart_one_sheet R j).2.2) where
  patch j := by
    have h := C.circle_chart_one_sheet R j
    have hc := Classical.choose_spec h.2.2
    exact ⟨h.1, hc.1, hc.2.1, hc.2.2.1⟩
  exhaust j := (C.circle_chart_one_sheet R j).2.1
  proper j := (C.circle_chart_one_sheet R j).2.2.elim fun _ h => h.2.2.2
  base_chart j := by
    have h := C.circle_chart_one_sheet R j
    have hc := Classical.choose_spec h.2.2
    exact embedded_piece_of_chart (C.slot 0).zeroSet _ _ (ρ j.1) 1
      (C.laterTransport 0) _ (C.finalBase 0) hc.1 h.1 hc.2.1 hc.2.2.1
      (C.theta_contDiffAt_circlePatch R j) (fun w _ => (C.theta_retains_circle j w).1)
      (C.finalBase_inter_circle j)
  cover := C.finalBase_circle_cover
  stage_submersion j _ hp hη := C.stage_submersion_circle R j hp hη
  submersion j _ hp hη := C.submersion_circle R j hp hη

def circleBases (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) : CircleBases C :=
  ⟨fun j => Classical.choose (C.circle_chart_one_sheet R j).2.2, C.circleBasesSpec R⟩

theorem edgeBasesSpec (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) :
    EdgeBasesSpec C (fun j => Classical.choose (C.edge_chart_one_sheet R j).2.2) where
  patch j := by
    have h := C.edge_chart_one_sheet R j
    have hc := Classical.choose_spec h.2.2
    exact ⟨h.1, hc.1, hc.2.1, hc.2.2.1⟩
  exhaust j := (C.edge_chart_one_sheet R j).2.1
  proper j := (C.edge_chart_one_sheet R j).2.2.elim fun _ h => h.2.2.2
  base_chart j := by
    have h := C.edge_chart_one_sheet R j
    have hc := Classical.choose_spec h.2.2
    exact embedded_piece_of_chart (C.slot 1).zeroSet _ _ (ρ j.1) Δ
      (C.laterTransport 1) _ (C.finalBase 1) hc.1 h.1 hc.2.1 hc.2.2.1
      (C.theta_contDiffAt_edgePatch R j) (fun w _ => (C.theta_retains_edgeAxis j w).1)
      (C.finalBase_inter_edge j)
  cover := C.finalBase_edge_cover
  stage_submersion j _ hp hη ht := C.stage_submersion_edge R j hp hη ht
  submersion j _ hp hη ht := C.submersion_edge R j hp hη ht

def edgeBases (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) : EdgeBases C :=
  ⟨fun j => Classical.choose (C.edge_chart_one_sheet R j).2.2, C.edgeBasesSpec R⟩

theorem slimBasesSpec (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) :
    SlimBasesSpec C (fun j => Classical.choose (C.slim_chart_one_sheet R j).2.2) where
  patch j := by
    have h := C.slim_chart_one_sheet R j
    have hc := Classical.choose_spec h.2.2
    exact ⟨h.1, hc.1, hc.2.1, hc.2.2.1⟩
  exhaust j := (C.slim_chart_one_sheet R j).2.1
  proper j := (C.slim_chart_one_sheet R j).2.2.elim fun _ h => h.2.2.2
  base_chart j := by
    have h := C.slim_chart_one_sheet R j
    have hc := Classical.choose_spec h.2.2
    exact embedded_piece_of_chart (C.slot 2).zeroSet _ _ (ρ j.1) (10 ^ 5 * Δ)
      (C.laterTransport 2) _ (C.finalBase 2) hc.1 h.1 hc.2.1 hc.2.2.1
      (fun _ _ => contDiffAt_id) (fun _ _ => rfl)
      (C.finalBase_inter_slim j)
  cover := C.finalBase_slim_cover
  stage_submersion j _ hp hη := C.stage_submersion_slim R j hp hη
  submersion j _ hp hη := C.submersion_slim R j hp hη

def slimBases (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) : SlimBases C :=
  ⟨fun j => Classical.choose (C.slim_chart_one_sheet R j).2.2, C.slimBasesSpec R⟩

theorem laterBases (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) : LaterStageBases C where
  native_scope := C.markedBase_subset_zeroSet
  projection_eq_laterTransport := C.factor
  later_last := C.theta_two_eq_id
  later_injOn := C.theta_injOn R
  later_contDiffAt := C.theta_contDiffAt_markedBase R
  contMDiff_projection := C.contMDiff
  mapsTo_base st _ hp := C.mem_finalBase R st hp
  rf st _ hw₀ := C.restricted_fiber_eq_stage_fiber R st hw₀

def bases (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) : StageBases C where
  circle := C.circleBases R
  edge := C.edgeBases R
  slim := C.slimBases R
  later := C.laterBases R

end StageChain

namespace StageChainWithPlanes

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

def bases (Ĉ : StageChainWithPlanes P Kj Ξ Γ S eg c cw) : StageBases Ĉ.toChain :=
  Ĉ.toChain.bases Ĉ.rough

end StageChainWithPlanes

end DifferentialGeometry.Geometry.Collapse

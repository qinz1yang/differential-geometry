module

public import DifferentialGeometry.Geometry.Fibration.StageChainCentresEmpty
public import DifferentialGeometry.Geometry.Fibration.StageChainInhabitant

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

namespace StageChain

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
  {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem E_eq_globalMap_of_centres_empty (C : StageChain P Kj Ξ Γ S eg c cw)
    (h : ∀ st, gafStageCentres P st = ∅) : C.E = cgpGlobalMap P.toLocalChartFamily P.zero := by
  have h0 := C.stageOut_eq_stageIn_of_centres_empty (h 0)
  have h1 := C.stageOut_eq_stageIn_of_centres_empty (h 1)
  have h2 := C.stageOut_eq_stageIn_of_centres_empty (h 2)
  change C.g₁ = cgpGlobalMap P.toLocalChartFamily P.zero at h0
  change C.g₂ = C.g₁ at h1
  change C.E = C.g₂ at h2
  rw [h2, h1, h0]

end StageChain

attribute [local instance] dihedralTinyMetricSpace

theorem dihedralTiny_active_empty_stages (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (C : StageChain dihedralTinyStdBase Kj Ξ Γ S eg c cw),
      (∀ st, ∃ O, C.slot st = StageSlot.active O) ∧
      (∀ st, C.stageOut st = C.stageIn st) ∧
      (∀ st, (C.slot st).zeroSet = ∅) ∧
      (∀ st, C.markedBase st = ∅) ∧ (∀ st, C.finalBase st = ∅) ∧
      (∀ st, gafStagePlateau dihedralTinyStdBase st = ∅) ∧
      (∀ st, gafStageDomain5 dihedralTinyStdBase st = ∅) ∧
      C.E = cgpGlobalMap dihedralTinyStdBase.toLocalChartFamily
        dihedralTinyStdBase.zero := by
  obtain ⟨Ξ, Γ, S, eg, c, cw, C, hact, -, -⟩ := exists_active_chain Kj
  exact ⟨Ξ, Γ, S, eg, c, cw, C, hact,
    fun st => C.stageOut_eq_stageIn_of_centres_empty (dihedralTinyStd_stageCentres st),
    fun st => C.zeroSet_eq_empty_of_centres_empty (dihedralTinyStd_stageCentres st),
    fun st => C.markedBase_eq_empty_of_centres_empty (dihedralTinyStd_stageCentres st),
    fun st => C.finalBase_eq_empty_of_centres_empty (dihedralTinyStd_stageCentres st),
    fun st => StageChain.plateau_eq_empty_of_inactive (dihedralTinyStd_stageCentres st),
    fun st => domain5_eq_empty_of_centres_empty _ (dihedralTinyStd_stageCentres st),
    C.E_eq_globalMap_of_centres_empty dihedralTinyStd_stageCentres⟩

end DifferentialGeometry.Geometry.Collapse

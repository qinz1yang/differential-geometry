module

public import DifferentialGeometry.Geometry.Fibration.StageChainSubmersionInputs
public import DifferentialGeometry.Analysis.LinearAlgebra.Rank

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

theorem surjective_of_rank_le_id :
    Surjective ((LinearMap.id : ℝ² →ₗ[ℝ] ℝ²) ∘ₗ (LinearMap.id : ℝ² →ₗ[ℝ] ℝ²) ∘ₗ
      (LinearMap.id : ℝ² →ₗ[ℝ] ℝ²)) := by
  refine DifferentialGeometry.Analysis.surjective_of_rank_le LinearMap.id LinearMap.id ⊤ le_top LinearMap.id
    (fun a _ b _ h => h) (finrank_top ℝ ℝ²) ?_
  rw [LinearMap.id_comp, LinearMap.range_id, finrank_top]

theorem StageOutput.ambient_injOn_tangent {H E : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k K : ℕ} {ε cw : ℝ} {Sc T : Set H} {r : H → ℝ} {P : H → Submodule ℝ H}
    (O : CloudManifold k K ε cw Sc T r P) (x : Sc) {z : H} (hz : z ∈ ball (x : H) (r x))
    (u : H →L[ℝ] E) (hu : ‖u‖ ≤ 1) {m : ℝ} (hm : ∀ v ∈ P x, m * ‖v‖ ≤ ‖u v‖) (hεm : ε / 3 < m) :
    ∃ Tm : Submodule ℝ H, LinearMap.range (fderiv ℝ O.ambient z : H →ₗ[ℝ] H) ≤ Tm ∧
      Module.finrank ℝ Tm = Module.finrank ℝ (P x) ∧ Set.InjOn u Tm := by
  obtain ⟨Tm, hle, hdim, hcf⟩ :=
    Collapse.StageOutput.ambient_tangent_coframe O x hz u hu hm hεm
  refine ⟨Tm, hle, hdim, fun a ha b hb hab => ?_⟩
  have hε := O.eps_pos
  have h := hcf (a - b) (Tm.sub_mem ha hb)
  rw [map_sub, hab, sub_self, norm_zero, mul_zero] at h
  have hpos : 0 < m - ε / 3 := by linarith
  have h0 : ‖a - b‖ ≤ 0 := by
    by_contra hneg
    have := mul_pos hpos (lt_of_not_ge hneg)
    linarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

namespace StageChain

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem stageMap_mfderiv_eq (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    {st : Fin 3}
    {O : CloudManifold (gafStageDim st) Kj (Ξ st) (cw st) (gafCloud P.toLocalChartFamily P.zero st)
      (gafCloudEnlarged P.toLocalChartFamily P.zero st) (fun x => S st * ρ (C.sel st x))
      (C.plane st)}
    (hO : C.slot st = .active O) {p : X} (hp : p ∈ gafStagePlateau P.toLocalChartAtlas st) :
    mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
        (C.stageMap st) p =
      mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
        (fun q => (gafStageQ P.toLocalChartFamily P.zero st).starProjection
          (O.ambient ((gafStageQ P.toLocalChartFamily P.zero st).starProjection
            (C.stageIn st q)))) p :=
  (C.stageMap_eventuallyEq hO hp).mfderiv_eq

end StageChain

end DifferentialGeometry.Geometry.Collapse

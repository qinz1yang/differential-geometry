module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
public import DifferentialGeometry.Geometry.Fibration.StageChainEZeroBlock
public import DifferentialGeometry.Geometry.Fibration.StageChainPlateau

@[expose] public section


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

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

section C14

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz}

theorem segment_apply_mem {κ : Type} (t : κ) {x y z : BlockSpace (fun _ : κ => ℝ²)}
    (hz : z ∈ segment ℝ x y) : z t ∈ segment ℝ (x t) (y t) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  exact ⟨a, b, ha, hb, hab, rfl⟩

theorem StageChainWithPlanes.delta_lt (Ĉ : StageChainWithPlanes P Kj Ξ Γ S eg c cw) :
    200 * c 2 / T < 1 / 1000 := by
  have hstd := by
    cases Ĉ.toChain with
    | mk h _ _ _ _ _ _ _ _ => exact h
  have hnumbers := by
    cases Ĉ.toChain with
    | mk _ h _ _ _ _ _ _ _ => exact h
  obtain ⟨-, hΔ, -, -, -, -, -, hT, -⟩ := hstd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hc2, -⟩ := hnumbers
  have hT0 : 0 < T := by nlinarith
  rw [div_lt_iff₀ hT0]
  nlinarith

theorem StageChainWithPlanes.zeroBlock_eq_zero_on_stages_and_segment (Ĉ : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (i : P.zero.finite_centres.toFinset) {p : X}
    (hp : 200 * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius / T < ρ p) :
    cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i)))) = 0 ∧
    (∀ st : Fin 3, Ĉ.toChain.stageOut st p (.inr (.inr (.inr (.inl i)))) = 0) ∧
    (∀ st : Fin 3, Ĉ.toChain.stageMap st p (.inr (.inr (.inr (.inl i)))) = 0) ∧
    ∀ z ∈ segment ℝ (cgpGlobalMap P.toLocalChartFamily P.zero p) (Ĉ.toChain.E p),
      z (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) = 0 := by
  have hstd := by
    cases Ĉ.toChain with
    | mk h _ _ _ _ _ _ _ _ => exact h
  obtain ⟨-, hΔ, -, -, -, -, he, hT, -, -, -, -, hεr⟩ := hstd
  have hT0 : 0 < T := by nlinarith
  have hF : cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i)))) = 0 :=
    original_zero_block_of_large_scale P.toLocalChartAtlasWithResidual hT0 (by linarith) (by linarith [hεr.1])
      i hp
  obtain ⟨h1, h2, h3⟩ := Ĉ.zeroBlock_stageOutput_eq_zero_of_chain i hp
  have hout : ∀ st : Fin 3, Ĉ.toChain.stageOut st p (.inr (.inr (.inr (.inl i)))) = 0 := by
    intro st
    fin_cases st
    · exact h1
    · exact h2
    · exact h3
  refine ⟨hF, hout, fun st => ?_, fun z hz => ?_⟩
  · change (gafStageQ P.toLocalChartFamily P.zero st).starProjection
      (Ĉ.toChain.stageOut st p) (.inr (.inr (.inr (.inl i)))) = 0
    rw [gafStageQ_starProjection_zeroTag P st i]
    exact hout st
  · have hz' := segment_apply_mem (.inr (.inr (.inr (.inl i))) :
      GlobalBlockIndex P.toLocalChartFamily P.zero) hz
    rw [hF, h3, segment_same] at hz'
    exact hz'

theorem StageChainWithPlanes.zeroBlock_close_on_stages_and_segment (Ĉ : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (i : P.zero.finite_centres.toFinset) (p : X) :
    (∀ st : Fin 3, ‖Ĉ.toChain.stageOut st p (.inr (.inr (.inr (.inl i)))) -
        cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))))‖ <
      200 * c 2 / T * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius) ∧
    (∀ st : Fin 3, ‖Ĉ.toChain.stageMap st p (.inr (.inr (.inr (.inl i)))) -
        cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))))‖ <
      200 * c 2 / T * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius) ∧
    ∀ z ∈ segment ℝ (cgpGlobalMap P.toLocalChartFamily P.zero p) (Ĉ.toChain.E p),
      ‖z (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) -
          cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))))‖ <
        200 * c 2 / T * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius := by
  obtain ⟨h1, h2, h3, h4⟩ := Ĉ.zeroBlock_stageOutput_close_of_chain i p
  have hout : ∀ st : Fin 3, ‖Ĉ.toChain.stageOut st p (.inr (.inr (.inr (.inl i)))) -
      cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))))‖ <
      200 * c 2 / T * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius := by
    intro st
    fin_cases st
    · exact h1
    · exact h2
    · exact h3
  refine ⟨hout, fun st => ?_, h4⟩
  change ‖(gafStageQ P.toLocalChartFamily P.zero st).starProjection
      (Ĉ.toChain.stageOut st p) (.inr (.inr (.inr (.inl i)))) -
    cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))))‖ < _
  rw [gafStageQ_starProjection_zeroTag P st i]
  exact hout st

theorem StageChainWithPlanes.zeroBlock_isolation_row (Ĉ : StageChainWithPlanes P Kj Ξ Γ S eg c cw) :
    200 * c 2 / T < 1 / 1000 ∧
    ∀ i : P.zero.finite_centres.toFinset,
      (∀ p, 200 * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius / T < ρ p →
        cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i)))) = 0 ∧
        (∀ st : Fin 3, Ĉ.toChain.stageOut st p (.inr (.inr (.inr (.inl i)))) = 0) ∧
        (∀ st : Fin 3, Ĉ.toChain.stageMap st p (.inr (.inr (.inr (.inl i)))) = 0) ∧
        ∀ z ∈ segment ℝ (cgpGlobalMap P.toLocalChartFamily P.zero p) (Ĉ.toChain.E p),
          z (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) = 0) ∧
      ∀ p,
        (∀ st : Fin 3, ‖Ĉ.toChain.stageOut st p (.inr (.inr (.inr (.inl i)))) -
            cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))))‖ <
          200 * c 2 / T * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius) ∧
        (∀ st : Fin 3, ‖Ĉ.toChain.stageMap st p (.inr (.inr (.inr (.inl i)))) -
            cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))))‖ <
          200 * c 2 / T * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius) ∧
        ∀ z ∈ segment ℝ (cgpGlobalMap P.toLocalChartFamily P.zero p) (Ĉ.toChain.E p),
          ‖z (.inr (.inr (.inr (.inl i))) : GlobalBlockIndex P.toLocalChartFamily P.zero) -
              cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))))‖ <
            200 * c 2 / T * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius :=
  ⟨Ĉ.delta_lt, fun i =>
    ⟨fun _ hp => Ĉ.zeroBlock_eq_zero_on_stages_and_segment i hp, fun p => Ĉ.zeroBlock_close_on_stages_and_segment i p⟩⟩

end C14

section Final

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem zero_block_eq_zero_and_close_to_global_map
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithPlanes P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw)
    (i : P.zero.finite_centres.toFinset) (p : X) :
    200 * c 2 / T < 1 / 1000 ∧
    (200 * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius / T < ρ p →
      cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i)))) = 0 ∧
      Ĉ.toChain.E p (.inr (.inr (.inr (.inl i)))) = 0) ∧
    ‖Ĉ.toChain.E p (.inr (.inr (.inr (.inl i)))) -
        cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))))‖ <
      200 * c 2 / T * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius := by
  obtain ⟨hδ, hrow⟩ := Ĉ.zeroBlock_isolation_row
  obtain ⟨hZI, hZE⟩ := hrow i
  exact ⟨hδ, fun hp => ⟨(hZI p hp).1, (hZI p hp).2.1 2⟩, (hZE p).1 2⟩

end Final

end DifferentialGeometry.Geometry.Collapse

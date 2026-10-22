import DifferentialGeometry.Geometry.Fibration.ActualStageChainEZeroBlock
import DifferentialGeometry.Geometry.Fibration.ActualStageChainPlateau
import DifferentialGeometry.Geometry.Fibration.ActualZeroBlockIsolationApplications
import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartPacketsC14ZeroTypes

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

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartPackets.instMetricN LocalChartPackets.instChartedN
  LocalChartPackets.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

section C14

variable {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz}

theorem segment_apply_mem_ZSP35 {κ : Type} (t : κ) {x y z : BlockSpace (fun _ : κ => ℝ²)}
    (hz : z ∈ segment ℝ x y) : z t ∈ segment ℝ (x t) (y t) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  exact ⟨a, b, ha, hb, hab, rfl⟩

theorem Gaf02ChainE.zsp01_delta_lt_ZSP35 (Ĉ : Gaf02ChainE P Kj Ξ Γ S eg c cw) :
    200 * c 2 / T < 1 / 1000 := by
  obtain ⟨-, hΔ, -, -, -, -, -, hT, -⟩ := Ĉ.toChain.std
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hc2, -⟩ := Ĉ.toChain.numbers
  have hT0 : 0 < T := by nlinarith
  rw [div_lt_iff₀ hT0]
  nlinarith

theorem Gaf02ChainE.zsp01_ZI_row_ZSP35 (Ĉ : Gaf02ChainE P Kj Ξ Γ S eg c cw)
    (i : P.zero.finite_centres.toFinset) {p : X}
    (hp : 200 * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius / T < ρ p) :
    cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i)))) = 0 ∧
    (∀ st : Fin 3, Ĉ.toChain.stageOut_BAS st p (.inr (.inr (.inr (.inl i)))) = 0) ∧
    (∀ st : Fin 3, Ĉ.toChain.stageMap_BAS st p (.inr (.inr (.inr (.inl i)))) = 0) ∧
    ∀ z ∈ segment ℝ (cgpGlobalMap P.toLocalChartFamily P.zero p) (Ĉ.toChain.E p),
      z (.inr (.inr (.inr (.inl i))) : CGPTag P.toLocalChartFamily P.zero) = 0 := by
  obtain ⟨-, hΔ, -, -, -, -, he, hT, -, -, -, -, hεr⟩ := Ĉ.toChain.std
  have hT0 : 0 < T := by nlinarith
  have hF : cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i)))) = 0 :=
    zsp01_original_zero_block_ZI P.toLocalChartPacketsR hT0 (by linarith) (by linarith [hεr.1])
      i hp
  obtain ⟨h1, h2, h3⟩ := Ĉ.zsp01_ZI_GAF8 i hp
  have hout : ∀ st : Fin 3, Ĉ.toChain.stageOut_BAS st p (.inr (.inr (.inr (.inl i)))) = 0 := by
    intro st
    fin_cases st
    · exact h1
    · exact h2
    · exact h3
  refine ⟨hF, hout, fun st => ?_, fun z hz => ?_⟩
  · change (gafStageQ P.toLocalChartFamily P.zero st).starProjection
      (Ĉ.toChain.stageOut_BAS st p) (.inr (.inr (.inr (.inl i)))) = 0
    rw [gafStageQ_starProjection_zeroTag_GAF8 P st i]
    exact hout st
  · have hz' := segment_apply_mem_ZSP35 (.inr (.inr (.inr (.inl i))) :
      CGPTag P.toLocalChartFamily P.zero) hz
    rw [hF, h3, segment_same] at hz'
    exact hz'

theorem Gaf02ChainE.zsp01_ZE_row_ZSP35 (Ĉ : Gaf02ChainE P Kj Ξ Γ S eg c cw)
    (i : P.zero.finite_centres.toFinset) (p : X) :
    (∀ st : Fin 3, ‖Ĉ.toChain.stageOut_BAS st p (.inr (.inr (.inr (.inl i)))) -
        cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))))‖ <
      200 * c 2 / T * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius) ∧
    (∀ st : Fin 3, ‖Ĉ.toChain.stageMap_BAS st p (.inr (.inr (.inr (.inl i)))) -
        cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))))‖ <
      200 * c 2 / T * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius) ∧
    ∀ z ∈ segment ℝ (cgpGlobalMap P.toLocalChartFamily P.zero p) (Ĉ.toChain.E p),
      ‖z (.inr (.inr (.inr (.inl i))) : CGPTag P.toLocalChartFamily P.zero) -
          cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))))‖ <
        200 * c 2 / T * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius := by
  obtain ⟨h1, h2, h3, h4⟩ := Ĉ.zsp01_ZE_GAF8 i p
  have hout : ∀ st : Fin 3, ‖Ĉ.toChain.stageOut_BAS st p (.inr (.inr (.inr (.inl i)))) -
      cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))))‖ <
      200 * c 2 / T * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius := by
    intro st
    fin_cases st
    · exact h1
    · exact h2
    · exact h3
  refine ⟨hout, fun st => ?_, h4⟩
  change ‖(gafStageQ P.toLocalChartFamily P.zero st).starProjection
      (Ĉ.toChain.stageOut_BAS st p) (.inr (.inr (.inr (.inl i)))) -
    cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))))‖ < _
  rw [gafStageQ_starProjection_zeroTag_GAF8 P st i]
  exact hout st

theorem Gaf02ChainE.zsp01_row_ZSP35 (Ĉ : Gaf02ChainE P Kj Ξ Γ S eg c cw) :
    200 * c 2 / T < 1 / 1000 ∧
    ∀ i : P.zero.finite_centres.toFinset,
      (∀ p, 200 * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius / T < ρ p →
        cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i)))) = 0 ∧
        (∀ st : Fin 3, Ĉ.toChain.stageOut_BAS st p (.inr (.inr (.inr (.inl i)))) = 0) ∧
        (∀ st : Fin 3, Ĉ.toChain.stageMap_BAS st p (.inr (.inr (.inr (.inl i)))) = 0) ∧
        ∀ z ∈ segment ℝ (cgpGlobalMap P.toLocalChartFamily P.zero p) (Ĉ.toChain.E p),
          z (.inr (.inr (.inr (.inl i))) : CGPTag P.toLocalChartFamily P.zero) = 0) ∧
      ∀ p,
        (∀ st : Fin 3, ‖Ĉ.toChain.stageOut_BAS st p (.inr (.inr (.inr (.inl i)))) -
            cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))))‖ <
          200 * c 2 / T * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius) ∧
        (∀ st : Fin 3, ‖Ĉ.toChain.stageMap_BAS st p (.inr (.inr (.inr (.inl i)))) -
            cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))))‖ <
          200 * c 2 / T * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius) ∧
        ∀ z ∈ segment ℝ (cgpGlobalMap P.toLocalChartFamily P.zero p) (Ĉ.toChain.E p),
          ‖z (.inr (.inr (.inr (.inl i))) : CGPTag P.toLocalChartFamily P.zero) -
              cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))))‖ <
            200 * c 2 / T * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius :=
  ⟨Ĉ.zsp01_delta_lt_ZSP35, fun i =>
    ⟨fun _ hp => Ĉ.zsp01_ZI_row_ZSP35 i hp, fun p => Ĉ.zsp01_ZE_row_ZSP35 i p⟩⟩

end C14

section Final

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem zsp01_row_C14Z_ZSP35
    {P : LocalChartPacketsC14Z X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : Gaf02ChainE P.toLocalChartPacketsC14D.toLocalChartPacketsC14 Kj Ξ Γ S eg c cw)
    (i : P.zero.finite_centres.toFinset) (p : X) :
    200 * c 2 / T < 1 / 1000 ∧
    (200 * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius / T < ρ p →
      cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i)))) = 0 ∧
      Ĉ.toChain.E p (.inr (.inr (.inr (.inl i)))) = 0) ∧
    ‖Ĉ.toChain.E p (.inr (.inr (.inr (.inl i)))) -
        cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl i))))‖ <
      200 * c 2 / T * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius := by
  obtain ⟨hδ, hrow⟩ := Ĉ.zsp01_row_ZSP35
  obtain ⟨hZI, hZE⟩ := hrow i
  exact ⟨hδ, fun hp => ⟨(hZI p hp).1, (hZI p hp).2.1 2⟩, (hZE p).1 2⟩

end Final

end DifferentialGeometry.Geometry.Collapse

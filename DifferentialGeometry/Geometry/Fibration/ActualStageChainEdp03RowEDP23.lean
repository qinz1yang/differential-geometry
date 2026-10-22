import DifferentialGeometry.Geometry.Fibration.ActualStageChainEdp03ItemBEDP23
import DifferentialGeometry.Geometry.Fibration.ActualEdgeBufferCollarApplications
import DifferentialGeometry.Geometry.Fibration.ActualStageChainEdpBlocksApplications
import DifferentialGeometry.Geometry.Fibration.ActualStageChainEdpHeight

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

namespace Gaf02Chain

variable {P : LocalChartPackets X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}

theorem hlam_EDP23 (C : Gaf02Chain P Kj Ξ Γ S eg c cw) : 100 * Δ * Λ ≤ 1 / 10 ^ 8 := by
  obtain ⟨hΛ, hΔ, -, -, hLΛ, -⟩ := C.std
  nlinarith

end Gaf02Chain

namespace Gaf02ChainE

variable {L : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz}

theorem edp03_row_EDP23 (Ĉ : Gaf02ChainE L Kj Ξ Γ S eg c cw) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000) :
    (∀ k : L.edge.finite_centres.toFinset,
      type_of% (edp03_efree_C14 L Ĉ.toChain.std.2.1 hμ hτ Ĉ.toChain.hlam_EDP23 hσc hb hγc hγc1 hβc1
        ((Set.Finite.mem_toFinset _).mp k.2)) ∧
      type_of% (edp03_final_clauses_C14_EDPE L Ĉ.toChain ((Set.Finite.mem_toFinset _).mp k.2)) ∧
      type_of% (Ĉ.toChain.edge_height_EH_EDPE (Ĉ.rough.cw_nonneg 0) (Ĉ.rough.sigma_le 0).le hc hϑ
        hε0 hε ((Set.Finite.mem_toFinset _).mp k.2)) ∧
      type_of% (edp02_final_clauses_C14_EDPE L Ĉ.toChain hc ((Set.Finite.mem_toFinset _).mp k.2))) ∧
    type_of% (Ĉ.edp03_itemB_row_EDP23 hΔ2) :=
  ⟨fun k => ⟨edp03_efree_C14 L Ĉ.toChain.std.2.1 hμ hτ Ĉ.toChain.hlam_EDP23 hσc hb hγc hγc1 hβc1
      ((Set.Finite.mem_toFinset _).mp k.2),
    edp03_final_clauses_C14_EDPE L Ĉ.toChain ((Set.Finite.mem_toFinset _).mp k.2),
    Ĉ.toChain.edge_height_EH_EDPE (Ĉ.rough.cw_nonneg 0) (Ĉ.rough.sigma_le 0).le hc hϑ hε0 hε
      ((Set.Finite.mem_toFinset _).mp k.2),
    edp02_final_clauses_C14_EDPE L Ĉ.toChain hc ((Set.Finite.mem_toFinset _).mp k.2)⟩,
    Ĉ.edp03_itemB_row_EDP23 hΔ2⟩

end Gaf02ChainE

theorem edp03_row_C14Z_EDP23
    {P : LocalChartPacketsC14Z X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : Gaf02ChainE P.toLocalChartPacketsC14D.toLocalChartPacketsC14 Kj Ξ Γ S eg c cw)
    (hΔ2 : 2 ≤ Δ) (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000) :
    type_of% (Ĉ.edp03_row_EDP23 hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1) :=
  Ĉ.edp03_row_EDP23 hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1

end DifferentialGeometry.Geometry.Collapse

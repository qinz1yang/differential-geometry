import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopChainRows5
import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopSlimPieces

set_option autoImplicit false
noncomputable section
open Set Function Metric Bundle Manifold Filter DifferentialGeometry.MetricGeometry
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
attribute [local instance] sphereDimension cylinderDimension sphereCompact sphereConnected
  intrinsicMetric intrinsicUniform intrinsicEMetric intrinsicPseudoMetric intrinsicBundle
  cylinderRiemannian cylinderContinuous cylinderComplete
attribute [local instance] loopMS3_FXC2
attribute [local instance] nezero_finrank_euclideanThree_LC87
attribute [local instance] instMetricNC14_FXC2 instChartedNC14_FXC2 instMetricCC14_FXC2
attribute [local instance] LocalChartPackets.instMetricN LocalChartPackets.instChartedN
  LocalChartPackets.instMetricC

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

local notation "C14of" PZ => LocalChartPacketsC14D.toLocalChartPacketsC14
  (LocalChartPacketsC14Z.toLocalChartPacketsC14D PZ)

theorem loopChain_slimPieces_FXC2 {ℓ : LoopLen_FXC2} {R : ℝ} {hR : 0 < R} {Lam : ℝ}
    {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ} {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    {oM : ManifoldOrientation 𝓘(ℝ, E3) (LoopC_FXC2 ℓ) 3}
    (PZ : LocalChartPacketsC14Z (LoopC_FXC2 ℓ) (loopMetric3_FXC2 ℓ) (loopMS3_hmetric_FXC2 ℓ)
      (fun _ => R) (fun _ => hR) Lam β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
      oM)
    {Kj : ℕ} {Ξ' Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}
    (C : Gaf02ChainEJA (C14of PZ) Kj Ξ' Γ S eg c cw cadj) (hεr : εr < 1 / 2) (hK : 5 ≤ K)
    (hΔ : 0 < Δ) {j : LoopC_FXC2 ℓ} (hj : j ∈ PZ.slim.centres) (h0 : PZ.zero.centres = ∅) :
    type_of% (C.slim_pieces_nonempty_FXC2 (P := PZ) hεr hK hΔ hj h0) :=
  C.slim_pieces_nonempty_FXC2 (P := PZ) hεr hK hΔ hj h0

theorem loopSlimPieces_FXC2 :
    ∃ (Ξ : Fin 3 → ℝ → ℝ) (Γ S eg c cw : Fin 3 → ℝ) (R : ℝ) (hR : 0 < R)
      (ℓ : LoopLen_FXC2) (β : ℕ → ℝ) (σs vs γc Lmax ζ : ℝ),
      ∀ oM : ManifoldOrientation 𝓘(ℝ, E3) (LoopC_FXC2 ℓ) 3,
        ∃ PZ : LocalChartPacketsC14Z (LoopC_FXC2 ℓ) (loopMetric3_FXC2 ℓ)
          (loopMS3_hmetric_FXC2 ℓ) (fun _ => R) (fun _ => hR) 0 β 1200 σs 5 0 0 0 0 0 0 0 γc 0
          Lmax 0 0 0 0 0 (1600 * (1000000 * 1200)) 0 vs ζ 0 oM,
        PZ.zero.centres = ∅ ∧
        ∀ x₀ : LoopC_FXC2 ℓ,
          ∃ C : Gaf02ChainEJA (C14of PZ) 5 (fun j => Ξ j (Γ j)) Γ S eg c cw 1,
          C.x₀ = x₀ ∧ ∃ j ∈ PZ.slim.centres,
            ∃ (K₃ D₃ : SmoothCompactOneDomain_BCF C.slimBs_ZSP35),
              D₃.carrier = K₃.carrier ∩ C.slimC3_ZSP35 ∧ j ∈ C.slimPiece_ZSP35 K₃.carrier ∧
              C.slimMap_ZSP35 j ∈ K₃.carrier ∧ 0 < D₃.m + D₃.l := by
  have h0 := loopSlimRows5_FXC2
  choose β₂ θ' Lc' η' Γ₆ sg eg₆ h0_facts using h0
  obtain ⟨-, -, -, -, h1⟩ := h0_facts
  choose Ξ Γ S eg c cw R hR ℓ β σs vs γc Lmax ζ h1_facts using h1
  obtain ⟨-, -, -, hZ⟩ := h1_facts
  refine ⟨Ξ, Γ, S, eg, c, cw, R, hR, ℓ, β, σs, vs, γc, Lmax, ζ, ?_⟩
  intro oM
  have hz := hZ oM
  choose PZ hz0 hcore hchain using hz
  refine ⟨PZ, hz0, ?_⟩
  intro x₀
  have hc := hchain x₀
  rcases hc with ⟨C, hCx, j, hj, -⟩
  have hpc := C.slim_pieces_nonempty_FXC2 (P := PZ) (by norm_num) le_rfl (by norm_num) hj hz0
  choose K₃ D₃ hD hKs hKF hDreg hdD hpc_row using hpc
  obtain ⟨-, hjP, hjK, hlt⟩ := hpc_row
  exact ⟨C, hCx, j, hj, K₃, D₃, hD, hjP, hjK, hlt⟩

end DifferentialGeometry.Geometry.Collapse

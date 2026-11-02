import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimLevelStandard
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryWholeFibreConnected
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimLevelAdjusted
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport.BoundarySlimLevelStandard

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem slim_level_standard (hc : c 2 < 1 / 1000) (hK : 5 ≤ K) (j : S.SlimIdx) :
    (∀ a : ℝ, |a| < 4 * (10 ^ 5 * Δ) → ∃ ψ : ClosureSphere.{0} → W.pieceInterior ⊤,
      IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ ψ ∧
        range ψ = {q | q ∈ S.slimY j ∧
          S.slimKappa j (C.toChain.stageMap 2 q.val) = a}) ∨
    (∀ a : ℝ, |a| < 4 * (10 ^ 5 * Δ) → ∃ ψ : Topology.Torus → W.pieceInterior ⊤,
      IsSmoothEmbedding torusModel (𝓡 3) ∞ ψ ∧
        range ψ = {q | q ∈ S.slimY j ∧
          S.slimKappa j (C.toChain.stageMap 2 q.val) = a}) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have : LocallyCompactSpace (W.pieceInterior ⊤) :=
    Manifold.locallyCompact_of_finiteDimensional (𝓡 3)
  obtain ⟨-, hΔ, -, -, -, -, -, -, -, h1Δ, -⟩ := C.std
  have hj : j.1 ∈ S.family.slim.centres := (Set.Finite.mem_toFinset _).mp j.2
  obtain ⟨H, hH0, hH1, hder⟩ := C.exists_slimKappa_comp_stageMap_deriv_close hc
  have hU := S.isOpen_slimY j
  have h56 : ∀ y ∈ S.slimY j, |S.slimEta j.1 y| < 6 * (10 ^ 5 * Δ) := fun y hy => by
    have := hy.2
    nlinarith
  have hη : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (S.slimEta j.1) (S.slimY j) := by
    rw [S.slimEta_eq_coord_fun j]
    refine (S.family.slim.centre j.1 hj).contMDiffOn_coord.mono fun q hq => ?_
    have h := hq.1
    convert h using 2
    norm_num
  have hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun q : W.pieceInterior ⊤ => S.slimKappa j (C.toChain.stageMap 2 q.val))
      (S.slimY j) := (C.slim_adjusted_contMDiff j).contMDiffOn
  have hℓ : (1 : ℝ) ≤ 10 ^ 5 * Δ := by nlinarith
  have hgη : ∀ y ∈ S.slimY j,
      ‖S.slimKappa j (C.toChain.stageMap 2 y.val) - S.slimEta j.1 y‖ < 1 / 800 :=
    fun y hy => by
      rw [Real.norm_eq_abs]
      exact C.slim_value_close hc j hy.1 (h56 y hy)
  have hright : ∀ y ∈ S.slimY j, ∃ R : ℝ →L[ℝ] E3,
      (show E3 →L[ℝ] ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (S.slimEta j.1) y).comp R =
        ContinuousLinearMap.id ℝ ℝ ∧
        ∀ w, (fun (q : W.pieceInterior ⊤) (v : E3) =>
          (S.rho j.1)⁻¹ * Real.sqrt (S.completion.metric.inner q v v)) y (R w) ≤ 4 / 3 * ‖w‖ :=
    fun y hy => C.slim_right_inverse j hy.1 (h56 y hy)
  have hDg : ∀ y ∈ S.slimY j, ∀ v : E3,
      ‖(show E3 →L[ℝ] ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ)
          (fun q : W.pieceInterior ⊤ => S.slimKappa j (C.toChain.stageMap 2 q.val)) y) v -
        (show E3 →L[ℝ] ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (S.slimEta j.1) y) v‖ ≤
        H * (fun (q : W.pieceInterior ⊤) (v : E3) =>
          (S.rho j.1)⁻¹ * Real.sqrt (S.completion.metric.inner q v v)) y v :=
    fun y hy v => hder j hy.1 (h56 y hy) v
  have hQ := C.slim_slab_compact j
  have hcK : H * (4 / 3) < 1 := by linarith
  rcases C.slim_original_standard hK j with h | h
  · refine Or.inl fun a ha => ?_
    obtain ⟨e₀, he₀, hr⟩ := h a ha
    exact exists_embedding_adjusted_level (by simp) hU hη hg hℓ
      (by rw [Real.norm_eq_abs]; exact ha) hgη _ hH0 hcK hright hDg hQ (𝓡 2) e₀ he₀ hr
  · refine Or.inr fun a ha => ?_
    obtain ⟨e₀, he₀, hr⟩ := h a ha
    exact exists_embedding_adjusted_level (by simp) hU hη hg hℓ
      (by rw [Real.norm_eq_abs]; exact ha) hgη _ hH0 hcK hright hDg hQ torusModel e₀ he₀ hr

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

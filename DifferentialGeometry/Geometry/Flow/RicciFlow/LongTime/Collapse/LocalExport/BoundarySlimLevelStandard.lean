import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimLevelChain
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimLevelInputs
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimLevelStandard
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport.BoundarySlimLevelInputs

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

include C in
theorem slim_original_standard (hK : 5 ≤ K) (j : S.SlimIdx) :
    (∀ a : ℝ, |a| < 4 * (10 ^ 5 * Δ) → ∃ e₀ : ClosureSphere.{0} → W.pieceInterior ⊤,
      IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e₀ ∧
        range e₀ = {y | y ∈ S.slimY j ∧ S.slimEta j.1 y = a}) ∨
    (∀ a : ℝ, |a| < 4 * (10 ^ 5 * Δ) → ∃ e₀ : Topology.Torus → W.pieceInterior ⊤,
      IsSmoothEmbedding torusModel (𝓡 3) ∞ e₀ ∧
        range e₀ = {y | y ∈ S.slimY j ∧ S.slimEta j.1 y = a}) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  obtain ⟨-, hΔ, -, -, -, -, -, -, -, h1Δ, -⟩ := C.std
  have hj : j.1 ∈ S.family.slim.centres := (Set.Finite.mem_toFinset _).mp j.2
  have e := S.slimEta_eq_coord_fun j
  have hset : ∀ a : ℝ, |a| < 4 * (10 ^ 5 * Δ) →
      {x | x ∈ ball j.1 (10 ^ 6 * Δ * S.rho j.1) ∧
        (S.family.slim.centre j.1 hj).coord x = a} =
      {y | y ∈ S.slimY j ∧ S.slimEta j.1 y = a} := by
    intro a ha
    ext x
    constructor
    · rintro ⟨hx, hxa⟩
      have hxa' : S.slimEta j.1 x = a := (congrFun e x).trans hxa
      refine ⟨⟨by rw [show (10 : ℝ) ^ 6 = 1000000 by norm_num] at hx; exact hx, ?_⟩, hxa'⟩
      rw [hxa']
      linarith only [ha, hΔ]
    · rintro ⟨⟨hx, -⟩, hxa⟩
      exact ⟨by rw [Metric.mem_ball, show (10 : ℝ) ^ 6 = 1000000 by norm_num]; exact hx,
        (congrFun e x).symm.trans hxa⟩
  have h4 : 4 * (10 ^ 5 * Δ) ≤ 905 * 10 ^ 3 * Δ := by nlinarith only [hΔ]
  rcases (S.family.slim.centre j.1 hj).standard_level_embedding hK h1Δ oM with h | h
  · refine Or.inl fun a ha => ?_
    obtain ⟨e₀, he₀, hr⟩ := h a (ha.trans_le h4)
    exact ⟨e₀, he₀, hr.trans (hset a ha)⟩
  · refine Or.inr fun a ha => ?_
    obtain ⟨e₀, he₀, hr⟩ := h a (ha.trans_le h4)
    exact ⟨e₀, he₀, hr.trans (hset a ha)⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

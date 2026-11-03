module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesStageSubmersionEdge
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesStageSubmersionSlim

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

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
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
    Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

theorem BoundaryStageChainWithBounds.nativeStageMap_kappa_surjective_mfderiv
    (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)
    (hβ2 : β 2 ≤ 1 / 10000000) (hγ : γ ≤ 1 / 2) (hσ : σc ≤ 1 / 4)
    (hb : b ≤ 1 / (1000 * Δ)) :
    (∀ (j : S.CircleIdx) (q : W.pieceInterior ⊤),
      (letI := inducedMetricSpace S.completion.metric; dist q j.1 < 200 * S.rho j.1) →
      ‖S.circleEta j.1 q‖ < 6 →
      Surjective (mfderiv W.model 𝓘(ℝ, ℝ²)
        (fun p => S.circleKappa j (C.toChain.nativeStageMap 0 p)) q.val)) ∧
    (∀ (j : S.EdgeIdx) (q : W.pieceInterior ⊤),
      (letI := inducedMetricSpace S.completion.metric; dist q j.1 < 100 * Δ * S.rho j.1) →
      |S.edgeEta j.1 q| < 6 * Δ → S.edgeHeightRaw q < 6 * Δ →
      Surjective (mfderiv W.model 𝓘(ℝ, ℝ)
        (fun p => S.edgeKappa j (C.toChain.nativeStageMap 1 p)) q.val)) ∧
    (∀ (j : S.SlimIdx) (q : W.pieceInterior ⊤),
      (letI := inducedMetricSpace S.completion.metric;
        dist q j.1 < 1000000 * Δ * S.rho j.1) →
      |S.slimEta j.1 q| < 6 * (10 ^ 5 * Δ) →
      Surjective (mfderiv W.model 𝓘(ℝ, ℝ)
        (fun p => S.slimKappa j (C.toChain.nativeStageMap 2 p)) q.val)) :=
  ⟨fun j _ hq hη => C.stage_submersion_circle hβ2 hγ j hq hη,
    fun j _ hq hη hh => C.stage_submersion_edge hσ hb j hq hη hh,
    fun j _ hq hη => C.stage_submersion_slim j hq hη⟩

end DifferentialGeometry.Geometry.Collapse

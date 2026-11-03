module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCircleLevelDeriv
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCircleLevelValues

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open scoped ENNReal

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

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

include C in
theorem circle_coordinates (hc : c 2 < 1 / 1000) :
    ∃ H : ℝ, 0 ≤ H ∧ H < 1 / 1000 ∧ ∀ (j : S.CircleIdx) {q : W.pieceInterior ⊤},
      (letI := inducedMetricSpace S.completion.metric; dist q j.1 < 200 * S.rho j.1) →
      ‖S.circleEta j.1 q‖ < 6 →
      ‖S.circleKappa j (C.toChain.stageMap 0 q.val) - S.circleEta j.1 q‖ < 1 / 800 ∧
        ∀ u : TangentSpace (𝓡 3) q,
          ‖mvfderiv (𝓡 3) (fun x : W.pieceInterior ⊤ =>
              S.circleKappa j (C.toChain.stageMap 0 x.val)) q u -
            mvfderiv (𝓡 3) (S.circleEta j.1) q u‖ ≤
            H * ((S.rho j.1)⁻¹ * Real.sqrt (S.completion.metric.inner q u u)) := by
  obtain ⟨H, h0, h1, hd⟩ := C.circle_deriv_close hc
  exact ⟨H, h0, h1, fun j q hq hη =>
    ⟨C.circle_value_close hc j hq hη, hd j hq hη⟩⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

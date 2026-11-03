module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesStageSubmersionEdge
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryChainBasesSplit

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Analysis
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

omit [ConnectedSpace W.Carrier] in
theorem surjective_mfderiv_congr_BBP {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f f' : W.Carrier → F} (h : f = f') {x : W.Carrier}
    (hs : Function.Surjective (mfderiv W.model 𝓘(ℝ, F) f' x)) :
    Function.Surjective (mfderiv W.model 𝓘(ℝ, F) f x) := by
  subst h
  exact hs

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

include C in
theorem circleKappa_later (j : S.CircleIdx)
    (x : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    S.circleKappa j (C.toChain.later 0 x) = S.circleKappa j x := by
  have h := C.toChain.later_retains 0 (.inl j) rfl x
  unfold BoundarySupplyCore.circleKappa
  simp only [smul_apply]
  unfold BoundarySupplyCore.circleVector
  simp only [blockVectorCLM_apply]
  rw [show (C.toChain.later 0 x) (Sum.inl (Sum.inl j)) = x (Sum.inl (Sum.inl j)) from h]

include C in
theorem edgeKappa_later (j : S.EdgeIdx)
    (x : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    S.edgeKappa j (C.toChain.later 1 x) = S.edgeKappa j x := by
  have h := C.toChain.later_retains 1 (.inr (.inr j)) rfl x
  unfold BoundarySupplyCore.edgeKappa
  simp only [smul_apply]
  unfold BoundarySupplyCore.edgeVector
  simp only [blockVectorCLM_apply, ContinuousLinearMap.comp_apply]
  rw [show (C.toChain.later 1 x) (Sum.inl (Sum.inr (Sum.inr (Sum.inl j)))) =
    x (Sum.inl (Sum.inr (Sum.inr (Sum.inl j)))) from h]

include C in
theorem circle_kappa_eq (j : S.CircleIdx) :
    (fun p => S.circleKappa j (C.toChain.stageMap 0 p)) =
      fun p => S.circleKappa j (C.toChain.nativeStageMap 0 p) := by
  funext p
  rw [C.toChain.factor 0 p]
  exact C.circleKappa_later j _

include C in
theorem edge_kappa_eq (j : S.EdgeIdx) :
    (fun p => S.edgeKappa j (C.toChain.stageMap 1 p)) =
      fun p => S.edgeKappa j (C.toChain.nativeStageMap 1 p) := by
  funext p
  rw [C.toChain.factor 1 p]
  exact C.edgeKappa_later j _

theorem submersion_circle (hβ2 : β 2 ≤ 1 / 10000000) (hγ : γ ≤ 1 / 2)
    (j : S.CircleIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 200 * S.rho j.1)
    (hη : ‖S.circleEta j.1 q‖ < 6) :
    Surjective (mfderiv W.model 𝓘(ℝ, ℝ²)
      (fun p => S.circleKappa j (C.toChain.stageMap 0 p)) q.val) := by
  exact surjective_mfderiv_congr_BBP (C.circle_kappa_eq j)
    (C.stage_submersion_circle hβ2 hγ j hq hη)

theorem submersion_edge (hσ : σc ≤ 1 / 4) (hb' : b ≤ 1 / (1000 * Δ))
    (j : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q| < 6 * Δ) (hh : S.edgeHeightRaw q < 6 * Δ) :
    Surjective (mfderiv W.model 𝓘(ℝ, ℝ)
      (fun p => S.edgeKappa j (C.toChain.stageMap 1 p)) q.val) := by
  exact surjective_mfderiv_congr_BBP (C.edge_kappa_eq j)
    (C.stage_submersion_edge hσ hb' j hq hη hh)

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

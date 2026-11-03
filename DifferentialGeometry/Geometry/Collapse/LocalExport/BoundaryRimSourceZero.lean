module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeCollarExits
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeRimSurjective

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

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

theorem rim_mem_source_zero (h3βc : 3 * βc ≤ β 2) (hβ2 : β 2 < 1) (hγ : 0 ≤ γ)
    (hγ34 : γ ≤ 3 / 4) (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (Bs : Bases C.toChain) {p : W.Carrier} (hp : p ∈ Bs.source 1)
    (hT : C.toChain.heightRatio p = 4 * Δ) : p ∈ Bs.source 0 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  obtain ⟨-, hΔ0, -⟩ := C.std
  obtain ⟨q, rfl, j, hj, hd, hη, ht⟩ := Bs.edge_localization p hp
  have hjB : j ∈ S.family.edgeB.centres := hj
  obtain ⟨-, -, h39, h41, -, -⟩ :=
    C.rim_region hc hC ⟨j, (Set.Finite.mem_toFinset _).mpr hjB⟩ hd hη ht hT
  have hηj : S.edgeEta j q = S.family.edgeB.coordOfMem j hjB q := by
    unfold BoundarySupplyCore.edgeEta
    rw [dite_eq_left hjB]
  have hηc : |S.family.edgeB.coordOfMem j hjB q| ≤ 10 * Δ := by
    rw [← hηj]
    linarith
  have hraw : S.edgeHeightRaw q = S.family.edgeB.smoothing q / S.rho q.val := rfl
  obtain ⟨-, a, ha, -, hqa, hca, -⟩ := S.family.edgeB_collar_coveredByCircle h3βc hβ2 hγ hjB
    hd hηc (by rw [← hraw]; linarith) (by rw [← hraw]; linarith)
  refine Bs.circle_original_subset q a ha (by linarith [S.rho_pos a.val]) ?_
  have hηa : S.circleEta a q = (let c := S.family.circle.chart a ha
      letI := (inducedMetricSpace S.completion.metric).rescale (S.rho a)⁻¹
        (inv_pos.mpr (S.rho_pos a))
      c.coord) q := by
    unfold BoundarySupplyCore.circleEta
    rw [dite_eq_left ha]
  rw [hηa]
  have h2 : 2 * (1 + γ) ≤ 7 / 2 := by linarith
  exact (lt_of_lt_of_le hca h2).le

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

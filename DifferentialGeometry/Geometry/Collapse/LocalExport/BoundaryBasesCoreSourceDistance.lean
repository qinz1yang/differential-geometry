module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesCore
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesCoreData
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPairData
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCompletionCore

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

theorem ofReal_five_lt_of_near_centre (j q : W.pieceInterior ⊤)
    (hj : ENNReal.ofReal 10 < distanceToBoundary W g j) {R : ℝ} (hR : 13 * R ≤ 5 * (n : ℝ))
    (hd : (letI := inducedMetricSpace S.completion.metric; dist q j) < R * S.rho j) :
    ENNReal.ofReal 5 < distanceToBoundary W g q := by
  let _ := inducedMetricSpace S.completion.metric
  have hρ := S.rho_pos j.val
  have hpos : 0 < distanceToBoundary W g j :=
    lt_of_le_of_lt zero_le hj
  have hbcp := S.scale_spec.2.2.2.2 j.val hpos
  have hax : riemannianEDistOf S.completion.metric j q < ENNReal.ofReal (R * S.rho j) := by
    rw [inducedMetricSpace_hmetric S.completion.metric j q, dist_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt dist_nonneg hd)).mpr hd
  exact ofReal_lt_of_near_centre W g S.completion.metric S.completion.inner_le j q hρ
    (by norm_num) (by norm_num) (by linarith) hbcp hj hax

end BoundarySupplyCore

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

include C in
theorem source_buffered (hn : 32 * (1000000 * Δ) ≤ (n : ℝ)) :
    ∀ st, C.baseSource st ⊆ {p | ENNReal.ofReal 5 < distanceToBoundary W g p} := by
  obtain ⟨-, hΔ, -, -, -, -, -, -, -, h1Δ, -⟩ := C.std
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  intro st p hp
  fin_cases st
  · obtain ⟨j, q, rfl, hd, -⟩ := C.circle_source_loc hp
    have hj : j.1 ∈ S.family.circle.centres := (Set.Finite.mem_toFinset _).mp j.2
    have hD := (S.family.circle.centres_subset hj).1
    exact S.ofReal_five_lt_of_near_centre j.1 q hD (R := 200) (by nlinarith) hd
  · obtain ⟨j, q, rfl, hd, -⟩ := C.edge_source_loc hp
    have hj : j.1 ∈ S.family.edgeB.centres := (Set.Finite.mem_toFinset _).mp j.2
    have hD20 : ENNReal.ofReal 20 < distanceToBoundary W g j.1 :=
      S.family.edgeB.centres_subset hj
    have hD : ENNReal.ofReal 10 < distanceToBoundary W g j.1 :=
      lt_trans ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)) hD20
    exact S.ofReal_five_lt_of_near_centre j.1 q hD (R := 100 * Δ) (by nlinarith)
      (by convert hd using 1)
  · obtain ⟨j, q, rfl, hd, -⟩ := C.slim_source_loc hp
    have hj : j.1 ∈ S.family.slim.centres := (Set.Finite.mem_toFinset _).mp j.2
    have hD := (S.family.slim.centres_subset hj).1
    exact S.ofReal_five_lt_of_near_centre j.1 q hD (R := 1000000 * Δ) (by nlinarith)
      (by convert hd using 1)

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
end

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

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

theorem basesCore_source_buffered (hβ2 : β 2 ≤ 1 / 10000000) (hγ : γ ≤ 1 / 2)
    (hσ : σc ≤ 1 / 4) (hb : b ≤ 1 / (1000 * Δ)) (hn : 32 * (1000000 * Δ) ≤ (n : ℝ)) :
    ∀ st, (C.basesCore hβ2 hγ hσ hb).source st ⊆
      {p | ENNReal.ofReal 5 < distanceToBoundary W g p} :=
  C.source_buffered hn

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

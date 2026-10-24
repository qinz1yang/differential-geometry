import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimCutFacesBCF
import DifferentialGeometry.Topology.Manifold.OneManifold.CompactOneManifoldChoiceBCFApplications
import DifferentialGeometry.Topology.Manifold.OneManifold.GenericEndpointsInline
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimArcsBCF

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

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
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ}

namespace BoundarySlimChartIntervals

variable {Bs : Bases C} {ι : Type*} {At : GraphAtlas1 ι (Bs.base 2)}
  (Ki : BoundarySlimChartIntervals Bs At)

theorem endpoints_inline :
    (∀ r, At.param (Ki.chart r) (Ki.lo r) ≠ At.param (Ki.chart r) (Ki.hi r)) ∧
      ∀ r s, r ≠ s → ∀ p ∈ ({At.param (Ki.chart r) (Ki.lo r), At.param (Ki.chart r) (Ki.hi r)} :
          Set _), p ∉ ({At.param (Ki.chart s) (Ki.lo s), At.param (Ki.chart s) (Ki.hi s)} :
          Set _) := by
  have hinj := Ki.ends_distinct
  refine ⟨fun r h => ?_, fun r s hrs p hp hp' => ?_⟩
  · have := @hinj (r, false) (r, true) (by simpa using h)
    simp at this
  · have hp1 : ∃ x : Bool, p = At.param (Ki.chart r) (if x then Ki.hi r else Ki.lo r) := by
      rcases hp with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    have hp2 : ∃ y : Bool, p = At.param (Ki.chart s) (if y then Ki.hi s else Ki.lo s) := by
      rcases hp' with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    obtain ⟨x, hx⟩ := hp1
    obtain ⟨y, hy⟩ := hp2
    have := @hinj (r, x) (s, y) (hx.symm.trans hy)
    exact hrs (congrArg Prod.fst this)

end BoundarySlimChartIntervals

end DifferentialGeometry.Geometry.Collapse

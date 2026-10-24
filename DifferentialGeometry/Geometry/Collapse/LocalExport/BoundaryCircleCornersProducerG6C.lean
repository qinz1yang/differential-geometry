import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBCF01WholeV2bBCFApplications
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCircleCornersCornerCuspG6CApplications
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCircleCornersSlimCornerG6C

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
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryGaf02ChainE

variable (C : BoundaryGaf02ChainE DP Kj Ξ c cw bcut bder κ cadj)

theorem circleBaseCorners {Bs : Bases C.toChain}
    (WF : BoundaryWholeFiberSpecV2b C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs)
    (er : RelativeEdgeRestriction Kc) (hrem : Kc.remainder ⊆ Bs.source 0)
    (hsat : Kc.remainder =
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder))
    (hRP : Kc.edgePiece ∩ Kc.remainder ⊆ Kc.verticalFace) (hPe : IsClosed Kc.edgePiece) :
    CircleBaseCorners Kc := by
  refine C.circleBaseCorners_of_localDescription_rest5 WF Z hrd hrd4 hrdc hprem hθ Kc er
    hrem hsat hRP hPe fun y hy _ hne hz hc hv => ?_
  have hslim : ∀ ℓ : Kc.EdgeFaceLabel, Bs.fibre 0 y ⊆ Kc.edgeFaceSet ℓ →
      ∃ (j : Fin Kc.arcCount) (e : Bool),
        Bs.fibre 0 y ⊆ Kc.edgeFaceSet (Sum.inr (Sum.inr (j, e))) := by
    intro ℓ hℓ
    rcases ℓ with k | i | ⟨j, e⟩
    · exact absurd hℓ (hz k)
    · exact absurd hℓ (hc i)
    · exact ⟨j, e, hℓ⟩
  obtain ⟨j, e, hje⟩ : ∃ (j : Fin Kc.arcCount) (e : Bool),
      Bs.fibre 0 y ⊆ Kc.edgeFaceSet (Sum.inr (Sum.inr (j, e))) := by
    obtain ⟨f, hf⟩ := hne
    rw [mem_circleLabelsAt] at hf
    rcases f with ℓ | u
    · exact hslim ℓ hf
    · obtain ⟨ℓ, hℓ⟩ := hv hf
      exact hslim ℓ hℓ
  by_cases hV : Bs.fibre 0 y ⊆ Kc.verticalFace
  · exact C.slimCorner_localData WF Z hrd hrd4 hrdc hprem hθ Kc er hrem hsat hy hje hV
  · exact C.slimOnly_localData WF Z hrd hrd4 hrdc hprem hθ Kc hrem hsat hRP hPe hy hje hV

end BoundaryGaf02ChainE

end DifferentialGeometry.Geometry.Collapse

module

public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.Decomposition
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.WithBounds

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse.BoundaryCircle

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
  {M : BoundaryCompletion W g}
  {Bscale : BoundaryScale W g w Λ}
  {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM}
  {Φ : BoundaryStage.Slots P M F}
  {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryStage.AugmentedPlaneModel P M Bscale F Φ Γ Sg eg}
  {Kj : ℕ} {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  {C : BoundaryStage.WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj}

namespace BoundarySmoothWholeFiberSpec

theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStage.BoundarySmoothWholeFiberSpec.not_isBoundaryPoint_of_mem_source {Bs : BoundaryStage.Bases C.toChain}
    (WF : BoundaryStage.BoundarySmoothWholeFiberSpec C.toChain Bs) {st : Fin 3} {p : W.Carrier}
    (hp : p ∈ Bs.source st) : ¬ W.model.IsBoundaryPoint p := by
  intro hb
  have h5 : ENNReal.ofReal 5 < distanceToBoundary W g p := WF.source_buffered st hp
  have hle : distanceToBoundary W g p ≤ riemannianEDistOf g p p :=
    iInf_le (fun q : W.model.boundary W.Carrier => riemannianEDistOf g p q) ⟨p, hb⟩
  rw [riemannianEDistOf_self] at hle
  exact ENNReal.not_lt_zero (h5.trans_le hle)

end BoundarySmoothWholeFiberSpec

end DifferentialGeometry.Geometry.Collapse.BoundaryCircle

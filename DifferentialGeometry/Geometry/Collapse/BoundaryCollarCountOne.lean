module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceAugmented

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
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

private theorem fin_eq_of_count_one_STR {k : ℕ} (h : k = 1) (i j : Fin k) : i = j := by
  subst k
  exact Subsingleton.elim i j

theorem separatedCollarZero_of_count_eq_one {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
    {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
    {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ} {n : ℕ}
    {B : NearlyCuspidalBoundary W g K δn}
    {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
    (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      ζ Λz W g δn n B oM)
    (hc : B.count = 1) : S.SeparatedCollarZero := by
  rcases S.labelledWholeProduct_or_separatedCollarZero with ⟨i, j, hij, -⟩ | h
  · exfalso
    have hcount : S.boundaryCollar.cusp.count = 1 :=
      (congrArg (fun c => c.count) S.cusp_eq).trans hc
    exact hij (fin_eq_of_count_one_STR hcount i j)
  · exact h

theorem separatedCollarZero_of_count_eq_one_supply {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
    {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
    {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
    {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ} {n : ℕ}
    {B : NearlyCuspidalBoundary W g K δn}
    {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
    (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      ζ Λz θ W g δn n B oM)
    (hc : B.count = 1) : S.SeparatedCollarZero :=
  separatedCollarZero_of_count_eq_one S.toBoundarySupplyCore hc

end DifferentialGeometry.Geometry.Collapse

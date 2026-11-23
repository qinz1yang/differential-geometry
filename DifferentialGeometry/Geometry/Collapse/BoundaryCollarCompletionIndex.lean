module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspPhysical
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspRequest
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeFamilyCentreClosure
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLocalChartFamilyWithRankBound
public import DifferentialGeometry.Geometry.Collapse.BoundaryCollarCompletionCore

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

theorem BoundaryCollarCompletion.mono_index {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {A : ℝ → ℝ} {δn : ℝ}
    {B : NearlyCuspidalBoundary W g K δn} {idx idx' Λ w : ℝ} {β : ℕ → ℝ}
    {Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λ' βd εN : ℝ}
    (hup : ∀ ρ : W.Carrier → ℝ, (∀ p, 0 < ρ p) →
      (∀ p, ρ p < 2 * firstVolumeScale g p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) →
      ∀ p, 0 < distanceToBoundary W g p →
        idx' * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
          (distanceToBoundary W g p).toReal / ρ p)
    (h : BoundaryCollarCompletion W g K A δn B idx Λ w β Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ
      εr e T V vs ζ Λ' βd εN) :
    BoundaryCollarCompletion W g K A δn B idx' Λ w β Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λ' βd εN := by
  obtain ⟨P, hP, hδn, ρ, hρpos, hsm, hlip, hlc, hcol, h1, h2, h3, h4, h5, -, hrest⟩ := h
  exact ⟨P, hP, hδn, ρ, hρpos, hsm, hlip, hlc, hcol, h1, h2, h3, h4, h5,
    hup ρ hρpos (fun p => (hlc p).2), hrest⟩

end DifferentialGeometry.Geometry.Collapse

module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortCircleTable
public import DifferentialGeometry.Geometry.Collapse.BoundaryChainThresholdExistenceFromCirclePlane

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
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

theorem exists_validBoundaryChainThresholds
    {ν : ℝ} {Γ Sg eg : Fin 3 → ℝ} (hΓ : ∀ j, 0 < Γ j) (hΓ1 : ∀ j, Γ j < 1)
    (hsg : ∀ j, 0 < Sg j) (hsgΓ : ∀ j, Sg j < Γ j / 250)
    (hsgC0 : Sg 0 < Γ 0 ^ 3 / (125 * (tcpGraphConst + 2 * bmConst)))
    (hsgC1 : Sg 1 < Γ 1 ^ 3 / (125 * (egpGraphConst + 2 * bmConst)))
    (hsgC2 : Sg 2 < Γ 2 ^ 3 / (125 * (sgpGraphBound + 2 * bmConst)))
    (heg : ∀ j, 0 < eg j) (heg1 : ∀ j, eg j < 1 / 100) (hegΓ : ∀ j, eg j < Γ j * Sg j / 100)
    (hν : 0 < ν) (hν3 : 3 * ν ≤ threeSplittingExclusionThreshold.{0, 0}) :
    ∃ χ : BoundaryChainThresholds, χ.ν = ν ∧ validBoundaryChainThresholds Γ Sg eg χ :=
  exists_validBoundaryChainThresholds_of_circlePort
    (fun {ν' Γ' sg' eg'} hΓ' _ hsg' hsgΓ' _ heg' heg1' _ hν' hν1' =>
      @port_circle_interior_table ν' Γ' sg' eg' hΓ' hsg' hsgΓ' heg' heg1' hν' hν1')
    hΓ hΓ1 hsg hsgΓ
    hsgC0 hsgC1 hsgC2 heg heg1 hegΓ hν hν3

end DifferentialGeometry.Geometry.Collapse

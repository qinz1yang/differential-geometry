module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RoundFlowMixedJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniversalDerivativesJet
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniversalScalarDifferentialBounds

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Neck

public section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood CanonicalNeighborhood
open scoped _root_.DifferentialGeometry.Manifold ContDiff

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

theorem exists_scalarDifferentialBounds :
    ∃ η : ℝ, 1 ≤ η ∧
      ∀ (kappa : ℝ) (F : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ancientTimeInterval),
        IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa F → ScalarDifferentialBounds F η := by
  obtain ⟨C₀, _, h00⟩ := exists_universal_mixed_jet_bound_of_round.{u} 0 0
  obtain ⟨C₁, _, h10⟩ := exists_universal_mixed_jet_bound_of_round.{u} 1 0
  obtain ⟨C₂, _, h20⟩ := exists_universal_mixed_jet_bound_of_round.{u} 2 0
  exact exists_universal_scalarDifferentialBounds h00 h10 h20

theorem ancientKappa_scalar_scale_comparison_universal :
    ∃ η : ℝ, 1 ≤ η ∧
      ∀ (kappa : ℝ) (F : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ancientTimeInterval),
        IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa F → ∀ t ≤ (0 : ℝ),
          (∀ x y : F.M, riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.metric t) x y ≤
              ENNReal.ofReal (η⁻¹ / Real.sqrt (F.S.scalar t x)) →
            4 / 9 * F.S.scalar t x ≤ F.S.scalar t y ∧
              F.S.scalar t y ≤ 4 * F.S.scalar t x) ∧
          (∀ x : F.M, ∀ s ∈ Icc (t - (2 * η * F.S.scalar t x)⁻¹) t,
            2 / 3 * F.S.scalar t x ≤ F.S.scalar s x ∧
              F.S.scalar s x ≤ F.S.scalar t x) := by
  obtain ⟨C₀, _, h00⟩ := exists_universal_mixed_jet_bound_of_round.{u} 0 0
  obtain ⟨C₁, _, h10⟩ := exists_universal_mixed_jet_bound_of_round.{u} 1 0
  obtain ⟨C₂, _, h20⟩ := exists_universal_mixed_jet_bound_of_round.{u} 2 0
  exact ancientKappa_scalar_scale_comparison_of_universal h00 h10 h20

theorem exists_kappa_universal_derivatives (a b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ kappa : ℝ, 0 < kappa →
      ∀ P : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ancientTimeInterval,
        IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa P → PointedFlowScalarAtBase P 1 →
        ∀ J : MixedCurvatureJet P.S ancientTimeInterval, J.norm a b 0 P.basepoint ≤ C := by
  obtain ⟨C₁, _, hround⟩ := exists_round_mixed_jet_bound.{u} a b
  exact exists_kappa_universal_derivatives_of_round a b hround

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

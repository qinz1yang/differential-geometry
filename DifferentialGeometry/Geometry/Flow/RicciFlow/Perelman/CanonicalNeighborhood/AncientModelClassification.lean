module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalToleranceMonotone
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RoundBackwardSpaceForm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniversalKappaConstant.Defs
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

public section

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff ENNReal Topology

universe u uE uH

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.CheegerGromovCompactness

theorem isAncientKappaSolution_of_kappa_le
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {F : PointedFlowData.{u, uE, uH} (I := I) D}
    {kappa kappa' : ℝ} (hF : IsAncientKappaSolution (I := I) kappa F)
    (hpos : 0 < kappa') (hle : kappa' ≤ kappa) :
    IsAncientKappaSolution (I := I) kappa' F := by
  refine
    { kappa_pos := hpos
      carrier_eq := hF.carrier_eq
      regular_eq := hF.regular_eq
      connected := hF.connected
      complete := hF.complete
      nonnegativeCurvatureOperator := hF.nonnegativeCurvatureOperator
      globalScalarBound := hF.globalScalarBound
      noncollapsed := ?_
      notFlat := hF.notFlat }
  intro time B hB
  exact ⟨hpos, (mul_le_mul' (ENNReal.ofReal_le_ofReal hle) le_rfl).trans
    (hF.noncollapsed time B hB).2⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

theorem kappaUniformCanonicalClassification_of_ancientModelClassification
    (hgap : ∀ (kappa : ℝ), 0 < kappa →
      ∀ P : PointedFlowData.{u, 0, 0} Topology.Manifold.ThreeSpaceModel ancientTimeInterval,
        IsAncientKappaSolution (I := Topology.Manifold.ThreeSpaceModel) kappa P →
          IsShrinkingSphericalSpaceFormFlow (I := Topology.Manifold.ThreeSpaceModel) P ∨
            IsAncientKappaSolution (I := Topology.Manifold.ThreeSpaceModel) universalKappaConstant P)
    (hclass : ∀ eps : ℝ, 0 < eps → eps ≤ 1 / 44 →
      ∃ C1 C2 : ℝ, 1 ≤ C1 ∧ 1 ≤ C2 ∧
        ∀ P : PointedFlowData.{u, 0, 0} Topology.Manifold.ThreeSpaceModel ancientTimeInterval,
          (IsShrinkingSphericalSpaceFormFlow (I := Topology.Manifold.ThreeSpaceModel) P ∨
            IsAncientKappaSolution (I := Topology.Manifold.ThreeSpaceModel) universalKappaConstant P) →
          PointedFlowScalarAtBase (I := Topology.Manifold.ThreeSpaceModel) P 1 →
            Nonempty (CanonicalWitness P.S ancientTimeInterval (eps / 2) C1 C2 P.basepoint 0))
    (htransfer : ∀ (eps C1 C2 kappa delta : ℝ)
      (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
      [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
      (D : RealTimeInterval) (S : SolutionFamily (I := Topology.Manifold.ThreeSpaceModel) (M := M)),
      IsSolutionOn S D → ∀ (x : M) (t : ℝ),
      Set.Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular → ∀ (W : WindowedModelWitness delta kappa S D x t),
      Nonempty (CanonicalWitness W.model.S (DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.ancientTimeInterval) (eps / 2) C1 C2 W.model.basepoint 0) →
        Nonempty (CanonicalWitness S D (eps / 2) C1 C2 x t)) :
    kappaUniformCanonicalClassification.{u} := by
  intro eps heps heps44
  obtain ⟨C1, C2, hC1, hC2, hmain⟩ := hclass eps heps heps44
  refine ⟨C1, C2, hC1, hC2, fun kappa hkappa => ?_⟩
  refine ⟨1 / 2, by norm_num, by norm_num, fun M _ _ _ _ _ D S hS o x t hreg hw => ?_⟩
  obtain ⟨W, _oN, _hO⟩ := hw
  exact htransfer eps C1 C2 kappa (1 / 2) M D S hS x t hreg W
    (hmain W.model (hgap kappa hkappa W.model W.model_ancient) W.model_scalar_base)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.DiagonalCapMetric
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.DiagonalLocalCap
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.DiagonalCapMetric

public section


open DifferentialGeometry.Geometry.Metric (exists_diagonal_quotient_ball_slab_sandwich)

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]

theorem exists_localCap_diagonal_shrinking_model
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (d : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ₘ⟮Neck.CylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ M)
    (hmetric : ∀ t : ℝ, ∀ ht : t ≤ 0,
      localPullMetric (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric t) d) DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap
        DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph =
          Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num)))
    {eps : ℝ} (heps : 0 < eps) (hsmall : eps < 1 / 11) (p : Neck.Cylinder) (H : ℝ) :
    ∃ L r : ℝ, eps⁻¹ < L ∧ |p.2| < L ∧ 1 ≤ r ∧
      let U := d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-(L + 1)) (L + 1)))
      ∃ cap : LocalCap S Neck.ancientTimeInterval eps (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p)) 0 U,
        cap.core.carrier = d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-L) L)) ∧
        cap.tube = d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc L (L + 1))) ∧
        (∀ z : Neck.Cylinder, cap.tubeMap z = d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z.1, L + z.2))) ∧
        cap.chain.count = 1 ∧
        (∀ i, cap.chain.centers i = d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (p.1, L)) ∧
          (∀ z : Neck.Cylinder, (cap.chain.necks i).map z =
            d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z.1, z.2 + L))) ∧
          cap.chain.lo i = 0 ∧ cap.chain.hi i = 1) ∧
        S.scalar 0 (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p)) = 1 ∧
        riemannianBallOf (S.metric 0) (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p)) r ⊆ U ∧
        U ⊆ riemannianBallOf (S.metric 0) (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p)) (2 * r) ∧
        ∀ y ∈ cap.tube, max 10000 H < Neck.metricDistance (S.metric 0)
          (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p)) y := by
  have hstatic := pullbackMetric_diagonal_at_zero S d hmetric
  obtain ⟨L, hpL, hmargin, hsandwich⟩ :=
    exists_diagonal_quotient_ball_slab_sandwich (S.metric 0) d hstatic p
      (max H eps⁻¹)
  have hLeps : eps⁻¹ < L := by
    have hbig : eps⁻¹ ≤ max 10000 (max H eps⁻¹) := (le_max_right _ _).trans (le_max_right _ _)
    linarith [abs_nonneg p.2]
  obtain ⟨R, r, hR, _hLR, hr, hinner, houter, hdepth⟩ := hsandwich 1 zero_lt_one
  subst R
  obtain ⟨cap, hcore, htube, htubemap, hcount, hchain⟩ :=
    exists_localCap_diagonal_slab S d hmetric heps hsmall p L hpL hLeps.le
  refine ⟨L, r, hLeps, hpL, hr, cap, hcore, htube, htubemap, hcount, hchain,
    scalar_eq_one_of_diagonal_shrinking_model S d hmetric _, hinner, houter, ?_⟩
  intro y hy
  apply lt_of_le_of_lt (max_le_max le_rfl (le_max_left H eps⁻¹))
  exact hdepth y (htube ▸ hy)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

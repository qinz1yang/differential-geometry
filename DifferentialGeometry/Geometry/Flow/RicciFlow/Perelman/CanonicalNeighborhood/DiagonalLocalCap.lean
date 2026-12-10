module

public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.DiagonalModelChain
public import DifferentialGeometry.Geometry.Neck.CompactDomain
public import DifferentialGeometry.Topology.ThreeManifold.ProjectiveCapGluing

public section


set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]

theorem exists_localCap_diagonal_slab
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (d : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ₘ⟮Neck.CylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ M)
    (hmetric : ∀ t : ℝ, ∀ ht : t ≤ 0,
      localPullMetric (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric t) d) DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap
        DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph =
          Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num)))
    {eps : ℝ} (heps : 0 < eps) (hsmall : eps < 1 / 11)
    (p : Neck.Cylinder) (L : ℝ) (hp : |p.2| < L) (hL : eps⁻¹ ≤ L) :
    let U := d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-(L + 1)) (L + 1)))
    ∃ cap : LocalCap S Neck.ancientTimeInterval eps (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p)) 0 U,
      cap.core.carrier = d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-L) L)) ∧
      cap.tube = d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc L (L + 1))) ∧
      (∀ z : Neck.Cylinder, cap.tubeMap z = d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z.1, L + z.2))) ∧
      cap.chain.count = 1 ∧ ∀ i,
        cap.chain.centers i = d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (p.1, L)) ∧
        (∀ z : Neck.Cylinder, (cap.chain.necks i).map z =
          d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z.1, z.2 + L))) ∧
        cap.chain.lo i = 0 ∧ cap.chain.hi i = 1 := by
  intro U
  have hwidth : (L + 1) - L < eps⁻¹ := by
    have heps1 : eps < 1 := hsmall.trans (by norm_num)
    have hi : 1 < eps⁻¹ := (one_lt_inv₀ heps).mpr heps1
    simpa only [add_sub_cancel_left] using hi
  obtain ⟨K, tube, hK, ⟨core⟩, hpK, hKU, hmap, hdom, himage, hin, hout, hunion,
      hoverlap, hfront, hdisjoint⟩ := DifferentialGeometry.Topology.ThreeManifold.exists_compact_domain_diagonal_slab_with_cap_core_and_collar d p hp
        (lt_add_one L)
  obtain ⟨nk, _hcenter, _hsource, hneckmap, chain, hcount, hchain⟩ :=
    exists_orderedNeckChain_diagonal_tube S d hmetric heps hsmall p.1 L (L + 1) hL
      (lt_add_one L) hwidth
  have htube_result : ∀ z : Neck.Cylinder,
      tube z = d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z.1, L + z.2)) := by
    intro z
    simpa only [add_sub_cancel_left, one_mul] using hmap z
  have hchain_result : ∀ i,
      chain.centers i = d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (p.1, L)) ∧
      (∀ z : Neck.Cylinder, (chain.necks i).map z =
        d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z.1, z.2 + L))) ∧
      chain.lo i = 0 ∧ chain.hi i = 1 := by
    intro i
    obtain ⟨hc, hm, hlo, hhi⟩ := hchain i
    have hmap_eq : ∀ z : Neck.Cylinder, (chain.necks i).map z = nk.map z :=
      fun z => congrArg (fun e => e z) hm
    refine ⟨hc, fun z => (hmap_eq z).trans (hneckmap z), hlo, ?_⟩
    simpa only [add_sub_cancel_left] using hhi
  let V := d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc L (L + 1)))
  let cap : LocalCap S Neck.ancientTimeInterval eps (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p)) 0 U := {
    core := K
    core_inside := hKU
    center_inside := hpK
    coreModel := core
    tube := V
    tubeMap := tube
    tube_domain := hdom
    tube_eq := himage
    union_eq := by dsimp only [V]; rw [← himage]; exact hunion.symm
    overlap_eq := by dsimp only [V]; rw [← himage]; exact hoverlap
    inner_boundary := hin
    outer_boundary := hout
    boundary_eq := by dsimp only [V]; rw [← himage]; exact hfront
    boundaries_disjoint := hdisjoint
    chain := chain
    coreBoundaryMap := fun z => tube (z, 0)
    core_boundary_eq := fun _ => rfl }
  exact ⟨cap, hK, rfl, htube_result, hcount, hchain_result⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.DiagonalTranslatedNeck
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckSlabChain

public section


set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem exists_orderedNeckChain_diagonal_tube
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (d : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ₘ⟮Neck.CylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ M)
    (hmetric : ∀ t : ℝ, ∀ ht : t ≤ 0,
      localPullMetric (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric t) d) DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap
        DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph =
          Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num)))
    {eps : ℝ} (heps : 0 < eps) (hsmall : eps < 1 / 11)
    (p : Sphere 2) (L R : ℝ) (hL : eps⁻¹ ≤ L) (hLR : L < R) (hwidth : R - L < eps⁻¹) :
    ∃ nk : StrongNeck S Neck.ancientTimeInterval eps (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (p, L))) 0,
      nk.center = p ∧ nk.map.source = univ ×ˢ Ioi (-L) ∧
      (∀ z : Neck.Cylinder, nk.map z = d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z.1, z.2 + L))) ∧
      ∃ chain : OrderedNeckChain S Neck.ancientTimeInterval eps 0 (d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc L R))),
        chain.count = 1 ∧ ∀ i, chain.centers i = d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (p, L)) ∧
          (chain.necks i).map = nk.map ∧ chain.lo i = 0 ∧ chain.hi i = R - L := by
  obtain ⟨nk, hcenter, hsource, hmap⟩ := exists_strongNeck_diagonal_projection_translate
    S d hmetric heps hsmall p L hL
  refine ⟨nk, hcenter, hsource, hmap, ?_⟩
  have himage : nk.map '' (univ ×ˢ Icc (0 : ℝ) (R - L)) =
      d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc L R)) := by
    apply Set.ext
    intro y
    constructor
    · rintro ⟨⟨z, s⟩, ⟨_, hs⟩, rfl⟩
      exact ⟨DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z, s + L),
        ⟨(z, s + L), ⟨mem_univ _, le_add_of_nonneg_left hs.1,
          le_sub_iff_add_le.mp hs.2⟩, rfl⟩,
        (hmap (z, s)).symm⟩
    · rintro ⟨x, ⟨⟨z, s⟩, ⟨_, hs⟩, rfl⟩, rfl⟩
      refine ⟨(z, s - L), ⟨mem_univ _, sub_nonneg.mpr hs.1,
        sub_le_sub_right hs.2 L⟩, ?_⟩
      exact (hmap (z, s - L)).trans
        (congrArg (fun t : ℝ => d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z, t)))
          (sub_add_cancel s L))
  exact Eq.ndrec
    (motive := fun U : Set M =>
      ∃ chain : OrderedNeckChain S Neck.ancientTimeInterval eps 0 U,
        chain.count = 1 ∧ ∀ i, chain.centers i = d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (p, L)) ∧
          (chain.necks i).map = nk.map ∧ chain.lo i = 0 ∧ chain.hi i = R - L)
    ⟨OrderedNeckChain.singleInterval nk (sub_pos.mpr hLR)
      (neg_neg_of_pos (inv_pos.mpr heps)) hwidth, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩ himage

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

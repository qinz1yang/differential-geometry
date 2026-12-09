module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.DiagonalTranslatedNeck
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckSlabChain

public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open Surgery.Topology
open KappaSolutions

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem exists_orderedNeckChain_diagonal_tube
    (S : SolutionFamily (I := Topology.Manifold.ThreeSpaceModel) (M := M))
    (d : Geometry.CylinderDiagonalQuotient ≃ₘ⟮Neck.CylinderModel, Topology.Manifold.ThreeSpaceModel⟯ M)
    (hmetric : ∀ t : ℝ, ∀ ht : t ≤ 0,
      localPullMetric (Diffeomorph.pullbackMetricCross (S.metric t) d) cylinderDiagonalQuotientMap
        cylinderDiagonalQuotientMap_isLocalDiffeomorph =
          Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num)))
    {eps : ℝ} (heps : 0 < eps) (hsmall : eps < 1 / 11)
    (p : Sphere 2) (L R : ℝ) (hL : eps⁻¹ ≤ L) (hLR : L < R) (hwidth : R - L < eps⁻¹) :
    ∃ nk : StrongNeck S ancientTimeInterval eps (d (cylinderDiagonalQuotientMap (p, L))) 0,
      nk.center = p ∧ nk.map.source = univ ×ˢ Ioi (-L) ∧
      (∀ z : Neck.Cylinder, nk.map z = d (cylinderDiagonalQuotientMap (z.1, z.2 + L))) ∧
      ∃ chain : OrderedNeckChain S ancientTimeInterval eps 0 (d '' (cylinderDiagonalQuotientMap '' (univ ×ˢ Icc L R))),
        chain.count = 1 ∧ ∀ i, chain.centers i = d (cylinderDiagonalQuotientMap (p, L)) ∧
          (chain.necks i).map = nk.map ∧ chain.lo i = 0 ∧ chain.hi i = R - L := by
  obtain ⟨nk, hcenter, hsource, hmap⟩ := exists_strongNeck_diagonal_projection_translate
    S d hmetric heps hsmall p L hL
  refine ⟨nk, hcenter, hsource, hmap, ?_⟩
  have himage : nk.map '' (univ ×ˢ Icc (0 : ℝ) (R - L)) =
      d '' (cylinderDiagonalQuotientMap '' (univ ×ˢ Icc L R)) := by
    apply Set.ext
    intro y
    constructor
    · rintro ⟨⟨z, s⟩, ⟨_, hs⟩, rfl⟩
      exact ⟨cylinderDiagonalQuotientMap (z, s + L),
        ⟨(z, s + L), ⟨mem_univ _, le_add_of_nonneg_left hs.1,
          le_sub_iff_add_le.mp hs.2⟩, rfl⟩,
        (hmap (z, s)).symm⟩
    · rintro ⟨x, ⟨⟨z, s⟩, ⟨_, hs⟩, rfl⟩, rfl⟩
      refine ⟨(z, s - L), ⟨mem_univ _, sub_nonneg.mpr hs.1,
        sub_le_sub_right hs.2 L⟩, ?_⟩
      exact (hmap (z, s - L)).trans
        (congrArg (fun t : ℝ => d (cylinderDiagonalQuotientMap (z, t)))
          (sub_add_cancel s L))
  exact Eq.ndrec
    (motive := fun U : Set M =>
      ∃ chain : OrderedNeckChain S ancientTimeInterval eps 0 U,
        chain.count = 1 ∧ ∀ i, chain.centers i = d (cylinderDiagonalQuotientMap (p, L)) ∧
          (chain.necks i).map = nk.map ∧ chain.lo i = 0 ∧ chain.hi i = R - L)
    ⟨OrderedNeckChain.singleInterval nk (sub_pos.mpr hLR)
      (neg_neg_of_pos (inv_pos.mpr heps)) hwidth, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩ himage

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

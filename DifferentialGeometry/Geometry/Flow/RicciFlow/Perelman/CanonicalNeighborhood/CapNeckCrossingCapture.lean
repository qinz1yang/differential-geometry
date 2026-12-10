module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalCapCollar
public import DifferentialGeometry.Topology.ThreeManifold.CapCoreAbsorption
public import DifferentialGeometry.Topology.Diffeomorph.FiberwiseAffine
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.BallComplementCylinder
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.CapCylinder
public import DifferentialGeometry.Topology.OpenPartialHomeomorph.CapFilling
public import DifferentialGeometry.Topology.ThreeManifold.CapCore
public import DifferentialGeometry.Analysis.Calculus.SecondDifference
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry.Defs
public import DifferentialGeometry.Geometry.Neck.FrontierGraphAnnulus
public import DifferentialGeometry.Geometry.Neck.SpatialLevelGraph
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialNeckLocalTransport
public import DifferentialGeometry.Geometry.Neck.FrontierBandCapture

public section

noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

theorem exists_cap_inner_boundary_graph_at_neck_crossing_tolerance :
    ∃ eta : ℝ, 0 < eta ∧ ∀ eps : ℝ, eps ≤ eta →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
        (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
        (epsc C1 C2 t : ℝ) (x p : M)
        (witness : CanonicalWitness S D epsc C1 C2 x t), witness.capTubeHasNeckChart eps →
        ∀ (cap : LocalCap S D epsc x t witness.domain.carrier)
          (depth : ∀ z ∈ cap.tube,
            10000 / Real.sqrt (S.scalar t x) ≤ DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) x z),
          witness.alternative = CanonicalAlternative.cap cap depth →
          ∀ (nk : Geometry.Neck.SpatialNeck (S.metric t) eps p) (u v : Sphere 2) (a : ℝ),
            |a| ≤ 4 → nk.map (u, a) = cap.tubeMap (v, 0) →
            ∃ (q : M) (tube : StrongNeck S D eps q t)
              (eta : Sphere 2 ≃ₘ⟮DifferentialGeometry.Geometry.Neck.SphereModel, DifferentialGeometry.Geometry.Neck.SphereModel⟯ Sphere 2) (f : Sphere 2 → ℝ),
              (∀ z, tube.map z = cap.tubeMap z) ∧ ContMDiff DifferentialGeometry.Geometry.Neck.SphereModel 𝓘(ℝ) ∞ f ∧
              (∀ z, |f z - a| < 1 / 10) ∧ f u = a ∧
              (∀ z, (z, f z) ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ∧
              (∀ z, nk.map (z, f z) = cap.tubeMap (eta z, 0)) ∧
              frontier cap.core.carrier = range (fun z : Sphere 2 => nk.map (z, f z)) := by
  obtain ⟨eta, heta, hgraph⟩ := Geometry.Neck.exists_spatial_neck_level_graph_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ _ D S epsc C1 C2 t x p witness hchart cap depth htag nk u v a ha hcross
  obtain ⟨q, tube, hmap⟩ := hchart cap depth htag
  have hcross' : tube.toSpatialNeck.map (v, 0) = nk.map (u, a) :=
    (hmap (v, 0)).symm.trans hcross.symm
  obtain ⟨eta, f, hf, hsmall, hpoint, hmem, heq⟩ :=
    hgraph eps heps M (S.metric t) q p tube.toSpatialNeck nk v u 0 a
      (by norm_num) ha hcross'
  refine ⟨q, tube, eta, f, fun z => (hmap z).symm, hf, hsmall, hpoint, hmem,
    fun z => (heq z).trans (hmap (eta z, 0)).symm, ?_⟩
  rw [← cap.inner_boundary]
  ext y
  constructor
  · rintro ⟨⟨z, b⟩, ⟨_, hb⟩, hz⟩
    have hb0 : b = 0 := hb
    subst b
    refine ⟨eta.symm z, ?_⟩
    have hh := (heq (eta.symm z)).trans (hmap (eta (eta.symm z), 0)).symm
    rw [eta.apply_symm_apply] at hh
    exact hh.trans hz
  · rintro ⟨z, hz⟩
    exact ⟨(eta z, 0), ⟨mem_univ _, rfl⟩,
      ((heq z).trans (hmap (eta z, 0)).symm).symm.trans hz⟩

theorem exists_cap_inner_boundary_to_cut_neck_level_annulus_tolerance :
    ∃ eta : ℝ, 0 < eta ∧ ∀ eps : ℝ, eps ≤ eta →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
        (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
        (epsc C1 C2 t : ℝ) (x p : M)
        (witness : CanonicalWitness S D epsc C1 C2 x t), witness.capTubeHasNeckChart eps →
        ∀ (cap : LocalCap S D epsc x t witness.domain.carrier)
          (depth : ∀ z ∈ cap.tube,
            10000 / Real.sqrt (S.scalar t x) ≤ DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) x z),
          witness.alternative = CanonicalAlternative.cap cap depth →
          ∀ (nk : Geometry.Neck.SpatialNeck (S.metric t) eps p) (u v : Sphere 2) (a : ℝ),
            |a| ≤ 1 → nk.map (u, a) = cap.tubeMap (v, 0) →
            ∃ (b : ℝ) (eta : Sphere 2 ≃ₘ⟮DifferentialGeometry.Geometry.Neck.SphereModel, DifferentialGeometry.Geometry.Neck.SphereModel⟯ Sphere 2)
              (f : Sphere 2 → ℝ) (A : PartialDiffeomorph Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Geometry.Neck.Cylinder M ∞),
              (b = -2 ∨ b = 2) ∧ ContMDiff DifferentialGeometry.Geometry.Neck.SphereModel 𝓘(ℝ) ∞ f ∧
              (∀ z, |f z - a| < 1 / 10) ∧ f u = a ∧
              univ ×ˢ Icc (0 : ℝ) 1 ⊆ A.source ∧
              (∀ z t, A (z, t) = nk.map (z, f z + (b - f z) * t)) ∧
              (∀ z, A (z, 0) = cap.tubeMap (eta z, 0)) ∧
              (∀ z, A (z, 1) = nk.map (z, b)) ∧
              IsCompact (A '' (univ ×ˢ Icc (0 : ℝ) 1)) ∧
              A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ cap.core.carrier = frontier cap.core.carrier ∧
              Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore (cap.core.carrier ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1))) ∧
              IsCompact (cap.core.carrier ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1)) ∧
              closure (interior (cap.core.carrier ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1))) =
                cap.core.carrier ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
              frontier (cap.core.carrier ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1)) =
                range (fun z : Sphere 2 => nk.map (z, b)) := by
  obtain ⟨eta, heta, hgraph⟩ := exists_cap_inner_boundary_graph_at_neck_crossing_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ _ D S epsc C1 C2 t x p witness hchart cap depth htag nk u v a ha hcross
  obtain ⟨q, tube, _, f, _, hf, hsmall, hpoint, _, hmap, hfront⟩ :=
    hgraph eps heps M D S epsc C1 C2 t x p witness hchart cap depth htag nk u v a
      (ha.trans (by norm_num)) hcross
  have hfsmall (z : Sphere 2) : |f z| < 11 / 10 := by
    rw [abs_lt]
    constructor <;> linarith [(abs_lt.mp (hsmall z)).1, (abs_lt.mp (hsmall z)).2,
      (abs_le.mp ha).1, (abs_le.mp ha).2]
  obtain ⟨b, A, hb, hA, hformula, hzero, hone, hcompact, hinter, hreg, hnew⟩ :=
    nk.exists_outward_annulus_of_core_frontier_graph cap.core.regular_closed f hf hfsmall hfront
  have hAf : frontier cap.core.carrier = range (fun z : Sphere 2 => A (z, 0)) := by
    simpa only [hzero] using hfront
  have hside (z : Sphere 2) (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
      (hm : A (z, a) ∈ cap.core.carrier) : a = 0 := by
    have hx : A (z, a) ∈ frontier cap.core.carrier :=
      hinter ▸ ⟨⟨(z, a), ⟨mem_univ _, ha⟩, rfl⟩, hm⟩
    obtain ⟨v, hv⟩ := hAf ▸ hx
    have he := A.toPartialEquiv.injOn (hA ⟨mem_univ _, by norm_num⟩) (hA ⟨mem_univ _, ha⟩) hv
    exact (congrArg Prod.snd he).symm
  have hmodel := DifferentialGeometry.Topology.ThreeManifold.CapCore.nonempty_union_cylinder cap.coreModel A hA hAf hside
  exact ⟨b, _, f, A, hb, hf, hsmall, hpoint, hA, hformula,
    fun z => (hzero z).trans (hmap z), hone, hcompact, hinter, hmodel,
    cap.core.compact.union hcompact, hreg, hnew⟩

theorem exists_cap_inner_boundary_to_cut_neck_level_annulus_and_capture_tolerance :
    ∃ eta : ℝ, 0 < eta ∧ ∀ eps : ℝ, eps ≤ eta →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
        (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
        (epsc C1 C2 t : ℝ) (x p : M)
        (witness : CanonicalWitness S D epsc C1 C2 x t), witness.capTubeHasNeckChart eps →
        ∀ (cap : LocalCap S D epsc x t witness.domain.carrier)
          (depth : ∀ z ∈ cap.tube,
            10000 / Real.sqrt (S.scalar t x) ≤ DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) x z),
          witness.alternative = CanonicalAlternative.cap cap depth →
          ∀ (nk : Geometry.Neck.SpatialNeck (S.metric t) eps p) (u v : Sphere 2) (a : ℝ),
            |a| ≤ 1 → nk.map (u, a) = cap.tubeMap (v, 0) →
            ∃ (b : ℝ) (eta : Sphere 2 ≃ₘ⟮DifferentialGeometry.Geometry.Neck.SphereModel, DifferentialGeometry.Geometry.Neck.SphereModel⟯ Sphere 2)
              (f : Sphere 2 → ℝ) (A : PartialDiffeomorph Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Geometry.Neck.Cylinder M ∞),
              (b = -2 ∨ b = 2) ∧ ContMDiff DifferentialGeometry.Geometry.Neck.SphereModel 𝓘(ℝ) ∞ f ∧
              (∀ z, |f z - a| < 1 / 10) ∧ f u = a ∧
              univ ×ˢ Icc (0 : ℝ) 1 ⊆ A.source ∧
              (∀ z t, A (z, t) = nk.map (z, f z + (b - f z) * t)) ∧
              (∀ z, A (z, 0) = cap.tubeMap (eta z, 0)) ∧
              (∀ z, A (z, 1) = nk.map (z, b)) ∧
              IsCompact (A '' (univ ×ˢ Icc (0 : ℝ) 1)) ∧
              A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ cap.core.carrier = frontier cap.core.carrier ∧
              nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1) ⊆
                interior (cap.core.carrier ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1)) ∧
              Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore (cap.core.carrier ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1))) ∧
              IsCompact (cap.core.carrier ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1)) ∧
              closure (interior (cap.core.carrier ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1))) =
                cap.core.carrier ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
              frontier (cap.core.carrier ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1)) =
                range (fun z : Sphere 2 => nk.map (z, b)) := by
  obtain ⟨eta, heta, hstep⟩ := exists_cap_inner_boundary_to_cut_neck_level_annulus_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ _ D S epsc C1 C2 t x p witness hchart cap depth htag nk u v a ha hcross
  obtain ⟨b, e, f, A, hb, hf, hsmall, hpoint, hA, hformula, hzero, hone, hcompact,
    hinter, hmodel, hK, hreg, hfront⟩ :=
    hstep eps heps M D S epsc C1 C2 t x p witness hchart cap depth htag nk u v a ha hcross
  have hcontact : nk.map (u, a) ∈ cap.core.carrier := by
    rw [hcross]
    apply cap.core.compact.isClosed.frontier_subset
    rw [← cap.inner_boundary]
    exact ⟨(v, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  have hcapture := nk.closed_unit_band_subset_interior_of_frontier_level_two hb hfront
    ⟨nk.map (u, a), ⟨(u, a), ⟨mem_univ _, abs_le.mp ha⟩, rfl⟩, Or.inl hcontact⟩
  exact ⟨b, e, f, A, hb, hf, hsmall, hpoint, hA, hformula, hzero, hone, hcompact,
    hinter, hcapture, hmodel, hK, hreg, hfront⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

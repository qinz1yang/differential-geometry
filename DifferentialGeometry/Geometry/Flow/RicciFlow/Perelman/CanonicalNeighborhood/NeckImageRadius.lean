module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry
public import Mathlib.Topology.MetricSpace.Bounded
public import DifferentialGeometry.Geometry.Neck.CylinderReferenceModel
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialNeckLocalTransport
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_uniform_spatial_neck_image_radius {beta alpha : ℝ}
    (hbeta : 0 < beta) (hba : beta < alpha) :
    ∃ R : ℝ, 0 < R ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeSpaceModel ∞ M]
        (gm : SmoothRiemannianMetric ThreeSpaceModel M) (x : M) (nk : SpatialNeck gm beta x),
        ∀ y ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹,
          riemannianEDistOf (I := ThreeSpaceModel)
            (scaleMetric (metricScalarAt gm x) nk.Q_pos gm) x (nk.map y) ≤ ENNReal.ofReal R := by
  let U : TopologicalSpace.Opens Cylinder :=
    ⟨univ ×ˢ Ioo (-beta⁻¹) beta⁻¹, isOpen_univ.prod isOpen_Ioo⟩
  let K : Set Cylinder := univ ×ˢ Icc (-alpha⁻¹) alpha⁻¹
  have halpha : 0 < alpha := hbeta.trans hba
  have hrad : alpha⁻¹ < beta⁻¹ := inv_strictAnti₀ hbeta hba
  have hKU : K ⊆ (U : Set Cylinder) := by
    intro y hy
    exact ⟨hy.1, (neg_lt_neg hrad).trans_le hy.2.1, hy.2.2.trans_lt hrad⟩
  let : PreconnectedSpace (Sphere 2) := Subtype.preconnectedSpace
    (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) 1)
  have hpre : IsPreconnected (U : Set Cylinder) := isPreconnected_univ.prod isPreconnected_Ioo
  let : PreconnectedSpace U := Subtype.preconnectedSpace hpre
  let g := (cylinderReferenceMetric 0).restrictOpen U
  let : PseudoMetricSpace U := g.toPseudoMetricSpace
  have hK : IsCompact (Subtype.val ⁻¹' K : Set U) := by
    apply Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_univ.prod isCompact_Icc)
    intro y hy
    exact ⟨⟨y, hKU hy⟩, rfl⟩
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hK.isBounded
  let B : ℝ := max C 0 + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos (le_max_right C 0) zero_lt_one
  have hCB : C ≤ B :=
    (le_max_left C 0).trans (le_add_of_nonneg_right zero_le_one)
  have hc : 0 < 1 + beta := add_pos zero_lt_one hbeta
  refine ⟨Real.sqrt (1 + beta) * B, mul_pos (Real.sqrt_pos.mpr hc) hB, ?_⟩
  intro M _ _ _ gm x nk y hy
  have hU : (U : Set Cylinder) ⊆ nk.map.source := nk.domain
  let f : U → M := fun z => nk.map (z : Cylinder)
  have hf : IsLocalDiffeomorph CylinderModel ThreeSpaceModel ∞ f :=
    DifferentialGeometry.isLocalDiffeomorph_restrict_open U
      (fun z => ⟨nk.map, hU z.property, fun _ _ => rfl⟩)
  have hdf (z : U) (v : TangentSpace CylinderModel z) :
      mfderiv CylinderModel ThreeSpaceModel f z v = mfderiv CylinderModel ThreeSpaceModel nk.map (z : Cylinder) v := by
    have hmap : MDifferentiableAt CylinderModel ThreeSpaceModel nk.map (z : Cylinder) :=
      (nk.map.contMDiffOn_toFun.contMDiffAt
        (nk.map.open_source.mem_nhds (hU z.property))).mdifferentiableAt
        (by simp)
    have hh := mfderiv_comp_apply z hmap
      (hasMFDerivAt_subtype_val (I := CylinderModel) U z).mdifferentiableAt v
    rw [mfderiv_subtype_val_apply] at hh
    exact hh
  have hquad (z : U) (v : TangentSpace CylinderModel z) :
      (scaleMetric (metricScalarAt gm x) nk.Q_pos gm).inner (f z)
        (mfderiv CylinderModel ThreeSpaceModel f z v) (mfderiv CylinderModel ThreeSpaceModel f z v) ≤ (1 + beta) * g.inner z v v := by
    have hh := (nk.comparison.equivalence 0 (by norm_num) (z : Cylinder) z.property v).2
    rw [nk.comparison.pullback_eq 0 (z : Cylinder) z.property (fun _ => v)] at hh
    rw [hdf z v]
    change _ ≤ (1 + beta) * (cylinderReferenceMetric 0).inner (z : Cylinder) v v
    have heq : (nk.cylinder.metric 0).inner (z : Cylinder) v v =
        (cylinderReferenceMetric 0).inner (z : Cylinder) v v :=
      (nk.cylinder.inner_eq 0 le_rfl _ v v).trans
        (cylinderReferenceMetric_inner 0 le_rfl _ v v).symm
    exact hh.trans_eq (congrArg (fun a => (1 + beta) * a) heq)
  have hpK : (nk.center, (0 : ℝ)) ∈ K :=
    ⟨mem_univ _, neg_nonpos.mpr (inv_nonneg.mpr halpha.le), inv_nonneg.mpr halpha.le⟩
  have hyK : y ∈ K := ⟨hy.1, hy.2.1.le, hy.2.2.le⟩
  let p : U := ⟨(nk.center, 0), hKU hpK⟩
  let q : U := ⟨y, hKU hyK⟩
  have href : riemannianEDistOf (I := CylinderModel) g p q ≤ ENNReal.ofReal B := by
    rw [← SmoothRiemannianMetric.toPseudoMetricSpace_edist g]
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal
      ((hC (show p ∈ Subtype.val ⁻¹' K from hpK)
        (show q ∈ Subtype.val ⁻¹' K from hyK)).trans hCB)
  have hh := edistOf_le_of_quad_of_localDiffeomorph g
    (scaleMetric (metricScalarAt gm x) nk.Q_pos gm) f hf hc hquad p q
  change riemannianEDistOf (scaleMetric (metricScalarAt gm x) nk.Q_pos gm)
    (nk.map (nk.center, 0)) (nk.map y) ≤ _ at hh
  rw [nk.center_eq] at hh
  apply hh.trans
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left href bot_le

theorem exists_uniform_neck_image_radius {beta alpha : ℝ}
    (hbeta : 0 < beta) (hba : beta < alpha) :
    ∃ R : ℝ, 0 < R ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeSpaceModel ∞ M]
        (D : RealTimeInterval) (S : SolutionOn (I := ThreeSpaceModel) (M := M) D)
        (x : M) (t : ℝ) (nk : StrongNeck S beta x t),
        ∀ y ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹,
          riemannianEDistOf (I := ThreeSpaceModel)
            (rescaledMetric S t (S.scalar t x) nk.Q_pos 0) x (nk.map y) ≤ ENNReal.ofReal R := by
  obtain ⟨R, hR, hbound⟩ := exists_uniform_spatial_neck_image_radius hbeta hba
  refine ⟨R, hR, ?_⟩
  intro M _ _ _ D S x t nk y hy
  have hscale : S.scalar t x = metricScalarAt (S.base.metric t) x := rfl
  simpa only [rescaledMetric, parabolicTime_zero, StrongNeck.toSpatialNeck_map, hscale] using
    hbound M (S.base.metric t) x nk.toSpatialNeck y hy

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

module

public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Comparison
public import DifferentialGeometry.Geometry.Neck.NormalizedCylindricalChart
public import DifferentialGeometry.Geometry.Neck.CompactSide
public import DifferentialGeometry.Topology.Manifold.OpenSubtypeDiffeomorph
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Topology.Manifold.Background

namespace DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck

private theorem exists_partialDiffeomorph
    {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M] {g : SmoothRiemannianMetric ThreeModel M}
    {δ : ℝ} {k : ℕ} (N : NormalizedNeck g δ k) :
    ∃ F : PartialDiffeomorph NeckCylinderModel ThreeModel NeckCylinder M ∞,
      F.source = neckBuffer δ ∧ F.target = range N.chart ∧
        ∀ z : neckBuffer δ, F z.val = N.chart z := by
  let U := neckBuffer δ
  have hUne : Nonempty U := ⟨⟨(N.sphereMark,0),by
    have hp := inv_pos.mpr N.delta_pos
    constructor <;> linarith⟩⟩
  obtain ⟨V,C,hV,hC,_⟩ := N.exists_cylindricalChart
  let hVne : Nonempty V := ⟨C (Classical.choice hUne)⟩
  let iU := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph NeckCylinderModel U hUne
  let iV := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph ThreeModel V hVne
  let F := (iU.symm.trans C.toPartialDiffeomorph).trans iV
  refine ⟨F,?_,?_,?_⟩
  · ext x
    change ((x ∈ iU.target ∧ iU.symm x ∈ (univ : Set U)) ∧
      C (iU.symm x) ∈ (univ : Set V)) ↔ x ∈ U
    simp only [mem_univ,and_true,iU,DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target]
    rfl
  · rw [← hV]
    ext y
    change (y ∈ iV.target ∧ (iV.symm y ∈ (univ : Set V) ∧
      C.symm (iV.symm y) ∈ (univ : Set U))) ↔ y ∈ V
    simp only [mem_univ,and_self,and_true,iV,
      DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target]
    rfl
  · intro z
    change (C (iU.symm z.val) : M) = N.chart z
    rw [show iU.symm z.val = z from
      DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_symm_apply
        NeckCylinderModel U hUne z.property]
    exact hC z

set_option backward.isDefEq.respectTransparency false in
theorem exists_spatialNeck
    {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M]
    {g : SmoothRiemannianMetric ThreeModel M} {δ eps : ℝ} {k : ℕ}
    (N : NormalizedNeck g δ k) (heps : δ ≤ eps) (hsmall : eps < 1 / 11)
    (hk : ⌈eps⁻¹⌉₊ ≤ k) :
    ∃ nk : Geometry.Neck.SpatialNeck g eps N.center, nk.center = N.sphereMark ∧
      ∀ z : neckBuffer δ, nk.map z.val = N.chart z := by
  obtain ⟨F,hsource,htarget,hF⟩ := N.exists_partialDiffeomorph
  have hepspos : 0 < eps := N.delta_pos.trans_le heps
  have hQpos : 0 < metricScalarAt g N.center := N.scale_scalar ▸ N.scale_pos
  let K : Set NeckCylinder := univ ×ˢ Icc (-eps⁻¹) eps⁻¹
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hrad : eps⁻¹ ≤ δ⁻¹ := inv_anti₀ N.delta_pos heps
  have hKU : K ⊆ neckBuffer δ := by
    intro z hz
    change -δ⁻¹-1 < z.2 ∧ z.2 < δ⁻¹+1
    exact ⟨(sub_lt_self _ zero_lt_one).trans_le ((neg_le_neg hrad).trans hz.2.1),
      (hz.2.2.trans hrad).trans_lt (lt_add_one _)⟩
  have hKd (z : neckBuffer δ) (hz : z.val ∈ K) : z ∈ neckClosedTest δ := by
    change -δ⁻¹ ≤ z.val.2 ∧ z.val.2 ≤ δ⁻¹
    exact ⟨(neg_le_neg hrad).trans hz.2.1, hz.2.2.trans hrad⟩
  have hmap : (fun z : neckBuffer δ => F z.val) = N.chart := funext hF
  have hder (z : neckBuffer δ) (v : TangentSpace NeckCylinderModel z) :
      mfderiv NeckCylinderModel ThreeModel F z.val v =
        mfderiv NeckCylinderModel ThreeModel N.chart z v := by
    have hchain :
        mfderiv NeckCylinderModel ThreeModel (fun z : neckBuffer δ => F z.val) z v =
          mfderiv NeckCylinderModel ThreeModel F z.val
            (mfderiv NeckCylinderModel NeckCylinderModel Subtype.val z v) :=
      mfderiv_comp_apply z (F.mdifferentiableAt (by decide) (hsource.symm ▸ z.property))
        (hasMFDerivAt_subtype_val (I := NeckCylinderModel) (neckBuffer δ) z).mdifferentiableAt v
    rw [mfderiv_subtype_val_apply] at hchain
    change mfderiv NeckCylinderModel ThreeModel (fun z : neckBuffer δ => F z.val) z v = _ at hchain
    rw [hmap] at hchain
    exact hchain.symm
  have hlocal (z : neckBuffer δ) (v w : TangentSpace NeckCylinderModel z) :
      N.normalizedMetric.inner z v w =
        (scaleMetric (metricScalarAt g N.center) hQpos g).inner (F z.val)
          (mfderiv NeckCylinderModel ThreeModel F z.val v)
          (mfderiv NeckCylinderModel ThreeModel F z.val w) := by
    rw [scaleMetric_inner]
    change N.normalizedMetric.inner z v w = metricScalarAt g N.center *
      (g.inner (F z.val)) (show DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace from mfderiv NeckCylinderModel ThreeModel F z.val v)
        (show DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace from mfderiv NeckCylinderModel ThreeModel F z.val w)
    rw [hder z v,hder z w,hF z,← N.scale_scalar]
    exact N.normalized_inner z v w
  have hreference : (Geometry.Neck.cylinderReferenceMetric 0).restrictOpen (neckBuffer δ) =
      roundCylinderMetric.restrictOpen (neckBuffer δ) := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    change (Geometry.Neck.cylinderReferenceMetric 0).inner z.val v w = roundCylinderMetric.inner z.val v w
    rw [roundCylinderMetric_eq_geometry,
      DifferentialGeometry.Geometry.Metric.roundCylinderMetric_inner]
    have hh := Geometry.Neck.cylinderReferenceMetric_inner 0 le_rfl z.val v w
    apply hh.trans
    simp only [sub_zero,mul_one]
    rfl
  have hb (z : neckBuffer δ) (hz : z.val ∈ K) (a : ℕ) (ha : a ≤ ⌈eps⁻¹⌉₊) :
      metricDerivNorm a N.normalizedMetric
        ((Geometry.Neck.cylinderReferenceMetric 0).restrictOpen (neckBuffer δ))
        ((Geometry.Neck.cylinderReferenceMetric 0).restrictOpen (neckBuffer δ)) z ≤ eps := by
    rw [hreference]
    exact (metricDerivNorm_lt_of_sup_lt (isCompact_neckClosedTest δ) (ha.trans hk)
      N.normalizedMetric _ _ N.closeness (hKd z hz)).le.trans heps
  obtain ⟨cmp⟩ := DifferentialGeometry.Geometry.Metric.exists_metricComparisonOn_of_pullback_close
    (Geometry.Neck.cylinderReferenceMetric 0)
    (scaleMetric (metricScalarAt g N.center) hQpos g)
    F (neckBuffer δ) N.normalizedMetric hlocal K hK hKU ⌈eps⁻¹⌉₊ hepspos.le hb {0}
  have hUK : (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ : Set NeckCylinder) ⊆ K :=
    fun _ hz => ⟨hz.1,hz.2.1.le,hz.2.2.le⟩
  refine ⟨{ eps_pos := hepspos
            eps_small := hsmall
            Q_pos := hQpos
            cylinder := Geometry.Neck.cylinderReference
            map := F
            center := N.sphereMark
            center_eq := ?_
            domain := fun z hz => hsource.symm ▸ hKU (hUK hz)
            comparison := cmp.mono hUK le_rfl le_rfl },rfl,hF⟩
  have hm : (N.sphereMark,(0:ℝ)) ∈ neckBuffer δ := by
    have hp := inv_pos.mpr N.delta_pos
    exact ⟨(sub_lt_self _ zero_lt_one).trans (neg_lt_zero.mpr hp), hp.trans (lt_add_one _)⟩
  exact (hF ⟨(N.sphereMark,0),hm⟩).trans N.marked

end DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck

namespace DifferentialGeometry.Geometry.Neck

theorem exists_normalized_neck_compact_side_exclusion_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type*) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
          [IsManifold ThreeModel ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric ThreeModel M) (δ : ℝ) (k : ℕ)
          (N : StaticCap.NormalizedNeck g δ k), δ ≤ eps → ⌈eps⁻¹⌉₊ ≤ k →
          ∀ d : DifferentialGeometry.Topology.SphereSeparation.SphereSides
            (range (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => N.chart ⟨(q, 0), by
              have hp := inv_pos.mpr N.delta_pos
              constructor <;> linarith⟩)),
            ¬ ∀ x ∈ d.compactSide,
              ∃ (δ' : ℝ) (k' : ℕ) (N' : StaticCap.NormalizedNeck g δ' k'),
                N'.center = x ∧ δ' ≤ eps ∧ ⌈eps⁻¹⌉₊ ≤ k' := by
  obtain ⟨eta, heta, hexclude⟩ := Geometry.Neck.exists_spatial_neck_compact_side_exclusion_tolerance
  refine ⟨min eta (1 / 12), lt_min heta (by norm_num), ?_⟩
  intro eps heps M _ _ _ _ g δ k N hδ hk d hall
  have hsmall : eps < 1 / 11 := lt_of_le_of_lt (heps.trans (min_le_right _ _)) (by norm_num)
  obtain ⟨nk, _, hmap⟩ := N.exists_spatialNeck hδ hsmall hk
  have hsphere : range (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (q, 0)) =
      range (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => N.chart ⟨(q, 0), by
        have hp := inv_pos.mpr N.delta_pos
        constructor <;> linarith⟩) := by
    congr 1
    funext q
    exact hmap ⟨(q, 0), by
      have hp := inv_pos.mpr N.delta_pos
      constructor <;> linarith⟩
  let d' : DifferentialGeometry.Topology.SphereSeparation.SphereSides
      (range (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (q, 0))) := hsphere.symm ▸ d
  have hd : d'.compactSide = d.compactSide := by
    exact Topology.SphereSeparation.SphereSides.compactSide_cast hsphere.symm d
  apply hexclude eps (heps.trans (min_le_left _ _)) M g N.center nk d'
  intro x hx
  obtain ⟨δ', k', N', hc, hδ', hk'⟩ := hall x (hd ▸ hx)
  obtain ⟨nk', _, _⟩ := N'.exists_spatialNeck hδ' hsmall hk'
  exact hc ▸ ⟨nk'⟩

end DifferentialGeometry.Geometry.Neck

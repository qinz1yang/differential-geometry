module

public import Mathlib.Order.Interval.Set.ProjIcc
public import DifferentialGeometry.Geometry.Neck.SpatialNeck
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.SphereShortConnector
public import DifferentialGeometry.Geometry.Metric.Product.UnitCylinderLength
public import DifferentialGeometry.Geometry.Metric.Product.DiameterConnector
public import DifferentialGeometry.Topology.Sphere.SphereSimplyConnected

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open DifferentialGeometry.Geometry
open scoped Manifold ContDiff _root_.Topology ENNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem unitCylinder_exists_short_connector (x y : SpatialNeckCylinder) :
    ∃ γ : ℝ → SpatialNeckCylinder,
      ContMDiff 𝓘(ℝ, ℝ) SpatialNeckCylinderModel ∞ γ ∧ γ 0 = x ∧ γ 1 = y ∧
      (∀ t : ℝ, (γ t).2 = x.2 + t * (y.2 - x.2)) ∧
      metricPathELength (I := SpatialNeckCylinderModel) unitCylinderMetric γ 0 1 ≤
        ENNReal.ofReal (Real.sqrt (Real.pi ^ 2 + (y.2 - x.2) ^ 2)) := by
  let : SimplyConnectedSpace SpatialNeckSphere :=
    DifferentialGeometry.Topology.simplyConnectedSpace_sphere_of_two_le (k := 2) (by norm_num)
  let g : SmoothRiemannianMetric (𝓡 2) SpatialNeckSphere :=
    roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
  have hg : RiemannianMetricComplete (I := 𝓡 2) g :=
    RiemannianMetricComplete.of_compact g
  have hD : (riemannianEDistOf g x.1 y.1).toReal ≤ Real.pi := by
    obtain ⟨L, c, hL, hc, hc0, hc1, hspeed⟩ :=
      sphere2_exists_short_constant_speed_curve x.1 y.1
    have hlen : metricPathELength (I := 𝓡 2) g c 0 1 = ENNReal.ofReal L := by
      rw [metricPathELength_eq]
      have hcongr : (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
          (g.inner (c t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c t 1)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c t 1)))) =
          ∫⁻ _t in Ioo (0 : ℝ) 1, ENNReal.ofReal L := by
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro t _
        dsimp only [g]
        rw [hspeed t, Real.sqrt_sq hL.1]
      rw [hcongr, setLIntegral_const, Real.volume_Ioo]
      norm_num
    have hed := edistOf_le_metricPathELength (I := 𝓡 2) g zero_le_one
      (hc.contMDiffOn.of_le (by decide))
    rw [hlen, hc0, hc1] at hed
    have hle : riemannianEDistOf g x.1 y.1 ≤ ENNReal.ofReal Real.pi :=
      hed.trans (ENNReal.ofReal_le_ofReal hL.2)
    have hle' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    simpa only [ENNReal.toReal_ofReal Real.pi_pos.le] using hle'
  obtain ⟨γ, hγ, hγ0, hγ1, haxial, hlen⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_path_length_le_sqrt_diameter_sq_add_sq
      (I := 𝓡 2) (M := SpatialNeckSphere) g hg x.1 y.1 (D := Real.pi) hD x.2 y.2
  have hmetric : unitCylinderMetric = g.prod (flatModelMetric ℝ) := by
    apply SmoothRiemannianMetric.ext_inner
    intro p V W
    have hflat : (flatModelMetric ℝ).inner p.2 V.2 W.2 = V.2 * W.2 := by
      change inner ℝ V.2 W.2 = V.2 * W.2
      rw [RCLike.inner_apply]
      simp
      ring
    rw [SmoothRiemannianMetric.prod_inner]
    change g.inner p.1 V.1 W.1 + V.2 * W.2 =
      g.inner p.1 V.1 W.1 + (flatModelMetric ℝ).inner p.2 V.2 W.2
    rw [hflat]
  refine ⟨γ, hγ, ?_, ?_, haxial, ?_⟩
  · simpa only [Prod.mk.eta] using hγ0
  · simpa only [Prod.mk.eta] using hγ1
  · rw [hmetric]
    exact hlen

private theorem cylinder_affine_mem_Icc {r a b t : ℝ}
    (ha : a ∈ Icc (-r) r) (hb : b ∈ Icc (-r) r) (ht : t ∈ Icc 0 1) :
    a + t * (b - a) ∈ Icc (-r) r := by
  have hloA := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha.1)
  have hloB := mul_nonneg ht.1 (sub_nonneg.mpr hb.1)
  have hhiA := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha.2)
  have hhiB := mul_nonneg ht.1 (sub_nonneg.mpr hb.2)
  constructor <;> nlinarith

theorem unitCylinder_exists_short_core_connector (epsilon : ℝ)
    (x y : spatialNeckBuffer epsilon)
    (hx : x ∈ spatialNeckClosedCore epsilon) (hy : y ∈ spatialNeckClosedCore epsilon) :
    ∃ β : ℝ → spatialNeckBuffer epsilon,
      ContMDiffOn 𝓘(ℝ, ℝ) SpatialNeckCylinderModel 1 β (Icc 0 1) ∧
      β 0 = x ∧ β 1 = y ∧ (∀ t : ℝ, β t ∈ spatialNeckClosedCore epsilon) ∧
      metricPathELength (I := SpatialNeckCylinderModel)
          (unitCylinderMetric.restrictOpen (spatialNeckBuffer epsilon)) β 0 1 ≤
        ENNReal.ofReal (Real.sqrt (Real.pi ^ 2 + (y.val.2 - x.val.2) ^ 2)) := by
  let : SimplyConnectedSpace SpatialNeckSphere :=
    DifferentialGeometry.Topology.simplyConnectedSpace_sphere_of_two_le (k := 2) (by norm_num)
  let g : SmoothRiemannianMetric (𝓡 2) SpatialNeckSphere :=
    roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
  have hg : RiemannianMetricComplete (I := 𝓡 2) g :=
    RiemannianMetricComplete.of_compact g
  have hD : (riemannianEDistOf g x.val.1 y.val.1).toReal ≤ Real.pi := by
    obtain ⟨L, c, hL, hc, hc0, hc1, hspeed⟩ :=
      sphere2_exists_short_constant_speed_curve x.val.1 y.val.1
    have hlen : metricPathELength (I := 𝓡 2) g c 0 1 = ENNReal.ofReal L := by
      rw [metricPathELength_eq]
      have hcongr : (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
          (g.inner (c t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c t 1)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c t 1)))) =
          ∫⁻ _t in Ioo (0 : ℝ) 1, ENNReal.ofReal L := by
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro t _
        dsimp only [g]
        rw [hspeed t, Real.sqrt_sq hL.1]
      rw [hcongr, setLIntegral_const, Real.volume_Ioo]
      norm_num
    have hed := edistOf_le_metricPathELength (I := 𝓡 2) g zero_le_one
      (hc.contMDiffOn.of_le (by decide))
    rw [hlen, hc0, hc1] at hed
    have hle : riemannianEDistOf g x.val.1 y.val.1 ≤ ENNReal.ofReal Real.pi :=
      hed.trans (ENNReal.ofReal_le_ofReal hL.2)
    have hle' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    simpa only [ENNReal.toReal_ofReal Real.pi_pos.le] using hle'
  obtain ⟨γ, hγ, hγ0, hγ1, haxial, hlen⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_path_length_le_sqrt_diameter_sq_add_sq
      (I := 𝓡 2) (M := SpatialNeckSphere) g hg x.val.1 y.val.1 (D := Real.pi) hD x.val.2 y.val.2
  have hmetric : unitCylinderMetric = g.prod (flatModelMetric ℝ) := by
    apply SmoothRiemannianMetric.ext_inner
    intro p V W
    have hflat : (flatModelMetric ℝ).inner p.2 V.2 W.2 = V.2 * W.2 := by
      change inner ℝ V.2 W.2 = V.2 * W.2
      rw [RCLike.inner_apply]
      simp
      ring
    rw [SmoothRiemannianMetric.prod_inner]
    change g.inner p.1 V.1 W.1 + V.2 * W.2 =
      g.inner p.1 V.1 W.1 + (flatModelMetric ℝ).inner p.2 V.2 W.2
    rw [hflat]
  have hlength : metricPathELength (I := SpatialNeckCylinderModel) unitCylinderMetric γ 0 1 ≤
      ENNReal.ofReal (Real.sqrt (Real.pi ^ 2 + (y.val.2 - x.val.2) ^ 2)) := by
    rw [hmetric]
    exact hlen
  have hheight (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (γ t).2 ∈ Icc (-epsilon⁻¹) epsilon⁻¹ := by
    rw [haxial]
    exact cylinder_affine_mem_Icc hx hy ht
  let τ : ℝ → Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one
  let β : ℝ → spatialNeckBuffer epsilon := fun t =>
    ⟨γ (τ t), by
      have hh := hheight (τ t) (τ t).property
      change -epsilon⁻¹ - 1 < (γ (τ t)).2 ∧ (γ (τ t)).2 < epsilon⁻¹ + 1
      constructor <;> linarith [hh.1, hh.2]⟩
  have hβcore (t : ℝ) : β t ∈ spatialNeckClosedCore epsilon :=
    hheight (τ t) (τ t).property
  have hβval (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (β t).val = γ t := by
    change γ (Set.projIcc 0 1 zero_le_one t) = γ t
    rw [Set.projIcc_of_mem zero_le_one ht]
  have hvalSmooth : ContMDiffOn 𝓘(ℝ, ℝ) SpatialNeckCylinderModel ∞
      ((Subtype.val : spatialNeckBuffer epsilon → SpatialNeckCylinder) ∘ β) (Icc 0 1) :=
    hγ.contMDiffOn.congr hβval
  have hβsmooth : ContMDiffOn 𝓘(ℝ, ℝ) SpatialNeckCylinderModel ∞ β (Icc 0 1) := by
    intro t ht
    exact (ContMDiffWithinAt.subtypeVal_comp_iff (spatialNeckBuffer epsilon) β
      (Icc (0 : ℝ) 1) t).mp (hvalSmooth t ht)
  have hlift : metricPathELength (I := SpatialNeckCylinderModel)
        (unitCylinderMetric.restrictOpen (spatialNeckBuffer epsilon)) β 0 1 =
      metricPathELength (I := SpatialNeckCylinderModel) unitCylinderMetric
        ((Subtype.val : spatialNeckBuffer epsilon → SpatialNeckCylinder) ∘ β) 0 1 :=
    unitCylinder_metricPathELength_restrict_open (spatialNeckBuffer epsilon)
      (hβsmooth.of_le (by decide))
  have hsame : metricPathELength (I := SpatialNeckCylinderModel) unitCylinderMetric
        ((Subtype.val : spatialNeckBuffer epsilon → SpatialNeckCylinder) ∘ β) 0 1 =
      metricPathELength (I := SpatialNeckCylinderModel) unitCylinderMetric γ 0 1 := by
    let _ : RiemannianBundle (fun q : SpatialNeckCylinder => TangentSpace SpatialNeckCylinderModel q) :=
      ⟨unitCylinderMetric.toRiemannianMetric⟩
    exact Manifold.pathELength_congr hβval
  refine ⟨β, hβsmooth.of_le (by decide), ?_, ?_, hβcore, (hlift.trans hsame).trans_le hlength⟩
  · exact Subtype.ext ((hβval 0 ⟨le_rfl, zero_le_one⟩).trans hγ0)
  · exact Subtype.ext ((hβval 1 ⟨zero_le_one, le_rfl⟩).trans hγ1)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

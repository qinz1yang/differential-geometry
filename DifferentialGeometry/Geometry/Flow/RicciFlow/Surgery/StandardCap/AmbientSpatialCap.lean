module

public import DifferentialGeometry.Geometry.Neck.StandardCapWindowRadius
public import DifferentialGeometry.Geometry.Neck.StandardCapWindowScalarBounds
public import DifferentialGeometry.Geometry.Neck.CompactDomainTransport
public import DifferentialGeometry.Topology.ThreeManifold.CapCore
public import DifferentialGeometry.Geometry.Neck.SpatialCapFrontier
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.OpenEmbedding
public import DifferentialGeometry.Geometry.Neck.ScalarNormalization
public import DifferentialGeometry.Geometry.Neck.VolumeComparison
public import DifferentialGeometry.Geometry.Neck.EndNeckDatum
public import DifferentialGeometry.Geometry.Neck.RetainedNeckSide
public import DifferentialGeometry.Geometry.Neck.NormalizedDatum
public import DifferentialGeometry.Geometry.Neck.SpatialIsometry
import all DifferentialGeometry.Geometry.Metric.Sphere.Isometry.KillingHopf
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

section

open DifferentialGeometry.Geometry.Metric.Convergence

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Neck.StaticCap
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery.StandardCap

theorem exists_window_spatialNeck_of_metric_close
    (D r eps : ℝ) (heps : 0 < eps) (hsmall : eps < 1 / 11)
    (hr : transitionEnd + eps⁻¹ + 1 < r) (hfit : r + eps⁻¹ + 1 ≤ D)
    (g : SmoothRiemannianMetric (𝓡 3) (standardCapWindow D)) {η : ℝ}
    (hη : 0 < η) (hηsmall : η ≤ 1 / 40000) (hηeps : 20000 * η ≤ eps)
    (hclose : metricDerivENormSupOn {x : standardCapWindow D | ‖x.val‖ ≤ r+eps⁻¹}
      ⌈eps⁻¹⌉₊ g (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) < ENNReal.ofReal η) :
    ∃ p : standardCapWindow D, p.val = r • (spherePoint : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∧
      ∃ nk : SpatialNeck g eps p,
        (∀ z : neckBuffer eps, (nk.map z.val).val = (r+z.val.2) • (z.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) ∧
        |metricScalarAt g p - 1| ≤ 4323 * η := by
  let old := DifferentialGeometry.Geometry.Neck.endNeckDatum r eps heps (hsmall.trans (by norm_num)) hr ⌈eps⁻¹⌉₊ true
  have hmem (z : bufferedCylinder eps) : old.map z ∈ standardCapWindow D := by
    change ‖DifferentialGeometry.Geometry.Neck.endNeckMap r eps z‖ < D+1
    rw [DifferentialGeometry.Geometry.Neck.endNeckMap_norm hr]
    linarith only [hfit, z.property.2]
  let Φ : bufferedCylinder eps → standardCapWindow D := fun z => ⟨old.map z,hmem z⟩
  let hold := isLocalDiffeomorph_of_injective_mfderiv old.map old.smooth old.immersion (by simp)
  have hΦ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ Φ :=
    fun z => isLocalDiffeomorphAt_subtypeCodRestrict hmem (hold z)
  have hinj : Injective Φ := fun x y h => old.injective (congrArg Subtype.val h)
  have hder (z : bufferedCylinder eps) : mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) Φ z =
      mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) old.map z := by
    exact (mfderiv_subtypeVal_comp Φ z).symm
  have href : pullbackMetricOfInjectiveLocalDiffeomorph
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) Φ hΦ hinj = referenceMetric eps := by
    have hraw : pullbackMetricOfInjectiveLocalDiffeomorph DifferentialGeometry.Geometry.Neck.metric old.map hold old.injective =
        referenceMetric eps := by
      have hscalar : metricScalarAt DifferentialGeometry.Geometry.Neck.metric (r • (spherePoint : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) = 1 := by
        rw [← old.center_eq]
        exact DifferentialGeometry.Geometry.Neck.endNeckMap_scalar hr _
      apply (show pullbackMetricOfInjectiveLocalDiffeomorph DifferentialGeometry.Geometry.Neck.metric old.map hold old.injective =
          old.normalizedMetric from ?_).trans
        (DifferentialGeometry.Geometry.Neck.endNeckDatum_normalizedMetric r eps heps (hsmall.trans (by norm_num)) hr ⌈eps⁻¹⌉₊ true)
      apply SmoothRiemannianMetric.ext_inner
      intro z v w
      rw [pullbackMetricOfInjectiveLocalDiffeomorph_inner,old.normalizedMetric_inner,
        hscalar,one_mul]
    apply (show pullbackMetricOfInjectiveLocalDiffeomorph
        (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) Φ hΦ hinj =
        pullbackMetricOfInjectiveLocalDiffeomorph DifferentialGeometry.Geometry.Neck.metric old.map hold old.injective from ?_).trans
          hraw
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [pullbackMetricOfInjectiveLocalDiffeomorph_inner,
      pullbackMetricOfInjectiveLocalDiffeomorph_inner,hder]
    rfl
  have himage : Φ '' controlledCylinder eps ⊆
      {x : standardCapWindow D | ‖x.val‖ ≤ r+eps⁻¹} := by
    rintro x ⟨z,hz,rfl⟩
    change ‖DifferentialGeometry.Geometry.Neck.endNeckMap r eps z‖ ≤ r+eps⁻¹
    rw [DifferentialGeometry.Geometry.Neck.endNeckMap_norm hr]
    linarith only [hz.2]
  have hraw : metricDerivENormSupOn (controlledCylinder eps) ⌈eps⁻¹⌉₊
      (pullbackMetricOfInjectiveLocalDiffeomorph g Φ hΦ hinj)
      (referenceMetric eps) (referenceMetric eps) < ENNReal.ofReal η := by
    rw [← href,metricDerivENormSupOn_pullbackMetricOfInjectiveLocalDiffeomorph]
    exact (metricDerivENormSupOn_mono himage le_rfl g _ _).trans_lt hclose
  have hscale : scaleMetric (1:ℝ) zero_lt_one g = g :=
    SmoothRiemannianMetric.ext_inner (fun x v w => by rw [scaleMetric_inner,one_mul])
  have hk : 2 ≤ ⌈eps⁻¹⌉₊ := by
    have hi : (2:ℝ) ≤ eps⁻¹ := by
      rw [inv_eq_one_div]
      apply (le_div_iff₀ heps).mpr
      linarith only [hsmall]
    exact_mod_cast hi.trans (Nat.le_ceil _)
  obtain ⟨d,hd,_,hscalar⟩ := exists_normalizedDatum_of_cylinder_pullback_close g
    heps (hsmall.trans (by norm_num)) hη hηsmall hηeps zero_lt_one hk Φ hΦ hinj
    (by rwa [hscale])
  obtain ⟨nk,_,hmap⟩ := d.toNormalizedNeck.exists_spatialNeck le_rfl hsmall le_rfl
  refine ⟨Φ (cylinderCenter eps heps),old.center_eq,nk,?_,?_⟩
  · intro z
    have hm := (hmap z).trans (congrFun hd z)
    exact (congrArg Subtype.val hm).trans (DifferentialGeometry.Geometry.Neck.endNeckMap_apply r eps z)
  · simpa only [div_one] using hscalar

theorem exists_window_spatial_cap_frontier_of_metric_close
    (D r eps : ℝ) (heps : 0 < eps) (hsmall : eps < 1 / 11)
    (hr : transitionEnd + eps⁻¹ + 1 < r) (hfit : r + eps⁻¹ + 1 ≤ D)
    {s : ℝ} (hs : s ∈ Ioo (-eps⁻¹) eps⁻¹)
    (g : SmoothRiemannianMetric (𝓡 3) (standardCapWindow D)) {η : ℝ}
    (hη : 0 < η) (hηsmall : η ≤ 1 / 40000) (hηeps : 20000 * η ≤ eps)
    (hclose : metricDerivENormSupOn {x : standardCapWindow D | ‖x.val‖ ≤ r+eps⁻¹}
      ⌈eps⁻¹⌉₊ g (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) < ENNReal.ofReal η) :
    ∃ (p z : standardCapWindow D), p.val = r • (spherePoint : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∧ z.val = 0 ∧
      ∃ (nk : SpatialNeck g eps p) (K : CompactDomain (standardCapWindow D)),
        K.carrier = {x : standardCapWindow D | ‖x.val‖ ≤ r+s} ∧
        Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧ z ∈ interior K.carrier ∧
        (∀ w : neckBuffer eps, (nk.map w.val).val = (r+w.val.2) • (w.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) ∧
        frontier K.carrier = range (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (q,s)) ∧
        IsSmoothEmbedding SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (q,s)) ∧
        (∀ q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, ∀ t : ℝ, s+t ∈ Ioo (-eps⁻¹) eps⁻¹ →
          (nk.map (q,s+t) ∈ K.carrier ↔ t ≤ 0)) ∧
        |metricScalarAt g p - 1| ≤ 4323 * η := by
  obtain ⟨p,hp,nk,hmap,hscalar⟩ := exists_window_spatialNeck_of_metric_close
    D r eps heps hsmall hr hfit g hη hηsmall hηeps hclose
  obtain ⟨old,hold,K0,hK0,hmodel,hzero,hfront,_,_,hside,_⟩ :=
    exists_spatial_neck_closed_ball_frontier heps hsmall hr hs
  have hKD : K0.carrier ⊆ standardCapWindow D := by
    intro x hx
    rw [hK0] at hx
    have hn : ‖x‖ ≤ r+s := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx
    change ‖x‖ < D+1
    linarith [hs.2]
  let K := K0.restrictOpen (standardCapWindow D) hKD
  have hD : 0 < D+1 := by linarith [transitionEnd_pos,inv_pos.mpr heps]
  let z : standardCapWindow D := ⟨0,by change ‖(0:DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ < D+1;simpa only [norm_zero]⟩
  have hcarrier : K.carrier = {x : standardCapWindow D | ‖x.val‖ ≤ r+s} := by
    rw [show K.carrier = Subtype.val ⁻¹' K0.carrier from rfl,hK0]
    ext x
    simp only [mem_preimage,Metric.mem_closedBall,dist_zero_right,mem_ofPred_eq]
  have hmap' (q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (t : ℝ) (ht : t ∈ Ioo (-eps⁻¹) eps⁻¹) :
      (nk.map (q,t)).val = old.map (q,t) := by
    let w : neckBuffer eps := ⟨(q,t),by constructor <;> linarith [ht.1,ht.2]⟩
    exact (hmap w).trans (hold w).symm
  refine ⟨p,z,hp,rfl,nk,K,hcarrier,?_,?_,hmap,?_,?_,?_,hscalar⟩
  · exact hmodel.some.nonempty_preimage_open (standardCapWindow D) hKD
  · rw [K0.interior_restrictOpen_carrier]
    exact hzero
  · rw [K0.frontier_restrictOpen_carrier,hfront]
    ext x
    constructor
    · rintro ⟨q,hq⟩
      refine ⟨q,Subtype.ext ?_⟩
      exact (hmap' q s hs).trans hq
    · rintro ⟨q,rfl⟩
      exact ⟨q,(hmap' q s hs).symm⟩
  · exact nk.isSmoothEmbedding_level (abs_lt.mpr hs)
  · intro q t ht
    change (nk.map (q,s+t)).val ∈ K0.carrier ↔ t ≤ 0
    rw [hmap' q (s+t) ht]
    exact hside q t ht

end DifferentialGeometry.RicciFlow.Surgery.StandardCap

end
end

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Neck.StaticCap
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery.StandardCap

variable {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]

theorem exists_spatial_cap_frontier_of_window_metric_close
    (D r eps : ℝ) (heps : 0 < eps) (hsmall : eps < 1 / 11)
    (hr : transitionEnd + eps⁻¹ + 1 < r) (hfit : r + eps⁻¹ + 1 ≤ D)
    {s : ℝ} (hs : s ∈ Ioo (-eps⁻¹) eps⁻¹)
    (g : SmoothRiemannianMetric (𝓡 3) (standardCapWindow D))
    (h : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
    (Φ : standardCapWindow D → M) (hΦ : IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Φ)
    (hinj : Injective Φ)
    (hmetric : ∀ (x : standardCapWindow D) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
      g.inner x v w = h.inner (Φ x) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ x v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ x w))
    {η : ℝ} (hη : 0 < η) (hηsmall : η ≤ 1 / 40000) (hηeps : 20000 * η ≤ eps)
    (hclose : metricDerivENormSupOn {x : standardCapWindow D | ‖x.val‖ ≤ r+eps⁻¹}
      ⌈eps⁻¹⌉₊ g (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) < ENNReal.ofReal η) :
    ∃ (p z : standardCapWindow D), p.val = r • (spherePoint : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∧ z.val = 0 ∧
      ∃ (nk : SpatialNeck h eps (Φ p)) (K : CompactDomain M),
        K.carrier = Φ '' {x : standardCapWindow D | ‖x.val‖ ≤ r+s} ∧
        Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧ Φ z ∈ interior K.carrier ∧
        (∀ x : standardCapWindow D, ‖x.val‖ < r+s → Φ x ∈ interior K.carrier) ∧
        (∀ w : neckBuffer eps, ∃ x : standardCapWindow D,
          x.val = (r+w.val.2) • (w.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∧ nk.map w.val = Φ x) ∧
        frontier K.carrier = range (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (q,s)) ∧
        IsSmoothEmbedding SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (q,s)) ∧
        (∀ q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, ∀ t : ℝ, s+t ∈ Ioo (-eps⁻¹) eps⁻¹ →
          (nk.map (q,s+t) ∈ K.carrier ↔ t ≤ 0)) ∧
        |metricScalarAt h (Φ p) - 1| ≤ 4323 * η ∧
        K.carrier ⊆ riemannianBallOf h (Φ z) (2*(r+s)) := by
  obtain ⟨p,z,hp,hz,old,K0,hK0,hmodel,hcenter,hmap,hfront,_,hside,hscalar⟩ :=
    exists_window_spatial_cap_frontier_of_metric_close D r eps heps hsmall hr hfit hs
      g hη hηsmall hηeps hclose
  obtain ⟨nk,_,hnk,_⟩ := old.exists_image_of_local_isometry Φ hΦ hinj hmetric
  obtain ⟨F,hsource,_,hF⟩ := LocalDiffeomorph.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn
    (fun x : (univ : Set (standardCapWindow D)) => hΦ x.val) isOpen_univ
    (show (univ : Set (standardCapWindow D)).Nonempty from ⟨z,mem_univ _⟩) hinj.injOn
  have hKsource : K0.carrier ⊆ F.source := hsource ▸ subset_univ _
  let K := K0.map F hKsource
  have hK : K.carrier = Φ '' K0.carrier := by
    change F '' K0.carrier = _
    exact congrArg (fun f : standardCapWindow D → M => f '' K0.carrier) hF
  have hnkeq : ∀ q t, nk.map (q,t) = Φ (old.map (q,t)) := fun q t => hnk (q,t)
  have hrs : 0 < r+s := by linarith only [transitionEnd_pos, hr, hs.1]
  refine ⟨p,z,hp,hz,nk,K,hK.trans (congrArg (fun V => Φ '' V) hK0),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · let dil := (LinearEquiv.smulOfNeZero ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (r+s)
      hrs.ne').toContinuousLinearEquiv.toDiffeomorph
    let inc := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (standardCapWindow D) ⟨z⟩
    have hinc : inc.target = (standardCapWindow D : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :=
      (standardCapWindow D).openPartialHomeomorphSubtypeCoe_target ⟨z⟩
    let B := dil.toPartialDiffeomorph.trans inc.symm
    have hballD : Metric.closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (r+s) ⊆ standardCapWindow D := by
      intro y hy
      have hn : ‖y‖ ≤ r+s := by simpa only [Metric.mem_closedBall,dist_zero_right,mem_ofPred_eq]
        using hy
      change ‖y‖ < D+1
      linarith only [hn, hfit, hs.2]
    have hdil : dil '' Metric.closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1 =
        Metric.closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (r+s) := by
      change (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => (r+s) • y) '' Metric.closedBall 0 1 = _
      rw [Set.image_smul,smul_closedBall' hrs.ne']
      simp only [smul_zero,Real.norm_eq_abs,abs_of_pos hrs,mul_one]
    have hBsource : Metric.closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1 ⊆ B.source := by
      intro y hy
      refine ⟨mem_univ _,?_⟩
      change dil y ∈ inc.target
      rw [hinc]
      exact hballD (hdil ▸ mem_image_of_mem dil hy)
    have hBimage : B '' Metric.closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1 = K0.carrier := by
      rw [hK0]
      apply Set.ext
      intro y
      constructor
      · rintro ⟨a,ha,rfl⟩
        have haD := hballD (hdil ▸ mem_image_of_mem dil ha)
        change ‖(inc.symm (dil a)).val‖ ≤ r+s
        have he : (inc.symm (dil a)).val = dil a := by
          exact inc.right_inv' (hinc.symm ▸ haD)
        rw [he]
        have hm : dil a ∈ Metric.closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (r+s) :=
          hdil ▸ mem_image_of_mem dil ha
        simpa only [Metric.mem_closedBall,dist_zero_right] using hm
      · intro hy
        have hyball : y.val ∈ Metric.closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (r+s) := by
          simpa only [Metric.mem_closedBall,dist_zero_right,mem_ofPred_eq] using hy
        obtain ⟨a,ha,hea⟩ := hdil.symm ▸ hyball
        refine ⟨a,ha,?_⟩
        change inc.symm (dil a) = y
        rw [hea]
        exact inc.left_inv' (mem_univ y)
    change Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore (F '' K0.carrier))
    refine ⟨DifferentialGeometry.Topology.ThreeManifold.CapCore.ball (B.trans F) (fun y hy => ⟨hBsource hy,?_⟩) ?_⟩
    · exact hKsource (hBimage ▸ mem_image_of_mem B hy)
    · change (F ∘ B) '' Metric.closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1 = F '' K0.carrier
      exact (Set.image_image (f := B) (g := F) (s := Metric.closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
        1)).symm.trans
        (congrArg (fun V => F '' V) hBimage)
  · change Φ z ∈ interior (F '' K0.carrier)
    rw [← K0.image_interior F hKsource]
    exact ⟨z,hcenter,congrFun hF z⟩
  · intro x hx
    have hxint : x ∈ interior K0.carrier := by
      rw [hK0]
      let O : Set (standardCapWindow D) := {y | ‖y.val‖ < r+s}
      have hO : IsOpen O := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
      exact mem_interior.mpr ⟨O,(fun y hy => show ‖y.val‖ ≤ r+s from hy.le),hO,hx⟩
    change Φ x ∈ interior (F '' K0.carrier)
    rw [← K0.image_interior F hKsource]
    exact ⟨x,hxint,congrFun hF x⟩
  · intro w
    exact ⟨old.map w.val,hmap w,hnk w.val⟩
  · change frontier (F '' K0.carrier) = _
    rw [← K0.image_frontier F hKsource,hfront,hF,← Set.range_comp]
    exact congrArg Set.range (funext fun q => (hnkeq q s).symm)
  · exact nk.isSmoothEmbedding_level (abs_lt.mpr hs)
  · intro q t ht
    rw [hK,hnkeq,hinj.mem_set_image]
    exact hside q t ht
  · have hsc := (curvature_of_injective_local_isometry g h Φ hΦ hinj hmetric p).1
    rwa [hsc] at hscalar
  · have hR : r+s < r+eps⁻¹ := by linarith only [hs.2]
    have hRD : r+eps⁻¹ < D := (lt_add_one _).trans_le hfit
    have hnorm : ∀ x : standardCapWindow D, ‖x.val‖ ≤ r+eps⁻¹ →
        metricDerivNorm 0 g (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D))
          (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) x ≤ 1 := by
      intro x hx
      have hh := metricDerivNorm_lt_of_sup_lt _ _ _ _ _ hclose (Nat.zero_le _) hx
      exact hh.le.trans (hηsmall.trans (by norm_num))
    obtain ⟨z',hz',hball⟩ := DifferentialGeometry.Geometry.Neck.window_image_closedBall_subset_ball_of_metric_close
      h hrs hR hRD Φ hΦ hinj g hmetric hnorm
    have hzz : z' = z := Subtype.ext (hz'.trans hz.symm)
    rw [hzz] at hball
    rw [hK,hK0]
    exact hball

universe u

theorem eventually_spatial_cap_frontier_of_metric_cp_convergence
    (D r eps : ℝ) (heps : 0 < eps) (hsmall : eps < 1 / 11)
    (hr : transitionEnd + eps⁻¹ + 1 < r) (hfit : r + eps⁻¹ + 1 ≤ D)
    (N : ℕ) (hN : ⌈eps⁻¹⌉₊ ≤ N)
    (g : ℕ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (standardCapWindow D))
    (hconv : MetricCPConvergenceOn {x : standardCapWindow D | ‖x.val‖ ≤ r+eps⁻¹} N g
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)))
    (P : ℕ → Type u) [∀ n, TopologicalSpace (P n)] [∀ n, ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (P n)]
    [∀ n, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (P n)] [∀ n, T2Space (P n)]
    (h : ∀ n, SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P n))
    (Φ : ∀ n, standardCapWindow D → P n)
    (hΦ : ∀ n, IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (Φ n)) (hinj : ∀ n, Injective (Φ n))
    (hmetric : ∀ n (x : standardCapWindow D) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
      (g n).inner x v w = (h n).inner (Φ n x)
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Φ n) x v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Φ n) x w)) :
    ∀ᶠ n in Filter.atTop,
      ∃ (p z : standardCapWindow D), p.val = r • (spherePoint : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∧ z.val = 0 ∧
        ∃ (nk : SpatialNeck (h n) eps (Φ n p)) (K : CompactDomain (P n)),
          K.carrier = Φ n '' {x : standardCapWindow D | ‖x.val‖ ≤ r} ∧
          Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧ Φ n z ∈ interior K.carrier ∧
          (∀ x : standardCapWindow D, ‖x.val‖ ≤ transitionEnd →
            Φ n x ∈ interior K.carrier) ∧
          (∀ w : neckBuffer eps, ∃ x : standardCapWindow D,
            x.val = (r+w.val.2) • (w.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∧ nk.map w.val = Φ n x) ∧
          frontier K.carrier = range (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (q,0)) ∧
          IsSmoothEmbedding SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (q,0)) ∧
          (∀ q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, ∀ t : ℝ, t ∈ Ioo (-eps⁻¹) eps⁻¹ →
            (nk.map (q,t) ∈ K.carrier ↔ t ≤ 0)) ∧
          |metricScalarAt (h n) (Φ n p) - 1| ≤ eps ∧
          K.carrier ⊆ riemannianBallOf (h n) (Φ n z) (2*r) := by
  let η : ℝ := min (1 / 40000) (eps / 20000) / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hηsmall : η ≤ 1 / 40000 := by
    have h := min_le_left (1 / 40000 : ℝ) (eps / 20000)
    dsimp [η]
    linarith
  have hηeps : 20000 * η ≤ eps := by
    have h := min_le_right (1 / 40000 : ℝ) (eps / 20000)
    dsimp [η]
    linarith
  have hK : IsCompact {x : standardCapWindow D | ‖x.val‖ ≤ r+eps⁻¹} := by
    have hc : IsCompact {x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace | ‖x‖ ≤ r+eps⁻¹} := by
      simpa only [Metric.closedBall, dist_zero_right] using
        isCompact_closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (r+eps⁻¹)
    exact _root_.Topology.IsInducing.subtypeVal.isCompact_preimage' hc (by
      intro x hx
      refine ⟨⟨x, ?_⟩, rfl⟩
      change ‖x‖ < D+1
      change ‖x‖ ≤ r+eps⁻¹ at hx
      linarith)
  obtain ⟨n₀, hn₀⟩ := hconv η hη
  refine Filter.eventually_atTop.mpr ⟨n₀, ?_⟩
  intro n hn
  have hclose : metricDerivENormSupOn {x : standardCapWindow D | ‖x.val‖ ≤ r+eps⁻¹}
      ⌈eps⁻¹⌉₊ (g n) (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) < ENNReal.ofReal η := by
    apply (metricDerivENormSupOn_mono (subset_refl _) hN (g n) _ _).trans_lt
    rw [metricDerivENormSupOn_eq_ofReal_of_isCompact hK]
    exact (ENNReal.ofReal_lt_ofReal_iff hη).mpr (hn₀ n hn)
  have hs : (0 : ℝ) ∈ Ioo (-eps⁻¹) eps⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr heps), inv_pos.mpr heps⟩
  obtain ⟨p,z,hp,hz,nk,K,hcarrier,hcap,hzero,hinterior,hmap,hfront,hemb,hside,hscalar,hball⟩ :=
    exists_spatial_cap_frontier_of_window_metric_close D r eps heps hsmall hr hfit hs
      (g n) (h n) (Φ n) (hΦ n) (hinj n) (hmetric n) hη hηsmall hηeps hclose
  refine ⟨p,z,hp,hz,nk,K,?_,hcap,hzero,?_,hmap,hfront,hemb,?_,?_,?_⟩
  · simpa only [add_zero] using hcarrier
  · intro x hx
    apply hinterior x
    linarith [inv_pos.mpr heps]
  · simpa only [zero_add] using hside
  · exact hscalar.trans (by linarith)
  · simpa only [add_zero] using hball

theorem eventually_spatial_cap_frontier_with_ball_of_metric_cp_convergence
    (D r eps depth : ℝ) (heps : 0 < eps) (hsmall : eps < 1 / 11)
    (hr : transitionEnd + eps⁻¹ + 1 < r) (hfit : r + eps⁻¹ + 1 ≤ D)
    (hdepth : 2 * transitionEnd + depth < r / 2)
    (N : ℕ) (hN : ⌈eps⁻¹⌉₊ ≤ N)
    (g : ℕ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (standardCapWindow D))
    (hconv : MetricCPConvergenceOn {x : standardCapWindow D | ‖x.val‖ ≤ r+eps⁻¹} N g
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)))
    (P : ℕ → Type u) [∀ n, TopologicalSpace (P n)] [∀ n, ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (P n)]
    [∀ n, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (P n)] [∀ n, T2Space (P n)]
    (h : ∀ n, SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P n))
    (Φ : ∀ n, standardCapWindow D → P n)
    (hΦ : ∀ n, IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (Φ n)) (hinj : ∀ n, Injective (Φ n))
    (hmetric : ∀ n (x : standardCapWindow D) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
      (g n).inner x v w = (h n).inner (Φ n x)
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Φ n) x v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Φ n) x w)) :
    ∀ᶠ n in Filter.atTop,
      ∃ (p z : standardCapWindow D), p.val = r • (spherePoint : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∧ z.val = 0 ∧
        ∃ (nk : SpatialNeck (h n) eps (Φ n p)) (K : CompactDomain (P n)),
          K.carrier = Φ n '' {x : standardCapWindow D | ‖x.val‖ ≤ r} ∧
          Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧ Φ n z ∈ interior K.carrier ∧
          (∀ x : standardCapWindow D, ‖x.val‖ ≤ transitionEnd →
            Φ n x ∈ interior K.carrier ∧ 1 / 2 < metricScalarAt (h n) (Φ n x) ∧
              riemannianBallOf (h n) (Φ n x) depth ⊆ interior K.carrier) ∧
          (∀ w : neckBuffer eps, ∃ x : standardCapWindow D,
            x.val = (r+w.val.2) • (w.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∧ nk.map w.val = Φ n x) ∧
          frontier K.carrier = range (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (q,0)) ∧
          IsSmoothEmbedding SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (fun q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (q,0)) ∧
          (∀ q : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, ∀ t : ℝ, t ∈ Ioo (-eps⁻¹) eps⁻¹ →
            (nk.map (q,t) ∈ K.carrier ↔ t ≤ 0)) ∧
          |metricScalarAt (h n) (Φ n p) - 1| ≤ eps ∧
          K.carrier ⊆ riemannianBallOf (h n) (Φ n z) (2*r) := by
  have hinv : (11 : ℝ) < eps⁻¹ := by
    have hh := one_div_lt_one_div_of_lt heps hsmall
    norm_num at hh
    exact hh
  have htwo : 2 ≤ N := by
    have hh := (Nat.le_ceil eps⁻¹).trans (Nat.cast_le.mpr hN)
    have hn : (2 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast hn
  have hcompact : IsCompact {x : standardCapWindow D | ‖x.val‖ ≤ r+eps⁻¹} := by
    have hc : IsCompact {x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace | ‖x‖ ≤ r+eps⁻¹} := by
      simpa only [Metric.closedBall, dist_zero_right] using
        isCompact_closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (r+eps⁻¹)
    exact _root_.Topology.IsInducing.subtypeVal.isCompact_preimage' hc (by
      intro x hx
      refine ⟨⟨x, ?_⟩, rfl⟩
      change ‖x‖ < D+1
      change ‖x‖ ≤ r+eps⁻¹ at hx
      linarith)
  obtain ⟨η, C, hη, hC, hscalar⟩ :=
    DifferentialGeometry.Geometry.Neck.exists_uniform_window_scalar_bounds_of_metric_close D (r+eps⁻¹) (by linarith)
  obtain ⟨n₀, hn₀⟩ := hconv (min (1 / 2) η) (lt_min (by norm_num) hη)
  filter_upwards [eventually_spatial_cap_frontier_of_metric_cp_convergence
    D r eps heps hsmall hr hfit N hN g hconv P h Φ hΦ hinj hmetric,
    Filter.eventually_ge_atTop n₀] with n hn hnlarge
  obtain ⟨p,z,hp,hz,nk,K,hcarrier,hcap,hzero,hmarks,hmap,hfront,hemb,hside,hsc,hball⟩ := hn
  have hclose : metricDerivENormSupOn {x : standardCapWindow D | ‖x.val‖ ≤ r+eps⁻¹}
      N (g n) (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) < ENNReal.ofReal (min (1 / 2) η) := by
    rw [metricDerivENormSupOn_eq_ofReal_of_isCompact hcompact]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_min (by norm_num) hη)).mpr (hn₀ n hnlarge)
  have hquad := hclose.trans_le (ENNReal.ofReal_le_ofReal (min_le_left (1 / 2 : ℝ) η))
  have hclose₂ : metricDerivENormSupOn {x : standardCapWindow D | ‖x.val‖ ≤ r+eps⁻¹}
      2 (g n) (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) < ENNReal.ofReal η := by
    exact (metricDerivENormSupOn_mono (subset_refl _) htwo (g n) _ _).trans_lt
      (hclose.trans_le (ENNReal.ofReal_le_ofReal (min_le_right (1 / 2 : ℝ) η)))
  have himage : Φ n '' {x : standardCapWindow D | ‖x.val‖ < r} ⊆ interior K.carrier := by
    apply interior_maximal ?_ ((hΦ n).isOpenMap _
      (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const))
    rw [hcarrier]
    exact image_mono (fun x hx => show ‖x.val‖ ≤ r from hx.le)
  refine ⟨p,z,hp,hz,nk,K,hcarrier,hcap,hzero,?_,hmap,hfront,hemb,hside,hsc,hball⟩
  intro x hx
  have hxR : ‖x.val‖ ≤ r+eps⁻¹ := by linarith
  have hscx := (hscalar (g n) hclose₂ x hxR).1
  rw [(curvature_of_injective_local_isometry (g n) (h n) (Φ n) (hΦ n) (hinj n)
    (hmetric n) x).1] at hscx
  refine ⟨hmarks x hx, hscx, ?_⟩
  apply subset_trans ?_ himage
  apply DifferentialGeometry.Geometry.Neck.window_ball_subset_image_ball_of_metric_bounds (h n) (R := r)
    (L := 2) (U := 2) (d := 0) (by linarith) (by norm_num) (by norm_num)
    le_rfl (Φ n) (hΦ n) (hinj n) ?_ ?_ x (by linarith) (Φ n x) ?_ ?_
  · intro y hy v
    have hb := inner_bounds_of_metricDerivENormSupOn_lt
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) (g n) hquad
      (show ‖y.val‖ ≤ r+eps⁻¹ by linarith) v
    simp only [SmoothRiemannianMetric.restrictOpen_inner, hmetric n] at hb
    linarith only [hb.1, hb.2, metric_inner_self_nonneg DifferentialGeometry.Geometry.Neck.metric y.val v]
  · intro y hy v
    have hb := inner_bounds_of_metricDerivENormSupOn_lt
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) (g n) hquad
      (show ‖y.val‖ ≤ r+eps⁻¹ by linarith) v
    simp only [SmoothRiemannianMetric.restrictOpen_inner, hmetric n] at hb
    linarith only [hb.1, hb.2, metric_inner_self_nonneg DifferentialGeometry.Geometry.Neck.metric y.val v]
  · simp only [riemannianEDistOf_self, ENNReal.ofReal_zero, le_refl]
  · linarith

open Filter

private theorem spatialNeck_map_cast_metric
    {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold Background.ThreeModel ∞ M]
    {g h : SmoothRiemannianMetric Background.ThreeModel M} {eps : ℝ} {x : M}
    (heq : g = h) (nk : SpatialNeck g eps x) : (heq ▸ nk : SpatialNeck h eps x).map = nk.map := by
  cases heq
  rfl

theorem eventually_spatial_cap_of_rescaled_window_convergence
    (D r eps : ℝ) (heps : 0 < eps) (hsmall : eps < 1 / 11)
    (hr : transitionEnd + eps⁻¹ + 1 < r) (hfit : r + eps⁻¹ + 1 ≤ D)
    (hdepth : 2 * transitionEnd + 2000 < r / 2)
    (N : ℕ) (hN : ⌈eps⁻¹⌉₊ ≤ N)
    (g : ℕ → SmoothRiemannianMetric Background.ThreeModel (standardCapWindow D))
    (hconv : MetricCPConvergenceOn {y : standardCapWindow D | ‖y.val‖ ≤ r+eps⁻¹} N g
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)))
    (P : ℕ → Type u) [∀ n, TopologicalSpace (P n)] [∀ n, ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (P n)]
    [∀ n, IsManifold Background.ThreeModel ∞ (P n)] [∀ n, T2Space (P n)]
    (h : ∀ n, SmoothRiemannianMetric Background.ThreeModel (P n)) (q : ℕ → ℝ) (hq : ∀ n, 0 < q n)
    (Φ : ∀ n, standardCapWindow D → P n)
    (hΦ : ∀ n, IsLocalDiffeomorph Background.ThreeModel Background.ThreeModel ∞ (Φ n)) (hinj : ∀ n, Injective (Φ n))
    (hmetric : ∀ n (y : standardCapWindow D) (v w : TangentSpace Background.ThreeModel y),
      (g n).inner y v w = (scaleMetric (q n) (hq n) (h n)).inner (Φ n y)
        (mfderiv Background.ThreeModel Background.ThreeModel (Φ n) y v) (mfderiv Background.ThreeModel Background.ThreeModel (Φ n) y w)) : ∀ᶠ n in atTop, ∃ (p : standardCapWindow D) (nk : SpatialNeck (h n) eps (Φ n p)) (K : CompactDomain (P n)),
        K.carrier = Φ n '' {y : standardCapWindow D | ‖y.val‖ ≤ r} ∧
        Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧
        (∀ u : standardCapWindow D, ‖u.val‖ ≤ transitionEnd →
          0 < metricScalarAt (h n) (Φ n u) ∧ Φ n u ∈ interior K.carrier ∧
          riemannianBallOf (h n) (Φ n u)
            (1000 / Real.sqrt (metricScalarAt (h n) (Φ n u))) ⊆ interior K.carrier) ∧
        frontier K.carrier = range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (z, 0)) ∧
        (∀ v : neckBuffer eps, ∃ y : standardCapWindow D,
          y.val = (r + v.val.2) • (v.val.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∧ nk.map v.val = Φ n y) := by
  have hcap := eventually_spatial_cap_frontier_with_ball_of_metric_cp_convergence
    D r eps 2000 heps hsmall hr hfit hdepth N hN g hconv P
    (fun n => scaleMetric (q n) (hq n) (h n)) Φ hΦ hinj hmetric
  filter_upwards [hcap] with n hn
  obtain ⟨p, tip, hp, htip, nk, K, hK, hcore, htipin, hmarks, hmap, hfront,
    hsmooth, hside, hscalar, hball⟩ := hn
  have heq : scaleMetric (q n)⁻¹ (inv_pos.mpr (hq n)) (scaleMetric (q n) (hq n) (h n)) = h n := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    simp only [scaleMetric_inner]
    rw [← mul_assoc, inv_mul_cancel₀ (hq n).ne', one_mul]
  let neck := nk.scaleMetric (q n)⁻¹ (inv_pos.mpr (hq n))
  let out : SpatialNeck (h n) eps (Φ n p) := heq ▸ neck
  have hout : out.map = nk.map :=
    (spatialNeck_map_cast_metric heq neck).trans (nk.scaleMetric_map _ _)
  refine ⟨p, out, K, hK, hcore, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨hmarkin, hmarkscalar, hmarkball⟩ := hmarks u hu
    have hRpos : 0 < metricScalarAt (h n) (Φ n u) := by
      rw [metricScalarAt_scaleMetric] at hmarkscalar
      exact (mul_pos_iff.mp ((by norm_num : (0 : ℝ) < 1/2).trans hmarkscalar)).elim
        (fun hh => hh.2) (fun hh => ((inv_pos.mpr (hq n)).not_gt hh.1).elim)
    have hroot : (1/2 : ℝ) < Real.sqrt
        (metricScalarAt (scaleMetric (q n) (hq n) (h n)) (Φ n u)) := by
      have hs := Real.sq_sqrt ((by norm_num : (0 : ℝ) ≤ 1/2).trans hmarkscalar.le)
      nlinarith [Real.sqrt_nonneg (metricScalarAt (scaleMetric (q n) (hq n) (h n)) (Φ n u))]
    have hrad : Real.sqrt (q n) * (1000 / Real.sqrt (metricScalarAt (h n) (Φ n u))) < 2000 := by
      have heq : Real.sqrt (metricScalarAt (scaleMetric (q n) (hq n) (h n)) (Φ n u)) =
          Real.sqrt (metricScalarAt (h n) (Φ n u)) / Real.sqrt (q n) := by
        rw [metricScalarAt_scaleMetric, inv_mul_eq_div, Real.sqrt_div hRpos.le]
      rw [heq] at hroot
      have hh := (lt_div_iff₀ (Real.sqrt_pos.mpr (hq n))).mp hroot
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ (Real.sqrt_pos.mpr hRpos)).mpr
      nlinarith
    have hcapture : riemannianBallOf (h n) (Φ n u)
        (1000 / Real.sqrt (metricScalarAt (h n) (Φ n u))) ⊆ interior K.carrier := by
      rw [← riemannianBallOf_scaleMetric (q n) (hq n)]
      exact (riemannianBallOf_mono _ _ hrad.le).trans hmarkball
    exact ⟨hRpos, hmarkin, hcapture⟩
  · simpa only [hout] using hfront
  · simpa only [hout] using hmap

end DifferentialGeometry.RicciFlow.Surgery.StandardCap

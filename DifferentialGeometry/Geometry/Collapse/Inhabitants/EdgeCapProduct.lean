module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Geometry.Comparison.RadialHessianLowerBound
public import DifferentialGeometry.Geometry.Curvature.ContinuousEvaluation
public import DifferentialGeometry.Geometry.Neck.StandardCapMetric
public import DifferentialGeometry.Geometry.Metric.Completeness.ProperMap
public import DifferentialGeometry.Geometry.Metric.Pullback.Immersion
public import DifferentialGeometry.Geometry.Metric.RadialCurvature
public import DifferentialGeometry.Topology.Manifold.Orientation
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean
public import DifferentialGeometry.Geometry.Metric.PullbackCompleteness
public import DifferentialGeometry.Topology.Manifold.LinearRechart
public import DifferentialGeometry.Geometry.Metric.Euclidean.Curvature
public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Cross
public import DifferentialGeometry.Geometry.Curvature.Product
public import DifferentialGeometry.Geometry.Metric.Product.Completeness

@[expose] public section

set_option autoImplicit false

noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff InnerProductSpace Topology
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

namespace DifferentialGeometry.Geometry.Collapse.Inhabitants

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)
open DifferentialGeometry.Geometry.Neck (metric)
def planeMap : E2 →L[ℝ] E3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _i : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i : Fin 3 =>
      if i = 0 then PiLp.proj 2 (fun _j : Fin 2 => ℝ) 0
      else if i = 1 then PiLp.proj 2 (fun _j : Fin 2 => ℝ) 1 else 0))
theorem planeMap_inner (x y : E2) : ⟪planeMap x, planeMap y⟫_ℝ = ⟪x, y⟫_ℝ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_succ, planeMap]
def planeEmbedding : E2 →ₗᵢ[ℝ] E3 where
  toLinearMap := planeMap.toLinearMap
  norm_map' x := by
    change ‖planeMap x‖ = ‖x‖
    have h := planeMap_inner x x
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (planeMap x), norm_nonneg x]
def surfaceMetric : SmoothRiemannianMetric (𝓡 2) E2 :=
  metric.pullback planeMap planeMap.contDiff.contMDiff
    (fun x => by rw [ContinuousLinearMap.mfderiv_eq planeMap]; exact planeEmbedding.injective)
theorem surfaceMetric_inner (x v w : E2) :
    surfaceMetric.inner x v w = metric.inner (planeMap x) (planeMap v) (planeMap w) := by
  change metric.inner (planeMap x) (mfderiv (𝓡 2) (𝓡 3) planeMap x v)
    (mfderiv (𝓡 2) (𝓡 3) planeMap x w) = _
  rw [ContinuousLinearMap.mfderiv_eq planeMap]
  rfl

def surfaceTargets : Prop :=
  DifferentialGeometry.RiemannianMetricComplete surfaceMetric ∧
    (∀ x : E2, Comparison.SectionalBoundedBelowAt surfaceMetric x 0) ∧
    Nonempty (ManifoldOrientation (𝓡 2) E2 2)

theorem surfaceOrientation : Nonempty (ManifoldOrientation (𝓡 2) E2 2) :=
  DifferentialGeometry.Topology.Manifold.exists_manifoldOrientation_of_simply_connected (by simp)

theorem surfaceMetric_inner_radial {x : E2} (hx : x ≠ 0) (v w : E2) :
    surfaceMetric.inner x v w =
      radialBilinearField DifferentialGeometry.Geometry.Neck.warpingFunction x v w := by
  have hF : planeMap x ≠ 0 := by
    intro h
    apply hx
    apply planeEmbedding.injective
    change planeMap x = planeMap 0
    simpa using h
  have hn : ‖planeMap x‖ = ‖x‖ := planeEmbedding.norm_map x
  rw [surfaceMetric_inner,
    DifferentialGeometry.Geometry.Neck.metric_inner_of_ne_zero hF]
  simp only [radialBilinearField_apply, hn, planeMap_inner]
theorem surfaceRm_away {x : E2} (hx : x ≠ 0) (u v : E2) :
    0 ≤ metricRm04StandardAt surfaceMetric x u v v u := by
  have hg : (fun y : E2 => tangentBilinearFormToModel y (surfaceMetric.inner y)) =ᶠ[𝓝 x]
      radialBilinearField DifferentialGeometry.Geometry.Neck.warpingFunction := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    ext a b
    exact surfaceMetric_inner_radial hy a b
  apply metricRm04StdAt_radialBilinearField_nonneg surfaceMetric hg
    DifferentialGeometry.Geometry.Neck.contDiff_warpingFunction hx
    (DifferentialGeometry.Geometry.Neck.warpingFunction_pos (norm_pos_iff.mpr hx))
    (DifferentialGeometry.Geometry.Neck.deriv_deriv_warpingFunction_nonpos
      (norm_nonneg x))
  rw [abs_of_nonneg
    (DifferentialGeometry.Geometry.Neck.deriv_warpingFunction_nonneg (norm_nonneg x))]
  exact DifferentialGeometry.Geometry.Neck.deriv_warpingFunction_le_one ‖x‖

theorem surfaceRm_nonneg (x u v : E2) : 0 ≤ metricRm04StandardAt surfaceMetric x u v v u := by
  have hslot (a : E2) :
      Continuous (fun y : E2 => (⟨y, a⟩ : TangentBundle (𝓡 2) E2)) := by
    exact (tangentBundleModelSpaceHomeomorph (𝓡 2)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hc : Continuous (fun y : E2 => metricRm04StandardAt surfaceMetric y u v v u) :=
    DifferentialGeometry.Geometry.continuous_sectional_contraction surfaceMetric id continuous_id
      (fun _y => u) (fun _y => v) (hslot u) (hslot v)
  have hclosed : IsClosed {y : E2 | 0 ≤ metricRm04StandardAt surfaceMetric y u v v u} :=
    isClosed_Ici.preimage hc
  have hsub : ({(0 : E2)}ᶜ : Set E2) ⊆
      {y : E2 | 0 ≤ metricRm04StandardAt surfaceMetric y u v v u} := by
    intro y hy
    exact surfaceRm_away (by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hy) u v
  have hclosure := hclosed.closure_subset_iff.mpr hsub
  rw [closure_compl_singleton] at hclosure
  exact hclosure (Set.mem_univ x)
theorem surfaceSectional (x : E2) : Comparison.SectionalBoundedBelowAt surfaceMetric x 0 := by
  intro u v
  simpa only [zero_mul] using surfaceRm_nonneg x u v

def smoothRadius (x : E2) : ℝ := Real.sqrt (1 + ‖x‖ ^ 2)
theorem smoothRadius_contDiff : ContDiff ℝ ∞ smoothRadius := by
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun x => by positivity)
theorem norm_le_smoothRadius (x : E2) : ‖x‖ ≤ smoothRadius x := by
  have hsq := Real.sq_sqrt (show 0 ≤ 1 + ‖x‖ ^ 2 by positivity)
  have h0 := Real.sqrt_nonneg (1 + ‖x‖ ^ 2)
  dsimp [smoothRadius]
  nlinarith [norm_nonneg x]
theorem smoothRadius_isProper : IsProperMap smoothRadius := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨smoothRadius_contDiff.continuous, ?_⟩
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  apply (isCompact_closedBall (0 : E2) R).of_isClosed_subset
    (hK.isClosed.preimage smoothRadius_contDiff.continuous)
  intro x hx
  have hr : dist (smoothRadius x) 0 ≤ R := hR hx
  have hf0 : 0 ≤ smoothRadius x := Real.sqrt_nonneg _
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hf0] at hr
  simpa only [Metric.mem_closedBall, dist_zero_right] using (norm_le_smoothRadius x).trans hr

theorem smoothRadius_mfderiv (x v : E2) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) smoothRadius x v = ⟪x, v⟫_ℝ / smoothRadius x := by
  have hs : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hf := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1).sqrt hs.ne'
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (fun y : E2 => Real.sqrt (1 + ‖y‖ ^ 2)) x v = _
  rw [hf.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, smoothRadius]
  ring

theorem smoothRadius_fderiv (x v : E2) :
    fderiv ℝ smoothRadius x v = ⟪x, v⟫_ℝ / smoothRadius x := by
  have h := smoothRadius_mfderiv x v
  rw [mfderiv_eq_fderiv] at h
  change fderiv ℝ smoothRadius x v = _ at h
  exact h
theorem smoothRadius_speed_bound (x v : E2) :
    ‖fderiv ℝ smoothRadius x v‖ ≤
      Real.sqrt (surfaceMetric.inner x v v) := by
  rw [smoothRadius_fderiv, Real.norm_eq_abs]
  by_cases hx : x = 0
  · subst x
    simp only [inner_zero_left, zero_div, abs_zero]
    exact Real.sqrt_nonneg _
  · have hF : planeMap x ≠ 0 := by
      intro h
      apply hx
      apply planeEmbedding.injective
      change planeMap x = planeMap 0
      simpa using h
    have hn : ‖planeMap x‖ = ‖x‖ := planeEmbedding.norm_map x
    have hrad : (⟪x, v⟫_ℝ / ‖x‖) ^ 2 ≤ surfaceMetric.inner x v v := by
      have h := DifferentialGeometry.Geometry.Neck.inner_sq_le_metric hF (planeMap v)
      simpa only [NormedSpace.normalize, real_inner_smul_left, hn, planeMap_inner,
        surfaceMetric_inner, div_eq_mul_inv, mul_comm] using h
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hmul : ⟪x, v⟫_ℝ ^ 2 ≤ surfaceMetric.inner x v v * ‖x‖ ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hnorm)).mp (by simpa only [div_pow] using hrad)
    have hg : 0 ≤ surfaceMetric.inner x v v := metric_inner_self_nonneg surfaceMetric x v
    have hs : 0 < smoothRadius x := Real.sqrt_pos.mpr (by positivity)
    have hs2 : smoothRadius x ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hdf2 : |⟪x, v⟫_ℝ / smoothRadius x| ^ 2 ≤ surfaceMetric.inner x v v := by
      rw [sq_abs, div_pow]
      apply (div_le_iff₀ (sq_pos_of_pos hs)).mpr
      rw [hs2]
      nlinarith
    have hg2 := Real.sq_sqrt hg
    have h0 := Real.sqrt_nonneg (surfaceMetric.inner x v v)
    nlinarith [abs_nonneg (⟪x, v⟫_ℝ / smoothRadius x)]
theorem surfaceComplete : DifferentialGeometry.RiemannianMetricComplete surfaceMetric := by
  apply DifferentialGeometry.RiemannianMetricComplete.of_isProperMap_of_mfderiv_bound
    surfaceMetric (C := (1 : NNReal))
    (smoothRadius_contDiff.contMDiff.of_le (by decide)) smoothRadius_isProper (by norm_num)
  intro x v
  rw [mfderiv_eq_fderiv]
  change ‖fderiv ℝ smoothRadius x v‖ ≤ (1 : ℝ) * Real.sqrt (surfaceMetric.inner x v v)
  simpa only [one_mul] using smoothRadius_speed_bound x v

theorem surface_targets : surfaceTargets :=
  ⟨surfaceComplete, surfaceSectional, surfaceOrientation⟩

end DifferentialGeometry.Geometry.Collapse.Inhabitants


namespace DifferentialGeometry.Geometry.Collapse.Inhabitants

theorem surfaceMetric_le_euclidean (x v : E2) :
    surfaceMetric.inner x v v ≤ ‖v‖ ^ 2 := by
  rw [surfaceMetric_inner]
  have h := DifferentialGeometry.Geometry.Neck.metric_inner_le
    (planeMap x) (planeMap v)
  have hn : ‖planeMap v‖ = ‖v‖ := planeEmbedding.norm_map v
  simpa only [hn] using h

theorem surfaceEDist_le_euclidean (x y : E2) :
    riemannianEDistOf surfaceMetric x y ≤
      riemannianEDistOf (euclideanMetric (E := E2)) x y := by
  apply edistOf_mono
  intro z v
  change surfaceMetric.inner z v v ≤ @inner ℝ E2 inferInstance v v
  exact (surfaceMetric_le_euclidean z v).trans_eq
    (real_inner_self_eq_norm_sq (F := E2) (show E2 from v)).symm

def scaledCapMetric (ε : ℝ) (hε : 0 < ε) : SmoothRiemannianMetric (𝓡 2) E2 :=
  scaleMetric (ε ^ 2) (pow_pos hε 2) surfaceMetric

theorem scaledCapComplete (ε : ℝ) (hε : 0 < ε) :
    RiemannianMetricComplete (scaledCapMetric ε hε) :=
  surfaceComplete.scaleMetric (ε ^ 2) (pow_pos hε 2)

theorem scaledCapRm (ε : ℝ) (hε : 0 < ε) (x : E2) (u v : TangentSpace (𝓡 2) x) :
    0 ≤ metricRm04StandardAt (scaledCapMetric ε hε) x u v v u := by
  rw [scaledCapMetric, DifferentialGeometry.Geometry.Curvature.metricRmStandard_scale]
  exact mul_nonneg (sq_nonneg ε) (surfaceRm_nonneg x u v)

def capProductMetric (ε : ℝ) (hε : 0 < ε) :
    SmoothRiemannianMetric (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × E2) :=
  (euclideanMetric (E := ℝ)).prod (scaledCapMetric ε hε)

theorem capProductComplete (ε : ℝ) (hε : 0 < ε) :
    RiemannianMetricComplete (capProductMetric ε hε) :=
  (euclideanMetric_complete (E := ℝ)).prod (scaledCapComplete ε hε)

def capProductCoordinates : (ℝ × E2) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓡 3⟯ E3 := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact ((LinearIsometryEquiv.prodComm ℝ ℝ E2).toContinuousLinearEquiv.trans
    (DifferentialGeometry.Topology.productModelEquiv 2)).toDiffeomorph

def capThreeMetric (ε : ℝ) (hε : 0 < ε) : SmoothRiemannianMetric (𝓡 3) E3 :=
  DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (capProductMetric ε hε) capProductCoordinates.symm

theorem capThreeComplete (ε : ℝ) (hε : 0 < ε) :
    RiemannianMetricComplete (capThreeMetric ε hε) :=
  DifferentialGeometry.Geometry.Metric.riemannianMetricComplete_pullbackMetricCross
    (capProductComplete ε hε) capProductCoordinates.symm

theorem capThree_pullback (ε : ℝ) (hε : 0 < ε) :
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (capThreeMetric ε hε) capProductCoordinates =
      capProductMetric ε hε :=
  (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_symm_eq_iff
    (Φ := capProductCoordinates.symm)
    (g := capProductMetric ε hε) (h := capThreeMetric ε hε)).mp rfl

theorem capThree_physical_inner (ε : ℝ) (hε : 0 < ε) (p : ℝ × E2)
    (v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p) :
    (capThreeMetric ε hε).inner (capProductCoordinates p)
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) capProductCoordinates p v)
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) capProductCoordinates p w) =
        (capProductMetric ε hε).inner p v w := by
  rw [← capThree_pullback ε hε, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]

theorem capProductRm (ε : ℝ) (hε : 0 < ε) (p : ℝ × E2)
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p) :
    0 ≤ metricRm04StandardAt (capProductMetric ε hε) p u v v u := by
  rw [capProductMetric, metricRm04StandardAt_apply,
    metricRm04At_productMetric_apply, euclideanMetric_metricRm04At_eq_zero]
  change 0 ≤ 0 + metricRm04StandardAt (scaledCapMetric ε hε) p.2 u.2 v.2 v.2 u.2
  simpa only [zero_add] using scaledCapRm ε hε p.2 u.2 v.2

theorem capThreeSectional (ε : ℝ) (hε : 0 < ε) (x : E3) :
    Comparison.SectionalBoundedBelowAt (capThreeMetric ε hε) x 0 := by
  intro u v
  rw [zero_mul, capThreeMetric, metricRm04Standard_pullbackCross]
  exact capProductRm ε hε _ _ _

theorem capThree_physical_product (ε : ℝ) (hε : 0 < ε) (p : ℝ × E2)
    (v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p) :
    (capThreeMetric ε hε).inner (capProductCoordinates p)
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) capProductCoordinates p v)
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) capProductCoordinates p w) =
        v.1 * w.1 + (scaledCapMetric ε hε).inner p.2 v.2 w.2 := by
  rw [capThree_physical_inner, capProductMetric, SmoothRiemannianMetric.prod_inner]
  change w.1 * v.1 + _ = v.1 * w.1 + _
  rw [mul_comm w.1 v.1]

theorem capThreeOrientation : Nonempty (ManifoldOrientation (𝓡 3) E3 3) :=
  DifferentialGeometry.Topology.Manifold.exists_manifoldOrientation_of_simply_connected (by simp)

theorem scaledCapEDist_le (ε : ℝ) (hε : 0 < ε) (x y : E2) :
    riemannianEDistOf (scaledCapMetric ε hε) x y ≤ ENNReal.ofReal (ε * dist x y) := by
  have hsqrt : Real.sqrt (ε ^ 2) = ε := by
    rw [Real.sqrt_sq_eq_abs, abs_of_pos hε]
  calc
    riemannianEDistOf (scaledCapMetric ε hε) x y =
        ENNReal.ofReal ε * riemannianEDistOf surfaceMetric x y := by
      rw [scaledCapMetric, edistOf_scale, hsqrt]
    _ ≤ ENNReal.ofReal ε * riemannianEDistOf (euclideanMetric (E := E2)) x y :=
      mul_le_mul_right (surfaceEDist_le_euclidean x y) _
    _ = ENNReal.ofReal (ε * dist x y) := by
      rw [show euclideanMetric (E := E2) = standardEuclideanMetric E2 from rfl,
        riemannianEDistOf_standardEuclideanMetric, edist_dist, ← ENNReal.ofReal_mul hε.le]

theorem smoothRadius_edist_le (x y : E2) :
    edist (smoothRadius x) (smoothRadius y) ≤ riemannianEDistOf surfaceMetric x y := by
  have h := edist_map_le_of_metric_mfderiv_bound surfaceMetric (C := (1 : NNReal))
    (by norm_num) (smoothRadius_contDiff.contMDiff.of_le (by decide))
    (fun z v => by
      rw [mfderiv_eq_fderiv]
      change ‖fderiv ℝ smoothRadius z v‖ ≤ (1 : ℝ) * Real.sqrt (surfaceMetric.inner z v v)
      simpa only [one_mul] using smoothRadius_speed_bound z v) x y
  simpa only [ENNReal.coe_one, one_mul] using h

def capHeight (ε : ℝ) (x : E2) : ℝ := ε * smoothRadius x

theorem capHeight_norm_le (ε : ℝ) (hε : 0 < ε) (x : E2) :
    ε * ‖x‖ ≤ capHeight ε x :=
  mul_le_mul_of_nonneg_left (norm_le_smoothRadius x) hε.le

theorem capHeight_edist_le (ε : ℝ) (hε : 0 < ε) (x y : E2) :
    edist (capHeight ε x) (capHeight ε y) ≤
      riemannianEDistOf (scaledCapMetric ε hε) x y := by
  have he : edist (capHeight ε x) (capHeight ε y) =
      ENNReal.ofReal ε * edist (smoothRadius x) (smoothRadius y) := by
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
    simp only [capHeight]
    rw [← mul_sub, abs_mul, abs_of_pos hε, ENNReal.ofReal_mul hε.le]
  calc
    _ = ENNReal.ofReal ε * edist (smoothRadius x) (smoothRadius y) := he
    _ ≤ ENNReal.ofReal ε * riemannianEDistOf surfaceMetric x y :=
      mul_le_mul_right (smoothRadius_edist_le x y) _
    _ = riemannianEDistOf (scaledCapMetric ε hε) x y := by
      rw [scaledCapMetric, edistOf_scale, Real.sqrt_sq_eq_abs, abs_of_pos hε]

theorem capProductEDist_zero_le (ε : ℝ) (hε : 0 < ε) (p : ℝ × E2) :
    riemannianEDistOf (capProductMetric ε hε) (0, 0) p ≤
      ENNReal.ofReal (|p.1| + ε * ‖p.2‖) := by
  have hl : riemannianEDistOf (euclideanMetric (E := ℝ)) 0 p.1 =
      ENNReal.ofReal |p.1| := by
    rw [show euclideanMetric (E := ℝ) = standardEuclideanMetric ℝ from rfl,
      riemannianEDistOf_standardEuclideanMetric, edist_dist, dist_zero_left, Real.norm_eq_abs]
  have hs : riemannianEDistOf (scaledCapMetric ε hε) 0 p.2 ≤
      ENNReal.ofReal (ε * ‖p.2‖) :=
    (scaledCapEDist_le ε hε 0 p.2).trans_eq
      (congrArg (fun r : ℝ => ENNReal.ofReal (ε * r)) (dist_zero_left p.2))
  have hleft : riemannianEDistOf (capProductMetric ε hε) (0, 0) (p.1, 0) =
      riemannianEDistOf (euclideanMetric (E := ℝ)) 0 p.1 :=
    riemannianEDistOf_prod_left (euclideanMetric (E := ℝ)) (scaledCapMetric ε hε) 0 p.1 0
  have hright : riemannianEDistOf (capProductMetric ε hε) (p.1, 0) p =
      riemannianEDistOf (scaledCapMetric ε hε) 0 p.2 :=
    riemannianEDistOf_prod_right (euclideanMetric (E := ℝ)) (scaledCapMetric ε hε) p.1 0 p.2
  exact (riemannianEDistOf_triangle (capProductMetric ε hε) (0, 0) (p.1, 0) p).trans
    ((add_le_add (hleft.trans hl).le (hright.trans_le hs)).trans_eq
      (ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg hε.le (norm_nonneg _))).symm)

theorem capProductEDist_slab (ε : ℝ) (hε : 0 < ε) (Δ : ℝ) (p : ℝ × E2)
    (ht : |p.1| ≤ 4 * Δ) (hF : capHeight ε p.2 ≤ 4 * Δ) :
    riemannianEDistOf (capProductMetric ε hε) (0, 0) p ≤ ENNReal.ofReal (8 * Δ) := by
  apply (capProductEDist_zero_le ε hε p).trans
  apply ENNReal.ofReal_le_ofReal
  have hr := (capHeight_norm_le ε hε p.2).trans hF
  linarith only [ht, hr]

theorem capHeight_contDiff (ε : ℝ) : ContDiff ℝ ∞ (capHeight ε) :=
  contDiff_const.mul smoothRadius_contDiff

theorem capHeight_zero (ε : ℝ) : capHeight ε 0 = ε := by
  simp [capHeight, smoothRadius]

def capThreeCoord (x : E3) : ℝ := (capProductCoordinates.symm x).1

def capThreeHeight (ε : ℝ) (x : E3) : ℝ :=
  capHeight ε (capProductCoordinates.symm x).2

theorem capThreeEDist_slab (ε : ℝ) (hε : 0 < ε) (Δ : ℝ) (x : E3)
    (ht : |capThreeCoord x| ≤ 4 * Δ) (hF : capThreeHeight ε x ≤ 4 * Δ) :
    riemannianEDistOf (capThreeMetric ε hε) (capProductCoordinates (0, 0)) x ≤
      ENNReal.ofReal (8 * Δ) := by
  rw [capThreeMetric,
    DifferentialGeometry.riemannianEDistOf_pullbackMetricCross,
    Diffeomorph.symm_apply_apply]
  exact capProductEDist_slab ε hε Δ (capProductCoordinates.symm x) ht hF

end DifferentialGeometry.Geometry.Collapse.Inhabitants

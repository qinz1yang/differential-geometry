module

public import DifferentialGeometry.Geometry.Comparison.Soul.SbrBusemannData
public import DifferentialGeometry.Geometry.Comparison.Soul.SoulConvexCore
public import DifferentialGeometry.Geometry.Comparison.Busemann.Ray.CalibratedCoray
public import DifferentialGeometry.Geometry.Comparison.Soul.SbrDirectional
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Smoothness
public import DifferentialGeometry.Geometry.Comparison.Soul.SbrGradient
public import DifferentialGeometry.Geometry.Comparison.Soul.SbrRetraction
public import DifferentialGeometry.Topology.Homotopy.DeformationRetract
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Topology.MetricSpace.IsometricSMul

@[expose] public section

section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Comparison.Soul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {D : E → ℝ} {G V U : E}

theorem superadditive_normalized_gradient_spec
    (hsmul : ∀ (a : ℝ), 0 ≤ a → ∀ v : E, D (a • v) = a * D v)
    (hcal : D G = ‖G‖ ^ 2) (hG : G ≠ 0) :
    D ((‖G‖ ^ 2)⁻¹ • G) = 1 ∧ ‖(‖G‖ ^ 2)⁻¹ • G‖ = ‖G‖⁻¹ := by
  have hnorm : 0 < ‖G‖ := norm_pos_iff.mpr hG
  have hsq : ‖G‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm.ne'
  constructor
  · rw [hsmul _ (inv_nonneg.mpr (sq_nonneg _)) G, hcal, inv_mul_cancel₀ hsq]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hnorm))]
    field_simp [hnorm.ne']

theorem eq_normalized_gradient_of_calibration_and_norm_le
    (hsupport : ∀ v : E, D v ≤ inner ℝ G v) (hG : G ≠ 0)
    (hvalue : D V = 1) (hbound : ‖V‖ ≤ ‖G‖⁻¹) :
    V = (‖G‖ ^ 2)⁻¹ • G := by
  have hpos : 0 < ‖G‖ := norm_pos_iff.mpr hG
  have hne : ‖G‖ ≠ 0 := hpos.ne'
  have hlower : 1 ≤ inner ℝ G V := by simpa only [hvalue] using hsupport V
  have hmul : ‖G‖ * ‖V‖ ≤ 1 := by
    simpa only [mul_inv_cancel₀ hne] using
      mul_le_mul_of_nonneg_left hbound (norm_nonneg G)
  have hprod : ‖G‖ * ‖V‖ = 1 :=
    le_antisymm hmul (hlower.trans (real_inner_le_norm G V))
  have hvnorm : ‖V‖ = ‖G‖⁻¹ := by
    apply (mul_left_cancel₀ hne)
    rw [hprod, mul_inv_cancel₀ hne]
  have hinner : inner ℝ G V = ‖G‖ * ‖V‖ :=
    le_antisymm (real_inner_le_norm G V) (hprod.le.trans hlower)
  have heq := ((inner_eq_norm_mul_iff_div (𝕜 := ℝ) hG).mp hinner).symm
  rw [hvnorm] at heq
  have hcoeff : ‖G‖⁻¹ / ‖G‖ = (‖G‖ ^ 2)⁻¹ := by
    simp only [div_eq_mul_inv, pow_two, mul_inv_rev]
  simpa only [RCLike.ofReal_real_eq_id, id_eq, hcoeff] using heq

theorem superadditive_gradient_eq_of_unit_value
    (hsupport : ∀ v : E, D v ≤ inner ℝ G v)
    {L : ℝ} (hL : 0 ≤ L) (hbound : ‖G‖ ≤ L)
    (hunit : ‖U‖ = 1) (hvalue : D U = L) :
    G = L • U := by
  have hlower : L ≤ inner ℝ G U := by simpa only [hvalue] using hsupport U
  have hsq : ‖G‖ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (norm_nonneg G) hbound 2
  have hsub : ‖G - L • U‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hL,
      hunit, mul_one, real_inner_smul_right]
    nlinarith [mul_le_mul_of_nonneg_left hlower hL]
  have hnorm : ‖G - L • U‖ = 0 := by nlinarith [norm_nonneg (G - L • U)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

end DifferentialGeometry.Geometry.Comparison.Soul
end
end

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Comparison.Soul

section Metric

variable {X : Type*} [MetricSpace X]

theorem lipschitzWith_busemann_complement
    {c : ℝ≥0 → X} (hc : Isometry c) (k : ℝ) :
    LipschitzWith 1 (fun x => k - Busemann.Ray.busemann c x) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have h := (Busemann.Ray.lipschitzWith_busemann hc).dist_le_mul q p
  change |(k - Busemann.Ray.busemann c p) - (k - Busemann.Ray.busemann c q)| ≤ 1 * dist p q
  rw [show (k - Busemann.Ray.busemann c p) - (k - Busemann.Ray.busemann c q) =
      Busemann.Ray.busemann c q - Busemann.Ray.busemann c p by ring]
  simpa only [Real.dist_eq, NNReal.coe_one, dist_comm q p] using h

theorem exists_busemann_complement_global_maximum
    {c : ℝ≥0 → X} (hc : Isometry c) {c₁ c₂ : ℝ} (hlevels : c₁ < c₂)
    (hne : ({x : X | Busemann.Ray.busemann c x = c₁}).Nonempty)
    (hC : IsCompact {x : X | Busemann.Ray.busemann c x ≤ c₂}) :
    ∃ m : ℝ, 0 < m ∧ c₂ - c₁ ≤ m ∧
      ∃ q : X, c₂ - Busemann.Ray.busemann c q = m ∧ ∀ z : X, c₂ - Busemann.Ray.busemann c z ≤ m := by
  obtain ⟨p, hp⟩ := hne
  have hp' : Busemann.Ray.busemann c p = c₁ := hp
  have hpC : p ∈ {x : X | Busemann.Ray.busemann c x ≤ c₂} := hp'.le.trans hlevels.le
  obtain ⟨q, _hqC, hqMax⟩ := hC.exists_isMaxOn ⟨p, hpC⟩
    (lipschitzWith_busemann_complement hc c₂).continuous.continuousOn
  let m := c₂ - Busemann.Ray.busemann c q
  have hTm : c₂ - c₁ ≤ m := by
    have hpMax : c₂ - Busemann.Ray.busemann c p ≤ c₂ - Busemann.Ray.busemann c q := hqMax hpC
    simpa only [hp', m] using hpMax
  have hm : 0 < m := (sub_pos.mpr hlevels).trans_le hTm
  refine ⟨m, hm, hTm, q, rfl, ?_⟩
  intro z
  by_cases hz : Busemann.Ray.busemann c z ≤ c₂
  · exact hqMax hz
  · exact (sub_neg.mpr (lt_of_not_ge hz)).le.trans hm.le

end Metric

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem concaveOn_busemann_complement_intrinsicGeodesic
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {c : ℝ≥0 → M} (hc : Isometry c) (k : ℝ)
    (p : M) (v : TangentSpace I p) :
    ConcaveOn ℝ univ (fun t => k - Busemann.Ray.busemann c (intrinsicGeodesic g hEnorm p v t)) := by
  have hconv := convexOn_busemann_intrinsicGeodesic g hEnorm hsec hc p v convex_univ
  have hneg := (neg_concaveOn_iff.mpr hconv).add_const k
  convert! hneg using 1
  funext t
  exact (sub_eq_add_neg k (Busemann.Ray.busemann c (intrinsicGeodesic g hEnorm p v t))).trans (add_comm _ _)

theorem exists_busemann_pairwise_flow_data
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {c : ℝ≥0 → M} (hc : Isometry c) {c₁ c₂ : ℝ} (hlevels : c₁ < c₂)
    (hne : ({x : M | Busemann.Ray.busemann c x = c₁}).Nonempty)
    (hC : IsCompact {x : M | Busemann.Ray.busemann c x ≤ c₂}) :
    ∃ m : ℝ, 0 < m ∧ c₂ - c₁ ≤ m ∧
      IsCompact {x : M | 0 ≤ c₂ - Busemann.Ray.busemann c x} ∧
      LipschitzWith 1 (fun x => c₂ - Busemann.Ray.busemann c x) ∧
      (∀ (p : M) (v : TangentSpace I p),
        ConcaveOn ℝ univ (fun t => c₂ - Busemann.Ray.busemann c (intrinsicGeodesic g hEnorm p v t))) ∧
      ∃ q : M, c₂ - Busemann.Ray.busemann c q = m ∧ ∀ z : M, c₂ - Busemann.Ray.busemann c z ≤ m := by
  obtain ⟨m, hm, hTm, hmax⟩ :=
    exists_busemann_complement_global_maximum hc hlevels hne hC
  refine ⟨m, hm, hTm, ?_, lipschitzWith_busemann_complement hc c₂,
    concaveOn_busemann_complement_intrinsicGeodesic g hEnorm hsec hc c₂, hmax⟩
  simpa only [sub_nonneg] using hC

end DifferentialGeometry.Geometry.Comparison.Soul
end
end

section

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Connection.ParallelTransport

namespace DifferentialGeometry.Geometry.Comparison.Soul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

private theorem intrinsicGeodesic_reverse_velocity
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (p : M) (u : TangentSpace I p) (t s : ℝ) :
    intrinsicGeodesic g hEnorm (intrinsicGeodesic g hEnorm p u t)
      (-curveVelocity (I := I) (intrinsicGeodesic g hEnorm p u) t) s =
        intrinsicGeodesic g hEnorm p u (t - s) := by
  let gamma := intrinsicGeodesic g hEnorm p u
  calc
    _ = intrinsicGeodesic g hEnorm (gamma t)
        (curveVelocity (I := I) gamma t) (-s) := by
      simpa only [neg_one_smul, neg_one_mul] using
        intrinsicGeo_smul_apply g hEnorm (gamma t)
          (curveVelocity (I := I) gamma t) (-1) s
    _ = gamma (-s + t) :=
      (congrFun (Exponential.intrinsicGeodesic_continuation g hEnorm p u t) (-s)).symm
    _ = _ := by congr 1; ring

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [CompleteSpace M]
  [IsRiemannianManifold I M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
private theorem hasMFDerivWithinAt_curveVelocity
    {eta : ℝ → M} {s : ℝ} (heta : MDifferentiableAt 𝓘(ℝ, ℝ) I eta s) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) I eta (Ici s) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity (I := I) eta s)) := by
  have hlin : mfderiv 𝓘(ℝ, ℝ) I eta s =
      (1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity (I := I) eta s) := by
    apply ContinuousLinearMap.ext
    intro v
    change ℝ at v
    calc
      mfderiv 𝓘(ℝ, ℝ) I eta s v =
          mfderiv 𝓘(ℝ, ℝ) I eta s (v • (1 : ℝ)) := by
        rw [smul_eq_mul, mul_one]
      _ = v • mfderiv 𝓘(ℝ, ℝ) I eta s 1 := map_smul _ _ _
      _ = _ := rfl
  exact heta.hasMFDerivAt.hasMFDerivWithinAt.congr_mfderiv hlin

theorem calibrated_intrinsic_coray_reverse_direction
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (b : M → ℝ) (C : ℝ) (p : M) (u : TangentSpace I p)
    (hu : g.inner p u u = 1)
    (hcal : ∀ s : ℝ, 0 ≤ s →
      b (intrinsicGeodesic g hEnorm p u s) = b p + s)
    (t : ℝ) (ht : 0 < t) :
    let gamma := intrinsicGeodesic g hEnorm p u
    g.inner (gamma t) (-curveVelocity (I := I) gamma t)
        (-curveVelocity (I := I) gamma t) = 1 ∧
      intrinsicRightDerivative g hEnorm (fun q => C - b q) (gamma t)
        (-curveVelocity (I := I) gamma t) = 1 := by
  let gamma := intrinsicGeodesic g hEnorm p u
  have hunit : g.inner (gamma t) (curveVelocity (I := I) gamma t)
      (curveVelocity (I := I) gamma t) = 1 :=
    (Exponential.intrinsicGeodesic_speedSq_eq g hEnorm p u t).trans hu
  refine ⟨by simpa only [map_neg, neg_apply, neg_neg] using hunit, ?_⟩
  let eta := intrinsicGeodesic g hEnorm (gamma t)
    (-curveVelocity (I := I) gamma t)
  have hreverse (s : ℝ) : eta s = gamma (t - s) :=
    intrinsicGeodesic_reverse_velocity g hEnorm p u t s
  have hlocal : (fun s => C - b (eta s)) =ᶠ[𝓝 (0 : ℝ)]
      (fun s => C - b (gamma t) + s) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    rw [hreverse s, hcal (t - s) (sub_nonneg.mpr hs.le), hcal t ht.le]
    ring
  have hderiv : HasDerivAt (fun s => C - b (eta s)) 1 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add (C - b (gamma t))).congr_of_eventuallyEq hlocal
  exact hderiv.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)

theorem exists_busemann_reversed_coray
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (c : ℝ≥0 → M) (hc : Isometry c) (p : M) (C : ℝ)
    (hlevel : Busemann.Ray.busemann c p ≤ C) :
    let T := C - Busemann.Ray.busemann c p
    ∃ u : TangentSpace I p, g.inner p u u = 1 ∧
      let gamma := intrinsicGeodesic g hEnorm p u
      let delta := fun s => gamma (T - s)
      ContMDiff 𝓘(ℝ, ℝ) I ∞ delta ∧
      (∀ s : ℝ, (curveVelocity (I := I) delta s : E) =
        -(curveVelocity (I := I) gamma (T - s) : E)) ∧
      (∀ s : ℝ, HasMFDerivWithinAt 𝓘(ℝ, ℝ) I delta (Ici s) s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity (I := I) delta s))) ∧
      Busemann.Ray.busemann c (delta 0) = C ∧ delta T = p ∧
      (∀ s ∈ Icc 0 T, C - Busemann.Ray.busemann c (delta s) = s) ∧
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, dist (delta s) (delta t) = dist s t) ∧
      (∀ s ∈ Ico 0 T,
        g.inner (delta s) (curveVelocity (I := I) delta s)
          (curveVelocity (I := I) delta s) = 1 ∧
        intrinsicRightDerivative g hEnorm (fun q => C - Busemann.Ray.busemann c q)
          (delta s) (curveVelocity (I := I) delta s) = 1) := by
  let T := C - Busemann.Ray.busemann c p
  have hT : 0 ≤ T := sub_nonneg.mpr hlevel
  obtain ⟨u, hu, hiso, hcal⟩ := Busemann.Ray.CalibratedCoray.exists_calibrated_intrinsic_ray g hEnorm c hc p
  let gamma := intrinsicGeodesic g hEnorm p u
  let delta := fun s => gamma (T - s)
  have hgamma : ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma :=
    intrinsicGeodesic_contMDiff g hEnorm p u
  have hdelta : ContMDiff 𝓘(ℝ, ℝ) I ∞ delta :=
    hgamma.comp (contMDiff_const.sub contMDiff_id)
  have hvel (s : ℝ) : (curveVelocity (I := I) delta s : E) =
      -(curveVelocity (I := I) gamma (T - s) : E) := by
    have h := curveVelocity_comp_affine (I := I) gamma (-1) T s
      (hgamma.contMDiffAt.mdifferentiableAt (by simp))
    have hfun : (fun r : ℝ => gamma (-1 * r + T)) = delta := by
      funext r
      dsimp only [delta]
      congr 1
      ring
    have htime : -1 * s + T = T - s := by ring
    rw [hfun, htime] at h
    simpa only [neg_one_smul] using h
  refine ⟨u, hu, hdelta, hvel, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    exact hasMFDerivWithinAt_curveVelocity
      (hdelta.contMDiffAt.mdifferentiableAt (by simp))
  · change Busemann.Ray.busemann c (gamma (T - 0)) = C
    rw [sub_zero, hcal T hT]
    dsimp only [T]
    ring
  · change gamma (T - T) = p
    simp only [sub_self, gamma, intrinsicGeodesic_zero]
  · intro s hs
    change C - Busemann.Ray.busemann c (gamma (T - s)) = s
    rw [hcal (T - s) (sub_nonneg.mpr hs.2)]
    dsimp only [T]
    ring
  · intro s hs t ht
    have hd := hiso.dist_eq ⟨T - s, sub_nonneg.mpr hs.2⟩
      ⟨T - t, sub_nonneg.mpr ht.2⟩
    change dist (delta s) (delta t) = |(T - s) - (T - t)| at hd
    calc
      dist (delta s) (delta t) = |(T - s) - (T - t)| := hd
      _ = |-(s - t)| := by congr 1; ring
      _ = dist s t := by rw [abs_neg, Real.dist_eq]
  · intro s hs
    have h := calibrated_intrinsic_coray_reverse_direction g hEnorm
      (Busemann.Ray.busemann c) C p u hu hcal (T - s) (sub_pos.mpr hs.2)
    rw [hvel s]
    exact h

end DifferentialGeometry.Geometry.Comparison.Soul
end
end

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Connection.ParallelTransport

namespace DifferentialGeometry.Geometry.Comparison.Soul

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

theorem intrinsicGeneralizedGradient_eq_of_unit_value
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {F : M → ℝ} (hF : LipschitzWith 1 F)
    (hconc : ∀ (q : M) (v : TangentSpace I q),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm q v t)))
    (p : M) (U : TangentSpace I p)
    (hU : g.inner p U U = 1)
    (hvalue : intrinsicRightDerivative g hEnorm F p U = 1) :
    intrinsicGeneralizedGradient g hEnorm hF hconc p = U := by
  let D : TangentSpace I p → ℝ := intrinsicRightDerivative g hEnorm F p
  let G := intrinsicGeneralizedGradient g hEnorm hF hconc p
  change G = U
  have hs : ∀ v : TangentSpace I p, D v ≤ g.inner p G v :=
    (intrinsicGeneralizedGradient_spec g hEnorm hF hconc p).1
  have hbound : Real.sqrt (g.inner p G G) ≤ 1 := by
    simpa only [NNReal.coe_one] using
      intrinsicGeneralizedGradient_norm_le g hEnorm hF hconc p
  have hvalue' : D U = 1 := hvalue
  let K : InnerProductSpace.Core ℝ (TangentSpace I p) := g.toRiemannianMetric.toCore p
  have hKcont : ContinuousAt (fun v : TangentSpace I p => K.inner v v) 0 :=
    g.toRiemannianMetric.continuousAt p
  have hKbounded : Bornology.IsVonNBounded ℝ
      {v : TangentSpace I p | RCLike.re (K.inner v v) < 1} :=
    g.toRiemannianMetric.isVonNBounded p
  let : NormedAddCommGroup (TangentSpace I p) :=
    K.toNormedAddCommGroupOfTopology hKcont hKbounded
  let : InnerProductSpace ℝ (TangentSpace I p) :=
    InnerProductSpace.ofCoreOfTopology K hKcont hKbounded
  have hinner (v w : TangentSpace I p) : inner ℝ v w = g.inner p v w := rfl
  have hnorm (v : TangentSpace I p) : ‖v‖ = Real.sqrt (g.inner p v v) := by
    rw [norm_eq_sqrt_real_inner, hinner]
  have hs' : ∀ v : TangentSpace I p, D v ≤ inner ℝ G v := hs
  have hGnorm : ‖G‖ ≤ 1 := by rwa [hnorm]
  have hUnorm : ‖U‖ = 1 := by rw [hnorm, hU, Real.sqrt_one]
  have heq : G = (1 : ℝ) • U :=
    superadditive_gradient_eq_of_unit_value hs' (zero_le_one : (0 : ℝ) ≤ 1)
      hGnorm hUnorm hvalue'
  simpa only [one_smul] using heq

theorem exists_busemann_reversed_coray_ascent
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (c : ℝ≥0 → M) (hc : Isometry c) (p : M) (C : ℝ)
    (hlevel : Busemann.Ray.busemann c p < C)
    (hF : LipschitzWith 1 (fun q => C - Busemann.Ray.busemann c q))
    (hconc : ∀ (q : M) (v : TangentSpace I q),
      ConcaveOn ℝ univ
        (fun t => C - Busemann.Ray.busemann c (intrinsicGeodesic g hEnorm q v t))) :
    let T := C - Busemann.Ray.busemann c p
    ∃ u : TangentSpace I p, g.inner p u u = 1 ∧
      let gamma := intrinsicGeodesic g hEnorm p u
      let delta := fun s => gamma (T - s)
      ContMDiff 𝓘(ℝ, ℝ) I ∞ delta ∧
      Busemann.Ray.busemann c (delta 0) = C ∧ delta T = p ∧
      (∀ s ∈ Icc 0 T, C - Busemann.Ray.busemann c (delta s) = s) ∧
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, dist (delta s) (delta t) = dist s t) ∧
      (∀ s ∈ Ico 0 T,
        let G := intrinsicGeneralizedGradient g hEnorm hF hconc (delta s)
        G = curveVelocity (I := I) delta s ∧
        g.inner (delta s) G G = 1 ∧
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I delta (Ici s) s
          (ContinuousLinearMap.toSpanSingleton ℝ
            ((g.inner (delta s) G G)⁻¹ • G))) := by
  let T := C - Busemann.Ray.busemann c p
  obtain ⟨u, hu, hsmooth, _, hderiv, hstart, hend, hlevels, hdist, hcal⟩ :=
    exists_busemann_reversed_coray g hEnorm c hc p C hlevel.le
  let gamma := intrinsicGeodesic g hEnorm p u
  let delta := fun s => gamma (T - s)
  refine ⟨u, hu, hsmooth, hstart, hend, hlevels, hdist, ?_⟩
  intro s hs
  let G := intrinsicGeneralizedGradient g hEnorm hF hconc (delta s)
  have hunit : g.inner (delta s) (curveVelocity (I := I) delta s)
      (curveVelocity (I := I) delta s) = 1 := (hcal s hs).1
  have hG : G = curveVelocity (I := I) delta s :=
    intrinsicGeneralizedGradient_eq_of_unit_value g hEnorm hF hconc
      (delta s) (curveVelocity (I := I) delta s) hunit (hcal s hs).2
  refine ⟨hG, ?_, ?_⟩
  · change g.inner (delta s) G G = 1
    rw [hG]
    exact hunit
  · change HasMFDerivWithinAt 𝓘(ℝ, ℝ) I delta (Ici s) s
      (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (delta s) G G)⁻¹ • G))
    rw [hG, hunit, inv_one, one_smul]
    have h := hderiv s
    rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton ℝ _] at h
    exact h

end DifferentialGeometry.Geometry.Comparison.Soul
end
end

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Comparison.Soul

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

theorem sharafutdinovLevelMap_image_busemann_level
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (c : ℝ≥0 → M) (hc : Isometry c) {c₁ c₂ m : ℝ} (hlevels : c₁ < c₂)
    (hF : LipschitzWith 1 (fun x => c₂ - Busemann.Ray.busemann c x))
    (hconc : ∀ (p : M) (v : TangentSpace I p),
      ConcaveOn ℝ univ (fun t => c₂ - Busemann.Ray.busemann c (intrinsicGeodesic g hEnorm p v t)))
    (hC : IsCompact {z : M | 0 ≤ c₂ - Busemann.Ray.busemann c z})
    (hTm : c₂ - c₁ ≤ m)
    (hmax : ∃ q : M, c₂ - Busemann.Ray.busemann c q = m ∧ ∀ z : M, c₂ - Busemann.Ray.busemann c z ≤ m) :
    sharafutdinovLevelMap g hEnorm (fun x => c₂ - Busemann.Ray.busemann c x) 1 hF hconc hC hmax
      (c₂ - c₁) '' {x : M | Busemann.Ray.busemann c x = c₂} = {x : M | Busemann.Ray.busemann c x = c₁} := by
  let F := fun x => c₂ - Busemann.Ray.busemann c x
  let T := c₂ - c₁
  let R := sharafutdinovLevelMap g hEnorm F 1 hF hconc hC hmax
  have hT : 0 < T := sub_pos.mpr hlevels
  have hTint : T ∈ Icc 0 m := ⟨hT.le, hTm⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxF : F x = 0 := sub_eq_zero.mpr hx.symm
    have hlev := sharafutdinovLevelMap_level g hEnorm F 1 hF hconc hC hmax hTint
      (show 0 ≤ F x by rw [hxF])
    rw [hxF, max_eq_right hT.le] at hlev
    change c₂ - Busemann.Ray.busemann c (R T x) = c₂ - c₁ at hlev
    change Busemann.Ray.busemann c (R T x) = c₁
    linarith
  · intro hy
    have hy' : Busemann.Ray.busemann c y = c₁ := hy
    have hbelow : Busemann.Ray.busemann c y < c₂ := hy'.trans_lt hlevels
    have hcoray := exists_busemann_reversed_coray_ascent g hEnorm c hc y c₂ hbelow hF hconc
    simp only [hy'] at hcoray
    obtain ⟨u, _hu, hδ, hstart, hend, hδlevel, _hδdist, hδder⟩ := hcoray
    rw [hy'] at hδder
    let δ := fun t => intrinsicGeodesic g hEnorm y u (T - t)
    have hxF : F (δ 0) = 0 := sub_eq_zero.mpr hstart.symm
    have hx0 : 0 ≤ F (δ 0) := hxF.ge
    have hsame := eqOn_normalized_intrinsicGeneralizedGradient_curves
      g hEnorm hF hconc (fun t => R t (δ 0)) δ
      ((sharafutdinovLevelMap_continuousOn_orbit g hEnorm F 1 hF hconc hC hmax hx0).mono
        (fun _ ht => ⟨ht.1, ht.2.trans hTm⟩))
      hδ.continuous.continuousOn
      (fun t ht => (sharafutdinovLevelMap_hasMFDerivWithinAt_orbit
        g hEnorm F 1 hF hconc hC hmax hx0 (by simpa only [hxF] using ht.1)
          (ht.2.trans_le hTm)).2)
      (fun t ht => (hδder t ht).2.2)
      (by
        intro t ht
        have ht' : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
        change F (R t (δ 0)) = F (δ t)
        rw [sharafutdinovLevelMap_level g hEnorm F 1 hF hconc hC hmax
          ⟨ht.1, ht.2.le.trans hTm⟩ hx0, hxF, max_eq_right ht.1]
        exact (hδlevel t ht').symm)
      (sharafutdinovLevelMap_of_le g hEnorm F 1 hF hconc hC hmax 0 (δ 0) hx0)
    refine ⟨δ 0, hstart, ?_⟩
    exact (hsame ⟨hT.le, le_rfl⟩).trans hend

variable [ConnectedSpace M]

theorem exists_surjective_nonexpanding_busemann_level_map
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {c : ℝ≥0 → M} (hc : Isometry c) {c₁ c₂ : ℝ} (hlevels : c₁ < c₂)
    (hne : ({x : M | Busemann.Ray.busemann c x = c₁}).Nonempty)
    (hC : IsCompact {x : M | Busemann.Ray.busemann c x ≤ c₂}) :
    ∃ R : M → M, R '' {x : M | Busemann.Ray.busemann c x = c₂} = {x : M | Busemann.Ray.busemann c x = c₁} ∧
      LipschitzOnWith 1 R {x : M | Busemann.Ray.busemann c x = c₂} := by
  obtain ⟨m, _hm, hTm, hC', hF, hconc, hmax⟩ :=
    exists_busemann_pairwise_flow_data g hEnorm hsec hc hlevels hne hC
  refine ⟨sharafutdinovLevelMap g hEnorm (fun x => c₂ - Busemann.Ray.busemann c x) 1
    hF hconc hC' hmax (c₂ - c₁), ?_, ?_⟩
  · exact sharafutdinovLevelMap_image_busemann_level
      g hEnorm c hc hlevels hF hconc hC' hTm hmax
  · apply (sharafutdinovLevelMap_lipschitzOnWith g hEnorm
      (fun x => c₂ - Busemann.Ray.busemann c x) 1 hF hconc hC' hmax
      ⟨(sub_pos.mpr hlevels).le, hTm⟩).mono
    intro x hx
    change 0 ≤ c₂ - Busemann.Ray.busemann c x
    rw [show Busemann.Ray.busemann c x = c₂ from hx, sub_self]

theorem exists_surjective_lipschitz_busemann_level_map
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {c : ℝ≥0 → M} (hc : Isometry c) {c₁ c₂ : ℝ} (hlevels : c₁ < c₂)
    (hne : ({x : M | Busemann.Ray.busemann c x = c₁}).Nonempty)
    (hC : IsCompact {x : M | Busemann.Ray.busemann c x ≤ c₂}) :
    ∃ levelMap : {x : M // Busemann.Ray.busemann c x = c₂} → {x : M // Busemann.Ray.busemann c x = c₁},
      LipschitzWith 1 levelMap ∧ Function.Surjective levelMap := by
  obtain ⟨R, himage, hlip⟩ :=
    exists_surjective_nonexpanding_busemann_level_map g hEnorm hsec hc hlevels hne hC
  have hmem : ∀ x : {x : M // Busemann.Ray.busemann c x = c₂}, Busemann.Ray.busemann c (R x.1) = c₁ := by
    intro x
    have hx : R x.1 ∈ R '' {x : M | Busemann.Ray.busemann c x = c₂} := ⟨x.1, x.2, rfl⟩
    rw [himage] at hx
    exact hx
  let levelMap : {x : M // Busemann.Ray.busemann c x = c₂} → {x : M // Busemann.Ray.busemann c x = c₁} :=
    fun x => ⟨R x.1, hmem x⟩
  refine ⟨levelMap, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    exact hlip.dist_le_mul x.1 x.2 y.1 y.2
  · intro y
    have hy : y.1 ∈ R '' {x : M | Busemann.Ray.busemann c x = c₂} := by
      rw [himage]
      exact y.2
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

end DifferentialGeometry.Geometry.Comparison.Soul

end
end

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Comparison.Soul

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
  (F : M → ℝ) (L : ℝ≥0) (hF : LipschitzWith L F)
  (hconc : ∀ (p : M) (v : TangentSpace I p),
    ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm p v t)))
  (hC : IsCompact {z : M | 0 ≤ F z}) {m : ℝ}
  (hmax : ∃ q : M, F q = m ∧ ∀ z : M, F z ≤ m)

local notation "R" => sharafutdinovLevelMap g hEnorm F L hF hconc hC hmax

theorem continuousOn_sharafutdinovLevelMap :
    ContinuousOn (fun z : M × ℝ => R z.2 z.1)
      ({z : M | 0 ≤ F z} ×ˢ Icc 0 m) := by
  intro p hp
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have horbit := sharafutdinovLevelMap_continuousOn_orbit
    g hEnorm F L hF hconc hC hmax hp.1 p.2 hp.2
  obtain ⟨δ, hδ, hδcontrol⟩ :=
    Metric.continuousWithinAt_iff.mp horbit (ε / 2) hhalf
  refine ⟨min δ (ε / 2), lt_min hδ hhalf, ?_⟩
  intro z hz hzp
  have hpdist := (show max (dist z.1 p.1) (dist z.2 p.2) < min δ (ε / 2) by
    simpa only [Prod.dist_eq] using hzp)
  have hpoint : dist z.1 p.1 < ε / 2 :=
    (le_max_left _ _).trans_lt (hpdist.trans_le (min_le_right _ _))
  have htime : dist z.2 p.2 < δ :=
    (le_max_right _ _).trans_lt (hpdist.trans_le (min_le_left _ _))
  have hlip := (sharafutdinovLevelMap_lipschitzOnWith
    g hEnorm F L hF hconc hC hmax hz.2).dist_le_mul z.1 hz.1 p.1 hp.1
  have hspace : dist (R z.2 z.1) (R z.2 p.1) ≤ dist z.1 p.1 := by
    simpa only [NNReal.coe_one, one_mul] using hlip
  have htime' := hδcontrol hz.2 htime
  calc
    dist (R z.2 z.1) (R p.2 p.1) ≤
        dist (R z.2 z.1) (R z.2 p.1) + dist (R z.2 p.1) (R p.2 p.1) :=
      dist_triangle _ _ _
    _ ≤ dist z.1 p.1 + dist (R z.2 p.1) (R p.2 p.1) :=
      add_le_add hspace le_rfl
    _ < ε / 2 + ε / 2 := add_lt_add hpoint htime'
    _ = ε := add_halves ε

private theorem sharafutdinovLevelMap_ordered_comp
    {s t : ℝ} (hs : s ∈ Icc 0 m) (ht : t ∈ Icc 0 m) (hst : s ≤ t)
    {x : M} (hx : 0 ≤ F x) :
    R s (R t x) = R t x ∧ R t (R s x) = R t x := by
  constructor
  · apply sharafutdinovLevelMap_of_le g hEnorm F L hF hconc hC hmax
    rw [sharafutdinovLevelMap_level g hEnorm F L hF hconc hC hmax ht hx]
    exact hst.trans (le_max_right _ _)
  · by_cases hxs : s ≤ F x
    · rw [sharafutdinovLevelMap_of_le g hEnorm F L hF hconc hC hmax s x hxs]
    have hxs' : F x < s := lt_of_not_ge hxs
    let y := R s x
    have hy : F y = s := by
      rw [show F y = F (R s x) from rfl,
        sharafutdinovLevelMap_level g hEnorm F L hF hconc hC hmax hs hx,
        max_eq_right hxs'.le]
    have hy0 : 0 ≤ F y := by simpa only [hy] using hs.1
    have hsub : Icc s m ⊆ Icc 0 m := fun _ hu => ⟨hs.1.trans hu.1, hu.2⟩
    have heq := eqOn_normalized_intrinsicGeneralizedGradient_curves
      g hEnorm hF hconc (fun u => R u y) (fun u => R u x)
      ((sharafutdinovLevelMap_continuousOn_orbit
        g hEnorm F L hF hconc hC hmax hy0).mono hsub)
      ((sharafutdinovLevelMap_continuousOn_orbit
        g hEnorm F L hF hconc hC hmax hx).mono hsub)
      (fun u hu => (sharafutdinovLevelMap_hasMFDerivWithinAt_orbit
        g hEnorm F L hF hconc hC hmax hy0 (by simpa only [hy] using hu.1) hu.2).2)
      (fun u hu => (sharafutdinovLevelMap_hasMFDerivWithinAt_orbit
        g hEnorm F L hF hconc hC hmax hx (hxs'.le.trans hu.1) hu.2).2)
      (by
        intro u hu
        have hu' : u ∈ Icc 0 m := ⟨hs.1.trans hu.1, hu.2.le⟩
        rw [sharafutdinovLevelMap_level g hEnorm F L hF hconc hC hmax hu' hy0,
          sharafutdinovLevelMap_level g hEnorm F L hF hconc hC hmax hu' hx,
          hy, max_eq_right hu.1, max_eq_right (hxs'.le.trans hu.1)])
      (by
        change R s y = y
        exact sharafutdinovLevelMap_of_le g hEnorm F L hF hconc hC hmax s y hy.ge)
    exact heq ⟨hst, ht.2⟩

theorem sharafutdinovLevelMap_comp
    {s t : ℝ} (hs : s ∈ Icc 0 m) (ht : t ∈ Icc 0 m)
    {x : M} (hx : 0 ≤ F x) :
    R s (R t x) = R (max s t) x ∧ R t (R s x) = R (max s t) x := by
  rcases le_total s t with hst | hts
  · simpa only [max_eq_right hst] using
      sharafutdinovLevelMap_ordered_comp g hEnorm F L hF hconc hC hmax hs ht hst hx
  · simpa only [max_eq_left hts] using
      (sharafutdinovLevelMap_ordered_comp g hEnorm F L hF hconc hC hmax ht hs hts hx).symm

def sharafutdinovStrongDeformationRetract {s : ℝ} (hs : s ∈ Icc 0 m) :
    DifferentialGeometry.Topology.Homotopy.StrongDeformationRetract
      {x : {z : M // 0 ≤ F z} | s ≤ F x.1} := by
  let X := {z : M // 0 ≤ F z}
  let A : Set X := {x | s ≤ F x.1}
  have hlevel : ∀ x : X, s ≤ F (R s x.1) := by
    intro x
    rw [sharafutdinovLevelMap_level g hEnorm F L hF hconc hC hmax hs x.2]
    exact le_max_right _ _
  have hmaps := sharafutdinovLevelMap_mapsTo g hEnorm F L hF hconc hC hmax hs
  let r : C(X, A) := ⟨fun x => ⟨⟨R s x.1, hmaps x.2⟩, hlevel x⟩, by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (sharafutdinovLevelMap_lipschitzOnWith
      g hEnorm F L hF hconc hC hmax hs).continuousOn.domRestrict⟩
  have htlevel : ∀ t : unitInterval, (t : ℝ) * s ∈ Icc 0 m := by
    intro t
    refine ⟨mul_nonneg t.2.1 hs.1, ?_⟩
    exact (show (t : ℝ) * s ≤ s by nlinarith [t.2.2, hs.1]).trans hs.2
  let Hmap : C(unitInterval × X, X) := ⟨fun p =>
    ⟨R ((p.1 : ℝ) * s) p.2.1,
      sharafutdinovLevelMap_mapsTo g hEnorm F L hF hconc hC hmax
        (htlevel p.1) p.2.2⟩, by
    apply Continuous.subtype_mk
    have hpair : Continuous (fun p : unitInterval × X => (p.2.1, (p.1 : ℝ) * s)) := by
      dsimp only [X]
      fun_prop
    exact (continuousOn_sharafutdinovLevelMap g hEnorm F L hF hconc hC hmax).comp_continuous
      hpair (fun p => ⟨p.2.2, htlevel p.1⟩)⟩
  refine ⟨r, ⟨⟨Hmap, ?_, ?_⟩, ?_⟩⟩
  · intro x
    apply Subtype.ext
    change R ((0 : ℝ) * s) x.1 = x.1
    rw [zero_mul]
    exact sharafutdinovLevelMap_of_le g hEnorm F L hF hconc hC hmax 0 x.1 x.2
  · intro x
    apply Subtype.ext
    change R ((1 : ℝ) * s) x.1 = R s x.1
    rw [one_mul]
  · intro t x hx
    apply Subtype.ext
    change R ((t : ℝ) * s) x.1 = x.1
    apply sharafutdinovLevelMap_of_le g hEnorm F L hF hconc hC hmax
    exact (show (t : ℝ) * s ≤ s by nlinarith [t.2.2, hs.1]).trans hx

theorem sharafutdinovStrongDeformationRetract_retraction_apply
    {s : ℝ} (hs : s ∈ Icc 0 m) (x : {z : M // 0 ≤ F z}) :
    (((sharafutdinovStrongDeformationRetract
      g hEnorm F L hF hconc hC hmax hs).retraction x).1).1 = R s x.1 := rfl

theorem sharafutdinovStrongDeformationRetract_homotopy_apply
    {s : ℝ} (hs : s ∈ Icc 0 m) (t : unitInterval) (x : {z : M // 0 ≤ F z}) :
    ((sharafutdinovStrongDeformationRetract
      g hEnorm F L hF hconc hC hmax hs).homotopy (t, x)).1 = R ((t : ℝ) * s) x.1 := rfl

end DifferentialGeometry.Geometry.Comparison.Soul

end
end

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Comparison.Soul

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

@[simp] theorem intrinsicRightDerivative_add_const
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (F : M → ℝ) (p : M) (v : TangentSpace I p) (c : ℝ) :
    intrinsicRightDerivative g hEnorm (fun q => F q + c) p v =
      intrinsicRightDerivative g hEnorm F p v := by
  change derivWithin (fun t => F (intrinsicGeodesic g hEnorm p v t) + c) (Ioi 0) 0 =
    derivWithin (fun t => F (intrinsicGeodesic g hEnorm p v t)) (Ioi 0) 0
  exact derivWithin_add_const c

variable [T2Space (TangentBundle I M)]

@[simp] theorem intrinsicGeneralizedGradient_add_const
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {F : M → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hconc : ∀ (q : M) (u : TangentSpace I q),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm q u t)))
    (c : ℝ) (p : M) :
    intrinsicGeneralizedGradient g hEnorm
        ((Isometry.lipschitzWith_iff L (isometry_add_right c)).mpr hF)
        (fun q u => (hconc q u).add_const c) p =
      intrinsicGeneralizedGradient g hEnorm hF hconc p := by
  have hFshift : LipschitzWith L (fun q => F q + c) :=
    (Isometry.lipschitzWith_iff L (isometry_add_right c)).mpr hF
  have hconcshift : ∀ (q : M) (u : TangentSpace I q),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm q u t) + c) :=
    fun q u => (hconc q u).add_const c
  apply (intrinsicGeneralizedGradient_eq_iff g hEnorm hF hconc p _).mpr
  have hspec := intrinsicGeneralizedGradient_spec g hEnorm hFshift hconcshift p
  constructor
  · intro v
    simpa only [intrinsicRightDerivative_add_const] using hspec.1 v
  · simpa only [intrinsicRightDerivative_add_const] using hspec.2

theorem normalized_intrinsicGeneralizedGradient_add_const
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {F : M → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hconc : ∀ (q : M) (u : TangentSpace I q),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm q u t)))
    (c : ℝ) (p : M) :
    let Gc := intrinsicGeneralizedGradient g hEnorm
      ((Isometry.lipschitzWith_iff L (isometry_add_right c)).mpr hF)
      (fun q u => (hconc q u).add_const c) p
    let G := intrinsicGeneralizedGradient g hEnorm hF hconc p
    (g.inner p Gc Gc)⁻¹ • Gc = (g.inner p G G)⁻¹ • G := by
  dsimp only
  rw [intrinsicGeneralizedGradient_add_const g hEnorm hF hconc c p]

end DifferentialGeometry.Geometry.Comparison.Soul
end
end

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Comparison.Soul

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

theorem sharafutdinovLevelMap_add_const
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (F : M → ℝ) (L : ℝ≥0) (hF : LipschitzWith L F)
    (hconc : ∀ (p : M) (v : TangentSpace I p),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm p v t)))
    (hC : IsCompact {z : M | 0 ≤ F z}) {m : ℝ}
    (hmax : ∃ q : M, F q = m ∧ ∀ z : M, F z ≤ m)
    (k : ℝ) (hk : 0 ≤ k)
    (hCk : IsCompact {z : M | 0 ≤ F z + k})
    (hmaxk : ∃ q : M, F q + k = m + k ∧ ∀ z : M, F z + k ≤ m + k)
    {s : ℝ} (hs : s ∈ Icc 0 m) {x : M} (hx : 0 ≤ F x) :
    sharafutdinovLevelMap g hEnorm (fun z => F z + k) L
        ((Isometry.lipschitzWith_iff L (isometry_add_right k)).mpr hF)
        (fun p v => (hconc p v).add_const k) hCk hmaxk (s + k) x =
      sharafutdinovLevelMap g hEnorm F L hF hconc hC hmax s x := by
  let hFk : LipschitzWith L (fun z => F z + k) :=
    (Isometry.lipschitzWith_iff L (isometry_add_right k)).mpr hF
  let hconck : ∀ (p : M) (v : TangentSpace I p),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm p v t) + k) :=
    fun p v => (hconc p v).add_const k
  let R := sharafutdinovLevelMap g hEnorm F L hF hconc hC hmax
  let Rk := sharafutdinovLevelMap g hEnorm (fun z => F z + k) L hFk hconck hCk hmaxk
  change Rk (s + k) x = R s x
  by_cases hfixed : s ≤ F x
  · dsimp only [Rk, R]
    rw [sharafutdinovLevelMap_of_le g hEnorm (fun z => F z + k) L
      hFk hconck hCk hmaxk (s + k) x (add_le_add hfixed le_rfl),
      sharafutdinovLevelMap_of_le g hEnorm F L hF hconc hC hmax s x hfixed]
  have hxs : F x < s := lt_of_not_ge hfixed
  have hxk : 0 ≤ F x + k := add_nonneg hx hk
  have hsub : Icc (F x) s ⊆ Icc 0 m :=
    fun _ ht => ⟨hx.trans ht.1, ht.2.trans hs.2⟩
  have hsubk : MapsTo (fun t : ℝ => t + k) (Icc (F x) s) (Icc 0 (m + k)) := by
    intro t ht
    exact ⟨add_nonneg (hx.trans ht.1) hk, add_le_add (ht.2.trans hs.2) le_rfl⟩
  have hcont := (sharafutdinovLevelMap_continuousOn_orbit
    g hEnorm F L hF hconc hC hmax hx).mono hsub
  have hcontk := (sharafutdinovLevelMap_continuousOn_orbit
    g hEnorm (fun z => F z + k) L hFk hconck hCk hmaxk hxk).comp
      (continuous_id.add_const k).continuousOn hsubk
  have hderk : ∀ t ∈ Ico (F x) s,
      let G := intrinsicGeneralizedGradient g hEnorm hF hconc (Rk (t + k) x)
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun u => Rk (u + k) x) (Ici t) t
        (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (Rk (t + k) x) G G)⁻¹ • G)) := by
    intro t ht
    have houter := (sharafutdinovLevelMap_hasMFDerivWithinAt_orbit
      g hEnorm (fun z => F z + k) L hFk hconck hCk hmaxk hxk
      (add_le_add ht.1 le_rfl) (add_lt_add_of_lt_of_le (ht.2.trans_le hs.2) le_rfl)).2
    rw [intrinsicGeneralizedGradient_add_const g hEnorm hF hconc k
      (Rk (t + k) x)] at houter
    have htime : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (fun u : ℝ => u + k) (Ici t) t (ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id t).add_const k).hasMFDerivAt.hasMFDerivWithinAt
    have hcomp := houter.comp (f := fun u : ℝ => u + k) t htime (by
      intro u hu
      change t ≤ u at hu
      change t + k ≤ u + k
      exact add_le_add hu le_rfl)
    convert! hcomp using 1
  have hsame := eqOn_normalized_intrinsicGeneralizedGradient_curves
    g hEnorm hF hconc (fun t => Rk (t + k) x) (fun t => R t x)
    hcontk hcont hderk
    (fun t ht => (sharafutdinovLevelMap_hasMFDerivWithinAt_orbit
      g hEnorm F L hF hconc hC hmax hx ht.1 (ht.2.trans_le hs.2)).2)
    (by
      intro t ht
      have ht' : t ∈ Icc (F x) s := ⟨ht.1, ht.2.le⟩
      have hlev := sharafutdinovLevelMap_level
        g hEnorm (fun z => F z + k) L hFk hconck hCk hmaxk (hsubk ht') hxk
      rw [max_eq_right (add_le_add ht.1 le_rfl)] at hlev
      have hlev' := sharafutdinovLevelMap_level
        g hEnorm F L hF hconc hC hmax (hsub ht') hx
      rw [max_eq_right ht.1] at hlev'
      change F (Rk (t + k) x) + k = t + k at hlev
      exact (add_right_cancel hlev).trans hlev'.symm)
    (by
      dsimp only [Rk, R]
      rw [sharafutdinovLevelMap_of_le g hEnorm (fun z => F z + k) L
        hFk hconck hCk hmaxk (F x + k) x le_rfl,
        sharafutdinovLevelMap_of_le g hEnorm F L hF hconc hC hmax (F x) x le_rfl])
  exact hsame ⟨hxs.le, le_rfl⟩

end DifferentialGeometry.Geometry.Comparison.Soul

end
end

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Comparison.Soul

theorem isCompact_busemann_complement_nonnegative
    {X : Type*} [MetricSpace X] (c : ℝ≥0 → X)
    (hproper : IsProperMap (Busemann.Ray.busemann c)) (hbelow : BddBelow (range (Busemann.Ray.busemann c))) (d : ℝ) :
    IsCompact {z : X | 0 ≤ d - Busemann.Ray.busemann c z} := by
  simpa only [sub_nonneg] using isCompact_busemann_sublevel_of_proper c hproper hbelow d

theorem busemann_complement_maximum_of_proper
    {X : Type*} [MetricSpace X] (c : ℝ≥0 → X)
    (hproper : IsProperMap (Busemann.Ray.busemann c)) (hbelow : BddBelow (range (Busemann.Ray.busemann c))) (d : ℝ) :
    ∃ q : X, d - Busemann.Ray.busemann c q = d - (⨅ z : X, Busemann.Ray.busemann c z) ∧
      ∀ z : X, d - Busemann.Ray.busemann c z ≤ d - (⨅ w : X, Busemann.Ray.busemann c w) := by
  obtain ⟨q, hq, _hmin⟩ := exists_busemann_minimum_of_proper c hproper hbelow
  exact ⟨q, congrArg (fun a : ℝ => d - a) hq,
    fun z => sub_le_sub_left (ciInf_le hbelow z) d⟩

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
  (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
    tensor04SectionalNonnegativeCone (I := I) (M := M))
  {c : ℝ≥0 → M} (hc : Isometry c)
  (hproper : IsProperMap (Busemann.Ray.busemann c)) (hbelow : BddBelow (range (Busemann.Ray.busemann c)))

def busemannSharafutdinovMap (d a : ℝ) : M → M :=
  sharafutdinovLevelMap g hEnorm (fun z => d - Busemann.Ray.busemann c z) 1
    (lipschitzWith_busemann_complement hc d)
    (concaveOn_busemann_complement_intrinsicGeodesic g hEnorm hsec hc d)
    (isCompact_busemann_complement_nonnegative c hproper hbelow d)
    (busemann_complement_maximum_of_proper c hproper hbelow d) (d - a)

local notation "B" => busemannSharafutdinovMap g hEnorm hsec hc hproper hbelow
local notation "bmin" => (⨅ z : M, Busemann.Ray.busemann c z)

theorem busemannSharafutdinovMap_of_le (d a : ℝ) (x : M) (hx : Busemann.Ray.busemann c x ≤ a) :
    B d a x = x := by
  exact sharafutdinovLevelMap_of_le g hEnorm (fun z => d - Busemann.Ray.busemann c z) 1
    (lipschitzWith_busemann_complement hc d)
    (concaveOn_busemann_complement_intrinsicGeodesic g hEnorm hsec hc d)
    (isCompact_busemann_complement_nonnegative c hproper hbelow d)
    (busemann_complement_maximum_of_proper c hproper hbelow d)
    (d - a) x (sub_le_sub_left hx d)

theorem busemannSharafutdinovMap_level {d a : ℝ} (ha : bmin ≤ a) (had : a ≤ d)
    {x : M} (hx : Busemann.Ray.busemann c x ≤ d) :
    Busemann.Ray.busemann c (B d a x) = min (Busemann.Ray.busemann c x) a := by
  by_cases hxa : Busemann.Ray.busemann c x ≤ a
  · rw [busemannSharafutdinovMap_of_le g hEnorm hsec hc hproper hbelow d a x hxa,
      min_eq_left hxa]
  have hax : a < Busemann.Ray.busemann c x := lt_of_not_ge hxa
  have hlev := sharafutdinovLevelMap_level g hEnorm (fun z => d - Busemann.Ray.busemann c z) 1
    (lipschitzWith_busemann_complement hc d)
    (concaveOn_busemann_complement_intrinsicGeodesic g hEnorm hsec hc d)
    (isCompact_busemann_complement_nonnegative c hproper hbelow d)
    (busemann_complement_maximum_of_proper c hproper hbelow d)
    ⟨sub_nonneg.mpr had, sub_le_sub_left ha d⟩ (sub_nonneg.mpr hx)
  rw [max_eq_right (sub_le_sub_left hax.le d)] at hlev
  change d - Busemann.Ray.busemann c (B d a x) = d - a at hlev
  rw [min_eq_right hax.le]
  linarith

theorem busemannSharafutdinovMap_lipschitzOnWith
    {d a : ℝ} (ha : bmin ≤ a) (had : a ≤ d) :
    LipschitzOnWith 1 (B d a) {x : M | Busemann.Ray.busemann c x ≤ d} := by
  simpa only [busemannSharafutdinovMap, sub_nonneg] using
    sharafutdinovLevelMap_lipschitzOnWith g hEnorm (fun z => d - Busemann.Ray.busemann c z) 1
      (lipschitzWith_busemann_complement hc d)
      (concaveOn_busemann_complement_intrinsicGeodesic g hEnorm hsec hc d)
      (isCompact_busemann_complement_nonnegative c hproper hbelow d)
      (busemann_complement_maximum_of_proper c hproper hbelow d)
      ⟨sub_nonneg.mpr had, sub_le_sub_left ha d⟩

theorem busemannSharafutdinovMap_image_level {d a : ℝ} (ha : bmin ≤ a) (had : a ≤ d) :
    B d a '' {x : M | Busemann.Ray.busemann c x = d} = {x : M | Busemann.Ray.busemann c x = a} := by
  rcases eq_or_lt_of_le had with heq | hlt
  · subst a
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [busemannSharafutdinovMap_of_le g hEnorm hsec hc hproper hbelow d d x hx.le]
      exact hx
    · intro hy
      exact ⟨y, hy,
        busemannSharafutdinovMap_of_le g hEnorm hsec hc hproper hbelow d d y hy.le⟩
  · exact sharafutdinovLevelMap_image_busemann_level g hEnorm c hc hlt
      (lipschitzWith_busemann_complement hc d)
      (concaveOn_busemann_complement_intrinsicGeodesic g hEnorm hsec hc d)
      (isCompact_busemann_complement_nonnegative c hproper hbelow d)
      (sub_le_sub_left ha d) (busemann_complement_maximum_of_proper c hproper hbelow d)

theorem busemannSharafutdinovMap_outer_independent {a d e : ℝ}
    (ha : bmin ≤ a) (had : a ≤ d) (hde : d ≤ e)
    {x : M} (hx : Busemann.Ray.busemann c x ≤ d) : B e a x = B d a x := by
  let F := fun z : M => d - Busemann.Ray.busemann c z
  let k := e - d
  have hfun : (fun z => F z + k) = (fun z : M => e - Busemann.Ray.busemann c z) := by
    funext z
    dsimp only [F, k]
    ring
  have hmaximum : d - bmin + k = e - bmin := by dsimp only [k]; ring
  have hlevel : d - a + k = e - a := by dsimp only [k]; ring
  have hval (z : M) : F z + k = e - Busemann.Ray.busemann c z := congrFun hfun z
  have hCk : IsCompact {z : M | 0 ≤ F z + k} := by
    simpa only [hval] using isCompact_busemann_complement_nonnegative c hproper hbelow e
  have hmaxk : ∃ q : M, F q + k = d - bmin + k ∧
      ∀ z : M, F z + k ≤ d - bmin + k := by
    obtain ⟨q, hq, hbound⟩ := busemann_complement_maximum_of_proper c hproper hbelow d
    exact ⟨q, congrArg (fun t : ℝ => t + k) hq, fun z => add_le_add (hbound z) le_rfl⟩
  have hshift := sharafutdinovLevelMap_add_const g hEnorm F 1
    (lipschitzWith_busemann_complement hc d)
    (concaveOn_busemann_complement_intrinsicGeodesic g hEnorm hsec hc d)
    (isCompact_busemann_complement_nonnegative c hproper hbelow d)
    (busemann_complement_maximum_of_proper c hproper hbelow d)
    k (sub_nonneg.mpr hde) hCk hmaxk
    ⟨sub_nonneg.mpr had, sub_le_sub_left ha d⟩ (sub_nonneg.mpr hx)
  simpa only [hfun, hmaximum, hlevel, F, busemannSharafutdinovMap] using hshift

theorem busemannSharafutdinovMap_comp {a b d : ℝ}
    (ha : bmin ≤ a) (hab : a ≤ b) (hbd : b ≤ d)
    {x : M} (hx : Busemann.Ray.busemann c x ≤ d) : B b a (B d b x) = B d a x := by
  have hy : Busemann.Ray.busemann c (B d b x) ≤ b := by
    rw [busemannSharafutdinovMap_level g hEnorm hsec hc hproper hbelow (ha.trans hab) hbd hx]
    exact min_le_right _ _
  rw [← busemannSharafutdinovMap_outer_independent
    g hEnorm hsec hc hproper hbelow ha hab hbd hy]
  have hcomp := (sharafutdinovLevelMap_comp g hEnorm (fun z => d - Busemann.Ray.busemann c z) 1
    (lipschitzWith_busemann_complement hc d)
    (concaveOn_busemann_complement_intrinsicGeodesic g hEnorm hsec hc d)
    (isCompact_busemann_complement_nonnegative c hproper hbelow d)
    (busemann_complement_maximum_of_proper c hproper hbelow d)
    ⟨sub_nonneg.mpr (hab.trans hbd), sub_le_sub_left ha d⟩
    ⟨sub_nonneg.mpr hbd, sub_le_sub_left (ha.trans hab) d⟩ (sub_nonneg.mpr hx)).1
  simpa only [max_eq_left (sub_le_sub_left hab d), busemannSharafutdinovMap] using hcomp

def busemannLevelMap {a d : ℝ} (ha : bmin ≤ a) (had : a ≤ d) :
    {x : M // Busemann.Ray.busemann c x = d} → {x : M // Busemann.Ray.busemann c x = a} :=
  fun x => ⟨B d a x.1, by
    have hlev := busemannSharafutdinovMap_level g hEnorm hsec hc hproper hbelow ha had x.2.le
    simpa only [x.2, min_eq_right had] using hlev⟩

@[simp] theorem busemannLevelMap_coe {a d : ℝ} (ha : bmin ≤ a) (had : a ≤ d)
    (x : {x : M // Busemann.Ray.busemann c x = d}) :
    (busemannLevelMap g hEnorm hsec hc hproper hbelow ha had x).1 = B d a x.1 := rfl

theorem lipschitzWith_busemannLevelMap {a d : ℝ} (ha : bmin ≤ a) (had : a ≤ d) :
    LipschitzWith 1 (busemannLevelMap g hEnorm hsec hc hproper hbelow ha had) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact (busemannSharafutdinovMap_lipschitzOnWith
    g hEnorm hsec hc hproper hbelow ha had).dist_le_mul x.1 x.2.le y.1 y.2.le

theorem surjective_busemannLevelMap {a d : ℝ} (ha : bmin ≤ a) (had : a ≤ d) :
    Function.Surjective (busemannLevelMap g hEnorm hsec hc hproper hbelow ha had) := by
  intro y
  have hy : y.1 ∈ B d a '' {x : M | Busemann.Ray.busemann c x = d} := by
    rw [busemannSharafutdinovMap_image_level g hEnorm hsec hc hproper hbelow ha had]
    exact y.2
  obtain ⟨x, hx, hxy⟩ := hy
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

@[simp] theorem busemannLevelMap_self {a : ℝ} (ha : bmin ≤ a) :
    busemannLevelMap g hEnorm hsec hc hproper hbelow ha le_rfl = id := by
  funext x
  apply Subtype.ext
  exact busemannSharafutdinovMap_of_le g hEnorm hsec hc hproper hbelow a a x.1 x.2.le

theorem busemannLevelMap_comp {a b d : ℝ}
    (ha : bmin ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
    busemannLevelMap g hEnorm hsec hc hproper hbelow ha hab ∘
        busemannLevelMap g hEnorm hsec hc hproper hbelow (ha.trans hab) hbd =
      busemannLevelMap g hEnorm hsec hc hproper hbelow ha (hab.trans hbd) := by
  funext x
  apply Subtype.ext
  exact busemannSharafutdinovMap_comp g hEnorm hsec hc hproper hbelow ha hab hbd x.2.le

end DifferentialGeometry.Geometry.Comparison.Soul

end

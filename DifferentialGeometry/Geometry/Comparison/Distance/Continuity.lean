module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Topology.VectorBundle.Riemannian
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.UniformSpace.Compact
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Metric.Distance.PathBound
public import DifferentialGeometry.Topology.MetricSpace.CompactUniformity
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

public section

open Set Function Filter Bundle Manifold Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal NNReal Uniformity

noncomputable section

namespace DifferentialGeometry.Geometry.Comparison.Distance




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

theorem continuous_riemannianEDist
    (g : SmoothRiemannianMetric I M) (p : M) :
    letI : RiemannianBundle (fun (x : M) ↦ TangentSpace I x) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    Continuous (fun q : M ↦ riemannianEDist I p q) := by
  let : RiemannianBundle (fun (x : M) ↦ TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have : LocallyCompactSpace M :=
    Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have : RegularSpace M := inferInstance
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  exact (continuous_const.edist continuous_id)

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
attribute [local instance] normedSpaceTangentSpaceVectorSpace

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [T2Space M] in
theorem chart_symm_edist_le
    [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
    [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (x : M) :
    ∃ C : ℝ≥0, 0 < C ∧ ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ Metric.ball (extChartAt I x x) r ∩ range I,
        ∀ z ∈ Metric.ball (extChartAt I x x) r ∩ range I,
          riemannianEDist I ((extChartAt I x).symm y)
              ((extChartAt I x).symm z) ≤ C * edist y z := by
  let (y : E) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) y) :=
    normedAddCommGroupTangentSpaceVectorSpace y
  let (y : E) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) y) :=
    normedSpaceTangentSpaceVectorSpace y
  let D (y : E) : E →L[ℝ] TangentSpace I ((extChartAt I x).symm y) :=
    mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) y
  rcases eventually_eNorm_mfderivWithin_symm_extChartAt_lt I x with
    ⟨C, C_pos, hC⟩
  change ∀ᶠ y in 𝓝[range I] (extChartAt I x x), ‖D y‖ₑ < C at hC
  obtain ⟨r, r_pos, hr⟩ : ∃ r > 0,
      Metric.ball (extChartAt I x x) r ∩ range I ⊆
        (extChartAt I x).target ∩
          {y | ‖D y‖ₑ < C} :=
    Metric.mem_nhdsWithin_iff.1
      (inter_mem (extChartAt_target_mem_nhdsWithin x) hC)
  refine ⟨C, C_pos, r, r_pos, ?_⟩
  intro y hy z hz
  let eta := ContinuousAffineMap.lineMap (R := ℝ) y z
  set gamma := (extChartAt I x).symm ∘ eta
  have heta : Icc 0 1 ⊆ ⇑eta ⁻¹' ((extChartAt I x).target ∩
      {w | ‖D w‖ₑ < C}) := by
    simp only [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq,
      ← segment_eq_image_lineMap, eta]
    apply Subset.trans _ hr
    exact ((convex_ball _ _).inter I.convex_range).segment_subset hy hz
  simp only [preimage_inter, subset_inter_iff] at heta
  have eta_smooth : CMDiff[Icc 0 1] 1 eta := by
    apply ContMDiff.contMDiffOn
    rw [contMDiff_iff_contDiff]
    exact ContinuousAffineMap.contDiff _
  have hdist :
      riemannianEDist I ((extChartAt I x).symm y)
          ((extChartAt I x).symm z) ≤ pathELength I gamma 0 1 := by
    apply riemannianEDist_le_pathELength _ _ _ zero_le_one
    · exact (contMDiffOn_extChartAt_symm x).comp eta_smooth heta.1
    · simp [gamma, eta, ContinuousAffineMap.coe_lineMap_eq]
    · simp [gamma, eta, ContinuousAffineMap.coe_lineMap_eq]
  apply hdist.trans
  rw [← lintegral_fderiv_lineMap_eq_edist,
    pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc (fun t ht ↦ ?_)
  have hcomp : mfderiv[Icc 0 1] gamma t =
      (mfderiv[range I] (extChartAt I x).symm (eta t)) ∘L
        (mfderiv[Icc 0 1] eta t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (heta.1 ht)
    · exact eta_smooth.mdifferentiableOn one_ne_zero t ht
    · exact heta.1.trans (preimage_mono (extChartAt_target_subset_range x))
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have happly : mfderiv[Icc 0 1] gamma t 1 =
      D (eta t) (mfderiv[Icc 0 1] eta t 1) := congr($hcomp 1)
  rw [happly]
  apply (ContinuousLinearMap.le_opENorm (D (eta t)) _).trans
  gcongr
  · exact (heta.2 ht).le
  · simp only [mfderivWithin_eq_fderivWithin]
    exact le_of_eq rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [T2Space M] in
theorem diffeo_edist_le
    [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
    [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1)
    {x : E} (hx : x ∈ Ψ.source) :
    ∃ C : ℝ≥0, 0 < C ∧ ∃ r : ℝ, 0 < r ∧
      Metric.ball x r ⊆ Ψ.source ∧
        ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r,
          riemannianEDist I (Ψ y) (Ψ z) ≤ C * edist y z := by
  let q := Ψ x
  rcases chart_symm_edist_le (I := I) q with ⟨C, C_pos, R, R_pos, hq⟩
  let F := extChartAt I q ∘ Ψ
  have hΨ : ContMDiffAt 𝓘(ℝ, E) I 1 Ψ x :=
    Ψ.contMDiffOn_toFun.contMDiffAt (Ψ.open_source.mem_nhds hx)
  have hF : ContDiffAt ℝ 1 F x := by
    apply contMDiffAt_iff_contDiffAt.mp
    simpa only [F, q] using
      (contMDiffAt_extChartAt (I := I) (x := q) (n := 1)).comp x hΨ
  obtain ⟨K, t, ht, hKt⟩ := hF.exists_lipschitzOnWith
  have hsrc :
      Ψ ⁻¹' (extChartAt I q).source ∈ 𝓝 x := by
    apply hΨ.continuousAt.preimage_mem_nhds
    simpa only [q] using extChartAt_source_mem_nhds (I := I) q
  have hF0 : F x = extChartAt I q q := by
    simp only [F, Function.comp_apply, q]
  have hball :
      F ⁻¹' Metric.ball (extChartAt I q q) R ∈ 𝓝 x := by
    apply hF.continuousAt.preimage_mem_nhds
    simpa only [hF0] using Metric.ball_mem_nhds (extChartAt I q q) R_pos
  let s := Ψ.source ∩ t ∩
    (Ψ ⁻¹' (extChartAt I q).source) ∩
      (F ⁻¹' Metric.ball (extChartAt I q q) R)
  have hs : s ∈ 𝓝 x := by
    exact inter_mem
      (inter_mem
        (inter_mem (Ψ.open_source.mem_nhds hx) ht)
        hsrc)
      hball
  obtain ⟨r, r_pos, hr⟩ := Metric.mem_nhds_iff.mp hs
  have hrSource : Metric.ball x r ⊆ Ψ.source :=
    fun y hy ↦ (hr hy).1.1.1
  refine ⟨C * K + 1, by positivity, r, r_pos, hrSource, ?_⟩
  intro y hy z hz
  rcases hr hy with ⟨⟨⟨hyΨ, hyt⟩, hySource⟩, hyBall⟩
  rcases hr hz with ⟨⟨⟨hzΨ, hzt⟩, hzSource⟩, hzBall⟩
  have hyRange : F y ∈ range I :=
    extChartAt_target_subset_range q
      ((extChartAt I q).map_source hySource)
  have hzRange : F z ∈ range I :=
    extChartAt_target_subset_range q
      ((extChartAt I q).map_source hzSource)
  have hyInv : (extChartAt I q).symm (F y) = Ψ y := by
    simpa only [F, Function.comp_apply] using
      (extChartAt I q).left_inv hySource
  have hzInv : (extChartAt I q).symm (F z) = Ψ z := by
    simpa only [F, Function.comp_apply] using
      (extChartAt I q).left_inv hzSource
  rw [← hyInv, ← hzInv]
  refine (hq (F y) ⟨hyBall, hyRange⟩ (F z) ⟨hzBall, hzRange⟩).trans ?_
  calc
    (C : ℝ≥0∞) * edist (F y) (F z)
        ≤ C * (K * edist y z) := mul_right_mono (hKt hyt hzt)
    _ = (C * K) * edist y z := by simp only [mul_assoc]
    _ ≤ (C * K + 1) * edist y z := by
      gcongr
      exact le_add_of_nonneg_right (by positivity)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [T2Space M] in
theorem param_edist_le
    [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1)
    {U : Set E} {L : ℝ}
    (hU : U ⊆ Ψ.source)
    (hspd : ∀ w ∈ U, ∀ ξ : E,
      ‖mfderiv 𝓘(ℝ, E) I Ψ w ξ‖ₑ ≤ ENNReal.ofReal (L * ‖ξ‖))
    {u v : E} (hseg : segment ℝ u v ⊆ U) :
    riemannianEDist I (Ψ u) (Ψ v) ≤
      ENNReal.ofReal (L * dist u v) := by
  let η := ContinuousAffineMap.lineMap (R := ℝ) u v
  let γ : ℝ → M := Ψ ∘ η
  have hηU : Set.MapsTo η (Set.Icc (0 : ℝ) 1) U := by
    intro t ht
    apply hseg
    rw [segment_eq_image_lineMap]
    exact ⟨t, ht, rfl⟩
  have hηsource : Set.MapsTo η (Set.Icc (0 : ℝ) 1) Ψ.source :=
    fun t ht => hU (hηU ht)
  have hηsmooth :
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 η (Set.Icc (0 : ℝ) 1) := by
    rw [contMDiffOn_iff_contDiffOn]
    exact η.contDiff.contDiffOn
  have hC : 0 ≤ max L 0 := le_max_right _ _
  have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∀ v : TangentSpace 𝓘(ℝ, E) (η t),
      ‖mfderiv 𝓘(ℝ, E) I Ψ (η t) v‖ₑ ≤
        ENNReal.ofReal (max L 0) * ‖v‖ₑ := by
    intro t ht v
    have hv : ‖v‖ₑ = ENNReal.ofReal ‖(v : E)‖ := by
      rw [← ofReal_norm]
    have h := hspd (η t) (hηU ⟨ht.1.le, ht.2.le⟩) (v : E)
    by_cases hL : 0 ≤ L
    · rw [max_eq_left hL, hv, ← ENNReal.ofReal_mul hL]
      exact h
    · have hLneg : L < 0 := lt_of_not_ge hL
      have hnonpos : L * ‖v‖ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hLneg.le (norm_nonneg _)
      have hzero : ENNReal.ofReal (L * ‖v‖) = 0 :=
        ENNReal.ofReal_eq_zero.mpr hnonpos
      rw [max_eq_right hLneg.le]
      simp only [ENNReal.ofReal_zero, zero_mul]
      exact h.trans_eq hzero
  have hpath : Manifold.riemannianEDist I (Ψ (η 0)) (Ψ (η 1)) ≤
      ENNReal.ofReal (max L 0) * Manifold.pathELength 𝓘(ℝ, E) η 0 1 := by
    exact DifferentialGeometry.Geometry.Metric.edist_le_mul_pathELength_of_enorm_mfderiv_le
      (I := 𝓘(ℝ, E)) (J := I) (f := (Ψ : E → M)) (U := Ψ.source)
      (hU := Ψ.open_source) (hf := Ψ.contMDiffOn_toFun)
      (γ := η) (a := 0) (b := 1) (C := max L 0) hC zero_le_one
      hηsmooth hηsource hbound
  have hlen : Manifold.pathELength 𝓘(ℝ, E) η 0 1 =
      ENNReal.ofReal (dist u v) := by
    rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
    simp only [mfderivWithin_eq_fderivWithin]
    refine (MeasureTheory.setLIntegral_congr_fun
      (g := fun t : ℝ => ‖fderivWithin ℝ (⇑η) (Set.Icc (0 : ℝ) 1) t 1‖ₑ)
      measurableSet_Icc ?_).trans ?_
    · intro t ht
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      have h1 : (NormedSpace.fromTangentSpace t)
          (1 : TangentSpace 𝓘(ℝ, ℝ) t) = (1 : ℝ) := rfl
      rw [h1]
      rfl
    · rw [show (⇑η : ℝ → E) = ContinuousAffineMap.lineMap (R := ℝ) u v from rfl]
      rw [lintegral_fderiv_lineMap_eq_edist, edist_dist]
  have hzero : η 0 = u := by
    simp [η, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_zero]
  have hone : η 1 = v := by
    simp [η, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_one]
  rw [hzero, hone, hlen] at hpath
  have hmain : riemannianEDist I (Ψ u) (Ψ v) ≤
      ENNReal.ofReal (max L 0) * ENNReal.ofReal (dist u v) := hpath
  by_cases hL : 0 ≤ L
  · rw [max_eq_left hL, ← ENNReal.ofReal_mul hL] at hmain
    exact hmain
  · rw [max_eq_right (le_of_lt (lt_of_not_ge hL))] at hmain
    have hzero' : ENNReal.ofReal (0 : ℝ) = 0 := ENNReal.ofReal_zero
    rw [hzero', zero_mul] at hmain
    exact hmain.trans (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (L * dist u v))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [T2Space M] in
theorem chart_inv_edist_le
    [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
    [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (α : M) {y₀ : E} (hy₀ : y₀ ∈ (extChartAt I α).target) :
    ∃ C : ℝ≥0, ∃ s ∈ 𝓝[(extChartAt I α).target] y₀,
      ∀ y ∈ s, ∀ z ∈ s,
        riemannianEDist I ((extChartAt I α).symm y)
            ((extChartAt I α).symm z) ≤ C * edist y z := by
  let q := (extChartAt I α).symm y₀
  rcases chart_symm_edist_le (I := I) q with ⟨C, -, r, hr, hq⟩
  let F := extChartAt I q ∘ (extChartAt I α).symm
  have hyCoord :
      y₀ ∈ ((extChartAt I α).symm ≫ extChartAt I q).source := by
    rw [PartialEquiv.trans_source]
    refine ⟨hy₀, ?_⟩
    change (extChartAt I α).symm y₀ ∈ (extChartAt I q).source
    simpa only [q] using mem_extChartAt_source (I := I) q
  have hF : ContDiffWithinAt ℝ 1 F (range I) y₀ := by
    simpa only [F] using
      contDiffWithinAt_ext_coord_change (I := I) q α hyCoord
  obtain ⟨K, t, ht, hKt⟩ :=
    hF.exists_lipschitzOnWith I.convex_range
  have hsrc :
      (extChartAt I α).symm ⁻¹' (extChartAt I q).source ∈ 𝓝 y₀ :=
    (continuousAt_extChartAt_symm'' (I := I) hy₀).preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := I) q)
  have hF0 : F y₀ = extChartAt I q q := by
    simp only [F, Function.comp_apply, q]
  have hball :
      F ⁻¹' Metric.ball (extChartAt I q q) r ∈ 𝓝[range I] y₀ := by
    apply hF.continuousWithinAt.preimage_mem_nhdsWithin
    simpa only [hF0] using Metric.ball_mem_nhds (extChartAt I q q) hr
  let s := t ∩ (extChartAt I α).target ∩
    ((extChartAt I α).symm ⁻¹' (extChartAt I q).source) ∩
      (F ⁻¹' Metric.ball (extChartAt I q q) r)
  have hsRange : s ∈ 𝓝[range I] y₀ := by
    exact inter_mem
      (inter_mem
        (inter_mem ht (extChartAt_target_mem_nhdsWithin_of_mem hy₀))
        (mem_nhdsWithin_of_mem_nhds hsrc))
      hball
  have hsTarget : s ∈ 𝓝[(extChartAt I α).target] y₀ :=
    (nhdsWithin_mono y₀ (extChartAt_target_subset_range α)) hsRange
  refine ⟨C * K, s, hsTarget, ?_⟩
  intro y hy z hz
  rcases hy with ⟨⟨⟨hyt, hyTarget⟩, hySource⟩, hyBall⟩
  rcases hz with ⟨⟨⟨hzt, hzTarget⟩, hzSource⟩, hzBall⟩
  have hyRange : F y ∈ range I :=
    extChartAt_target_subset_range q
      ((extChartAt I q).map_source hySource)
  have hzRange : F z ∈ range I :=
    extChartAt_target_subset_range q
      ((extChartAt I q).map_source hzSource)
  have hyInv :
      (extChartAt I q).symm (F y) = (extChartAt I α).symm y := by
    simpa only [F, Function.comp_apply] using
      (extChartAt I q).left_inv hySource
  have hzInv :
      (extChartAt I q).symm (F z) = (extChartAt I α).symm z := by
    simpa only [F, Function.comp_apply] using
      (extChartAt I q).left_inv hzSource
  rw [← hyInv, ← hzInv]
  refine (hq (F y) ⟨hyBall, hyRange⟩ (F z) ⟨hzBall, hzRange⟩).trans ?_
  calc
    (C : ℝ≥0∞) * edist (F y) (F z)
        ≤ C * (K * edist y z) := mul_right_mono (hKt hyt hzt)
    _ = (C * K) * edist y z := by simp only [mul_assoc]

theorem continuousOn_riemannianEDist_toReal_on_finite
    (g : SmoothRiemannianMetric I M) (p : M) :
    letI : RiemannianBundle (fun (x : M) ↦ TangentSpace I x) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ContinuousOn (fun q : M ↦ (riemannianEDist I p q).toReal)
      {q : M | riemannianEDist I p q ≠ (∞ : ℝ≥0∞)} := by
  let : RiemannianBundle (fun (x : M) ↦ TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  refine ENNReal.continuousOn_toReal.comp'
    (continuous_riemannianEDist g p).continuousOn (fun q hq ↦ ?_)
  exact hq

omit [FiniteDimensional ℝ E] in
theorem dist_lt_riedist_compact
    {N : Type*} [PseudoMetricSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N]
    (g : SmoothRiemannianMetric I N) (K : Set N) (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    letI : RiemannianBundle (fun x : N ↦ TangentSpace I x) :=
      ⟨g.toRiemannianMetric⟩
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y ∈ K,
      riemannianEDist I x y < ENNReal.ofReal δ → dist x y < ε := by
  let : RiemannianBundle (fun x : N ↦ TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : N ↦ TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  have : RegularSpace N := inferInstance
  let rdist : PseudoEMetricSpace N := PseudoEMetricSpace.ofRiemannianMetric I N
  let krdist : PseudoEMetricSpace K := PseudoEMetricSpace.induced ((↑) : K → N) rdist
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hE : krdist.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace K) := rfl
  have hM : PseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace K) := rfl
  obtain ⟨δ, hδ, hδsub⟩ :=
    @DifferentialGeometry.Topology.MetricSpace.exists_pos_forall_dist_lt_of_edist_lt_of_compact
      K _ _ _ krdist hE hM ε hε
  let δr : ℝ := (min δ 1).toReal
  have hminpos : 0 < min δ 1 := lt_min hδ zero_lt_one
  have hmin_lt_top : min δ 1 < ⊤ := lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top
  have hδrpos : 0 < δr := by
    rw [ENNReal.toReal_pos_iff]
    exact ⟨hminpos, hmin_lt_top⟩
  refine ⟨δr, hδrpos, ?_⟩
  intro x hx y hy hxy
  let xK : K := ⟨x, hx⟩
  let yK : K := ⟨y, hy⟩
  have hxyK : @edist K krdist.toEDist xK yK < min δ 1 := by
    change riemannianEDist I x y < min δ 1
    rw [← ENNReal.ofReal_toReal hmin_lt_top.ne]
    exact hxy
  have hdist := hδsub xK yK (lt_of_lt_of_le hxyK (min_le_left _ _))
  change dist x y < ε
  simpa only [xK, yK, Subtype.dist_eq] using hdist

section CompactMetric

variable {N : Type*} [PseudoMetricSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [CompactSpace N]

omit [FiniteDimensional ℝ E] in
theorem dist_lt_of_riedist
    (g : SmoothRiemannianMetric I N) {ε : ℝ} (hε : 0 < ε) :
    letI : RiemannianBundle (fun x : N ↦ TangentSpace I x) :=
      ⟨g.toRiemannianMetric⟩
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : N,
      riemannianEDist I x y < ENNReal.ofReal δ → dist x y < ε := by
  let : RiemannianBundle (fun x : N ↦ TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  let : RegularSpace N := inferInstance
  let : IsContinuousRiemannianBundle E (fun x : N ↦ TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let rdist : PseudoEMetricSpace N := PseudoEMetricSpace.ofRiemannianMetric I N
  have hE : rdist.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace N) := rfl
  have hM : PseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace N) := rfl
  obtain ⟨δ, hδ, hδsub⟩ :=
    @DifferentialGeometry.Topology.MetricSpace.exists_pos_forall_dist_lt_of_edist_lt_of_compact
      N _ _ _ rdist hE hM ε hε
  let δr : ℝ := (min δ 1).toReal
  have hminpos : 0 < min δ 1 := lt_min hδ zero_lt_one
  have hmin_lt_top : min δ 1 < ⊤ := lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top
  have hδrpos : 0 < δr := by
    rw [ENNReal.toReal_pos_iff]
    exact ⟨hminpos, hmin_lt_top⟩
  refine ⟨δr, hδrpos, ?_⟩
  intro x y hxy
  have hxy' : @edist N rdist.toEDist x y < min δ 1 := by
    change riemannianEDist I x y < min δ 1
    rw [← ENNReal.ofReal_toReal hmin_lt_top.ne]
    exact hxy
  exact hδsub x y (lt_of_lt_of_le hxy' (min_le_left _ _))

end CompactMetric



end DifferentialGeometry.Geometry.Comparison.Distance

end

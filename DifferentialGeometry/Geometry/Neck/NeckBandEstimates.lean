module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullbackScaling
public import DifferentialGeometry.Geometry.Submanifold.EqualDimensionImmersion
public import DifferentialGeometry.Geometry.Neck.EndNeckCylindricalChart
public import DifferentialGeometry.Geometry.MinimalSurface.NeckExclusion

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.Neck

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold Background.ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {h : SmoothRiemannianMetric Background.ThreeModel M} {δ : ℝ} {k : ℕ}

omit [T2Space M] [SigmaCompactSpace M] in
theorem StaticCap.NormalizedNeck.metricDerivNorm_le (N : NormalizedNeck h δ k) (hk : 2 ≤ k)
    {x : neckBuffer δ} (hx : x ∈ neckClosedTest δ) {m : ℕ} (hm : m ≤ 2) :
    metricDerivNorm m N.normalizedMetric
      ((Geometry.Metric.roundCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2)).restrictOpen
        (neckBuffer δ))
      ((Geometry.Metric.roundCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2)).restrictOpen
        (neckBuffer δ)) x ≤ δ := by
  rw [← roundCylinderMetric_eq_geometry]
  exact (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.derivNorm_le_sup (isCompact_neckClosedTest δ) (hm.trans hk) _ _ _ hx).trans
    N.closeness.le

omit [T2Space M] [SigmaCompactSpace M] in
theorem StaticCap.NormalizedNeck.scalar_lower (N : NormalizedNeck h δ k) (hk : 2 ≤ k)
    (hδ : δ ≤ 1 / 8646) {x : neckBuffer δ} (hx : x ∈ neckClosedTest δ) :
    1 / 2 ≤ metricScalarAt N.normalizedMetric x := by
  have h1 := abs_scalar_curvature_restricted_roundCylinder_sub_one_le (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
    (neckBuffer δ) N.normalizedMetric x δ (by linarith)
    (fun m hm => N.metricDerivNorm_le hk hx hm)
  have h2 := (abs_le.mp h1).1
  linarith

theorem mfderiv_height_apply (x : StaticCap.neckBuffer δ) (w : TangentSpace StaticCap.NeckCylinderModel x) :
    mfderiv StaticCap.NeckCylinderModel 𝓘(ℝ, ℝ) (fun y : StaticCap.neckBuffer δ => y.1.2) x w = w.2 := by
  have hval : MDifferentiableAt StaticCap.NeckCylinderModel StaticCap.NeckCylinderModel
      (Subtype.val : StaticCap.neckBuffer δ → StaticCap.NeckCylinder) x :=
    (hasMFDerivAt_subtype_val (I := StaticCap.NeckCylinderModel) (StaticCap.neckBuffer δ) x).mdifferentiableAt
  have hsnd : MDifferentiableAt StaticCap.NeckCylinderModel 𝓘(ℝ, ℝ) (Prod.snd : StaticCap.NeckCylinder → ℝ) x.1 :=
    mdifferentiableAt_snd
  have hc := mfderiv_comp x hsnd hval
  change mfderiv StaticCap.NeckCylinderModel 𝓘(ℝ, ℝ)
    (Prod.snd ∘ (Subtype.val : StaticCap.neckBuffer δ → StaticCap.NeckCylinder)) x w = _
  rw [hc, ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply, mfderiv_snd]
  rfl

omit [T2Space M] [SigmaCompactSpace M] in
theorem StaticCap.NormalizedNeck.dz_sq_le (N : NormalizedNeck h δ k) (hk : 2 ≤ k) (hδ : δ ≤ 1 / 2)
    {x : neckBuffer δ} (hx : x ∈ neckClosedTest δ) (w : TangentSpace NeckCylinderModel x) :
    (show ℝ from mfderiv NeckCylinderModel 𝓘(ℝ, ℝ) (fun y : neckBuffer δ => y.1.2) x w) ^ 2 ≤
      4 * N.normalizedMetric.inner x w w := by
  rw [mfderiv_height_apply]
  have h0 := N.metricDerivNorm_le hk hx (m := 0) (by norm_num)
  have hδ0 : 0 ≤ δ := (Real.sqrt_nonneg _).trans h0
  have hcmp := (Geometry.Metric.sqrt_inner_comparison_of_metric_difference N.normalizedMetric
    ((Geometry.Metric.roundCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2)).restrictOpen
        (neckBuffer δ)) x δ (by linarith) h0 w).1
  have hA : 0 ≤ ((Geometry.Metric.roundCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2)).restrictOpen
        (neckBuffer δ)).inner x w w := metric_inner_self_nonneg _ _ _
  have hB : 0 ≤ N.normalizedMetric.inner x w w := metric_inner_self_nonneg _ _ _
  have hsq := pow_le_pow_left₀ (by positivity) hcmp 2
  rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hA, Real.sq_sqrt hB] at hsq
  have hRC : ((Geometry.Metric.roundCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2)).restrictOpen
        (neckBuffer δ)).inner x w w =
      2 * inner ℝ (dIncl (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2) x.1.1 w.1)
        (dIncl (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2) x.1.1 w.1) + w.2 * w.2 :=
    Geometry.Metric.roundCylinderMetric_inner (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2) x.1 w w
  have hin := real_inner_self_nonneg (x := dIncl (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2) x.1.1 w.1)
  nlinarith [mul_nonneg (sub_nonneg.mpr hδ) hA]

omit [T2Space M] [SigmaCompactSpace M] in
theorem StaticCap.NormalizedNeck.normalizedMetric_eq_localPull (N : NormalizedNeck h δ k) :
    N.normalizedMetric = localPullMetric (scaleMetric N.scale N.scale_pos h)
      (N.chart : neckBuffer δ → M) N.isLocalDiffeomorph_chart := by
  apply SmoothRiemannianMetric.ext_inner
  intro y V W
  rw [localPullMetric_inner, scaleMetric_inner, N.normalized_inner]

omit [SigmaCompactSpace M] in
theorem StaticCap.NormalizedNeck.metricScalarAt_chart (N : NormalizedNeck h δ k) (x : neckBuffer δ) :
    metricScalarAt (scaleMetric N.scale N.scale_pos h) (N.chart x) =
      metricScalarAt N.normalizedMetric x := by
  rw [N.normalizedMetric_eq_localPull, metricScalarAt_localPullMetric_scaleMetric,
    metricScalarAt_scaleMetric]

def StaticCap.NormalizedNeck.height (N : NormalizedNeck h δ k) : M → ℝ :=
  Subtype.val.extend (fun y : N.cylindricalChart.target =>
    (N.cylindricalChart.chart.symm y :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ).2) (fun _ => 0)

omit [T2Space M] [SigmaCompactSpace M] in
theorem StaticCap.NormalizedNeck.height_chart (N : NormalizedNeck h δ k) (x : neckBuffer δ) :
    N.height (N.chart x) = x.1.2 := by
  rw [← N.cylindricalChart_chart_apply x]
  unfold StaticCap.NormalizedNeck.height
  rw [Subtype.val_injective.extend_apply]
  exact congrArg (fun y : N.cylindricalChart.domain =>
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ).2)
    (N.cylindricalChart.chart.symm_apply_apply x)

omit [T2Space M] [SigmaCompactSpace M] in
theorem StaticCap.NormalizedNeck.isOpen_range_chart (N : NormalizedNeck h δ k) :
    IsOpen (Set.range (N.chart : neckBuffer δ → M)) := by
  rw [← N.cylindricalChart_target]
  exact N.cylindricalChart.target.isOpen

omit [T2Space M] [SigmaCompactSpace M] in
theorem StaticCap.NormalizedNeck.contMDiffOn_height (N : NormalizedNeck h δ k) :
    ContMDiffOn Background.ThreeModel 𝓘(ℝ, ℝ) ∞ N.height (Set.range (N.chart : neckBuffer δ → M)) := by
  have hq : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun y : N.cylindricalChart.domain =>
        (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ).2) :=
    contMDiff_snd.comp contMDiff_subtype_val
  have hf : ContMDiff Background.ThreeModel 𝓘(ℝ) ∞ (fun y : N.cylindricalChart.target =>
      (N.cylindricalChart.chart.symm y :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ).2) :=
    hq.comp N.cylindricalChart.chart.symm.contMDiff
  have h := contMDiffOn_extend_from_open N.cylindricalChart.target
    (fun y : N.cylindricalChart.target =>
      (N.cylindricalChart.chart.symm y :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ).2) (fun _ => 0)
    (A := Set.univ) isOpen_univ hf.contMDiffOn
  rw [Set.image_univ, Subtype.range_coe, N.cylindricalChart_target] at h
  exact h

theorem isCompact_neckHeightLe (δ c : ℝ) (hc : c ≤ δ⁻¹) :
    IsCompact {y : StaticCap.neckBuffer δ | |y.1.2| ≤ c} := by
  rw [Topology.IsEmbedding.isCompact_iff
    (Topology.IsEmbedding.subtypeVal (p := fun q => q ∈ StaticCap.neckBuffer δ))]
  have himg : (Subtype.val '' {y : StaticCap.neckBuffer δ | |y.1.2| ≤ c} : Set StaticCap.NeckCylinder) =
      (Set.univ : Set (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)) ×ˢ Icc (-c) c := by
    ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨Set.mem_univ _, abs_le.mp hy⟩
    · rintro ⟨-, hq⟩
      refine ⟨⟨q, ?_⟩, abs_le.mpr hq, rfl⟩
      change -δ⁻¹ - 1 < q.2 ∧ q.2 < δ⁻¹ + 1
      constructor <;> linarith [hq.1, hq.2]
  rw [himg]
  exact isCompact_univ.prod isCompact_Icc

omit [SigmaCompactSpace M] in
theorem StaticCap.NormalizedNeck.closure_band_subset_range (N : NormalizedNeck h δ k)
    (h20 : 20 ≤ δ⁻¹) :
    closure {p : M | p ∈ Set.range (N.chart : neckBuffer δ → M) ∧ |N.height p| < 20} ⊆
      Set.range (N.chart : neckBuffer δ → M) := by
  have hK : IsCompact (N.chart '' {y : neckBuffer δ | |y.1.2| ≤ 20}) :=
    (isCompact_neckHeightLe δ 20 h20).image N.chart.continuous
  have hsub : {p : M | p ∈ Set.range (N.chart : neckBuffer δ → M) ∧ |N.height p| < 20} ⊆
      N.chart '' {y : neckBuffer δ | |y.1.2| ≤ 20} := by
    rintro _ ⟨⟨y, rfl⟩, hy⟩
    rw [N.height_chart] at hy
    exact ⟨y, hy.le, rfl⟩
  exact (closure_minimal hsub hK.isClosed).trans (Set.image_subset_range _ _)

omit [T2Space M] [SigmaCompactSpace M] in
theorem StaticCap.NormalizedNeck.height_dz_sq_le (N : NormalizedNeck h δ k) (hk : 2 ≤ k)
    (hδ : δ ≤ 1 / 2) (h20 : 20 ≤ δ⁻¹) {p : M} (hp : p ∈ Set.range (N.chart : neckBuffer δ → M))
    (hz : |N.height p| < 20) (w : TangentSpace Background.ThreeModel p) :
    (show ℝ from mfderiv Background.ThreeModel 𝓘(ℝ, ℝ) N.height p w) ^ 2 ≤
      4 * (scaleMetric N.scale N.scale_pos h).inner p w w := by
  obtain ⟨x, rfl⟩ := hp
  rw [N.height_chart] at hz
  have hx : x ∈ neckClosedTest δ := abs_le.mp (hz.le.trans h20)
  let e : TangentSpace NeckCylinderModel x ≃L[ℝ] TangentSpace Background.ThreeModel (N.chart x) :=
    N.isLocalDiffeomorph_chart.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x
  have he : (e : TangentSpace NeckCylinderModel x →L[ℝ]
      TangentSpace Background.ThreeModel (N.chart x)) =
      mfderiv NeckCylinderModel Background.ThreeModel (N.chart : neckBuffer δ → M) x :=
    N.isLocalDiffeomorph_chart.mfderivToContinuousLinearEquiv_coe (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x
  have hsurj : Function.Surjective
      (mfderiv NeckCylinderModel Background.ThreeModel (N.chart : neckBuffer δ → M) x) :=
    (congrArg (fun f : TangentSpace NeckCylinderModel x →L[ℝ]
      TangentSpace Background.ThreeModel (N.chart x) => Function.Surjective f) he).mp e.surjective
  obtain ⟨v, rfl⟩ := hsurj w
  have hZ : MDifferentiableAt Background.ThreeModel 𝓘(ℝ, ℝ) N.height (N.chart x) :=
    ((N.contMDiffOn_height _ ⟨x, rfl⟩).contMDiffAt
      (N.isOpen_range_chart.mem_nhds ⟨x, rfl⟩)).mdifferentiableAt (by simp)
  have hC : MDifferentiableAt NeckCylinderModel Background.ThreeModel (N.chart : neckBuffer δ → M) x :=
    (N.chart_smooth.contMDiff.mdifferentiableAt (by simp))
  have hcomp : N.height ∘ (N.chart : neckBuffer δ → M) = fun y : neckBuffer δ => y.1.2 :=
    funext N.height_chart
  have hchain := mfderiv_comp_apply x hZ hC v
  have hfun := congrArg (fun f : neckBuffer δ → ℝ =>
    mfderiv NeckCylinderModel 𝓘(ℝ, ℝ) f x v) hcomp
  have hdz :
      (show ℝ from mfderiv Background.ThreeModel 𝓘(ℝ, ℝ) N.height (N.chart x)
        (mfderiv NeckCylinderModel Background.ThreeModel (N.chart : neckBuffer δ → M) x v)) =
      (show ℝ from mfderiv NeckCylinderModel 𝓘(ℝ, ℝ) (fun y : neckBuffer δ => y.1.2) x v) :=
    hchain.symm.trans hfun
  have hmetric : N.normalizedMetric.inner x v v =
      (scaleMetric N.scale N.scale_pos h).inner (N.chart x)
        (mfderiv NeckCylinderModel Background.ThreeModel (N.chart : neckBuffer δ → M) x v)
        (mfderiv NeckCylinderModel Background.ThreeModel (N.chart : neckBuffer δ → M) x v) := by
    rw [scaleMetric_inner]
    exact N.normalized_inner x v v
  exact (congrArg (fun a : ℝ => a ^ 2) hdz).le.trans
    ((N.dz_sq_le hk hδ hx v).trans_eq (congrArg (fun a : ℝ => 4 * a) hmetric))

omit [SigmaCompactSpace M] in
theorem StaticCap.NormalizedNeck.band_estimates (N : NormalizedNeck h δ k) (hk : 2 ≤ k)
    (hδ : δ ≤ 1 / 8646) :
    IsOpen (Set.range (N.chart : neckBuffer δ → M)) ∧
    ContMDiffOn Background.ThreeModel 𝓘(ℝ, ℝ) ∞ N.height (Set.range (N.chart : neckBuffer δ → M)) ∧
    closure {p : M | p ∈ Set.range (N.chart : neckBuffer δ → M) ∧ |N.height p| < 20} ⊆
      Set.range (N.chart : neckBuffer δ → M) ∧
    (∀ p ∈ Set.range (N.chart : neckBuffer δ → M), |N.height p| < 20 →
      1 / 2 ≤ metricScalarAt (scaleMetric N.scale N.scale_pos h) p) ∧
    (∀ p ∈ Set.range (N.chart : neckBuffer δ → M), |N.height p| < 20 →
      ∀ w : TangentSpace Background.ThreeModel p,
        (show ℝ from mfderiv Background.ThreeModel 𝓘(ℝ, ℝ) N.height p w) ^ 2 ≤
          4 * (scaleMetric N.scale N.scale_pos h).inner p w w) := by
  have h20 : 20 ≤ δ⁻¹ := by
    have hpos := N.delta_pos
    rw [le_inv_comm₀ (by norm_num) hpos]
    linarith
  refine ⟨N.isOpen_range_chart, N.contMDiffOn_height,
    N.closure_band_subset_range h20, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ hz
    rw [N.height_chart] at hz
    have hx : x ∈ neckClosedTest δ := abs_le.mp (hz.le.trans h20)
    rw [N.metricScalarAt_chart]
    exact N.scalar_lower hk hδ hx
  · intro p hp hz w
    exact N.height_dz_sq_le hk (by linarith) h20 hp hz w

omit [SigmaCompactSpace M] in
theorem exists_eta_band_estimates :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ {h : SmoothRiemannianMetric Background.ThreeModel M} {δ : ℝ} {k : ℕ}
      (N : StaticCap.NormalizedNeck h δ k), 2 ≤ k → δ < η₀ →
      IsOpen (Set.range (N.chart : StaticCap.neckBuffer δ → M)) ∧
      ContMDiffOn Background.ThreeModel 𝓘(ℝ, ℝ) ∞ N.height (Set.range (N.chart : StaticCap.neckBuffer δ → M)) ∧
      closure {p : M | p ∈ Set.range (N.chart : StaticCap.neckBuffer δ → M) ∧ |N.height p| < 20} ⊆
        Set.range (N.chart : StaticCap.neckBuffer δ → M) ∧
      (∀ p ∈ Set.range (N.chart : StaticCap.neckBuffer δ → M), |N.height p| < 20 →
        1 / 2 ≤ metricScalarAt (scaleMetric N.scale N.scale_pos h) p) ∧
      (∀ p ∈ Set.range (N.chart : StaticCap.neckBuffer δ → M), |N.height p| < 20 →
        ∀ w : TangentSpace Background.ThreeModel p,
          (show ℝ from mfderiv Background.ThreeModel 𝓘(ℝ, ℝ) N.height p w) ^ 2 ≤
            4 * (scaleMetric N.scale N.scale_pos h).inner p w w) :=
  ⟨1 / 8646, by norm_num, fun N hk hδ => N.band_estimates hk hδ.le⟩

omit [T2Space M] [SigmaCompactSpace M] in
theorem abs_mfderiv_height_le {g : SmoothRiemannianMetric Background.ThreeModel M} (Z : M → ℝ) {p : M}
    (hdz : ∀ w : TangentSpace Background.ThreeModel p,
      (show ℝ from mfderiv Background.ThreeModel 𝓘(ℝ, ℝ) Z p w) ^ 2 ≤ 4 * g.inner p w w)
    (w : TangentSpace Background.ThreeModel p) :
    |show ℝ from mfderiv Background.ThreeModel 𝓘(ℝ, ℝ) Z p w| ≤ 2 * Real.sqrt (g.inner p w w) := by
  have h := hdz w
  have h0 : 0 ≤ g.inner p w w := metric_inner_self_nonneg g p w
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, Real.sq_sqrt h0]
  linarith

end DifferentialGeometry.Geometry.Neck

open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Neck.StaticCap
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold Background.ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {h : SmoothRiemannianMetric Background.ThreeModel M} {δ : ℝ} {k : ℕ}

omit [SigmaCompactSpace M] in
theorem not_mem_middle_sphere_of_normalizedNeck (N : NormalizedNeck h δ k) (hk : 2 ≤ k)
    (hδ : δ ≤ 1 / 8646) {q : C(closedDisk, M)} (hq : DiskSmoothInterior (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) q)
    (htrace : ∀ θ : loopCircle, diskTrace q θ ∉
      closure {p : M | p ∈ Set.range (N.chart : neckBuffer δ → M) ∧ |N.height p| < 20})
    (hIMS05 : ∀ (z₀ : ℂ) (r : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 → 0 < r →
      IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧
        MinimalSurface.diskEDist (scaleMetric N.scale N.scale_pos h) q z₀ z ≤ ENNReal.ofReal r} →
      (∃ z ∈ Metric.ball (0 : ℂ) 1,
        MinimalSurface.diskEDist (scaleMetric N.scale N.scale_pos h) q z₀ z = ENNReal.ofReal r) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        MinimalSurface.diskEDist (scaleMetric N.scale N.scale_pos h) q z₀ z ≤ ENNReal.ofReal r →
        ∀ᶠ w in 𝓝 z, 1 / 2 ≤
          metricScalarAt (scaleMetric N.scale N.scale_pos h) (diskExtension q w)) →
      r ≤ 2 * Real.pi * Real.sqrt (2 / (3 * (1 / 2)))) :
    ∀ ζ : closedDisk, ¬ (q ζ ∈ Set.range (N.chart : neckBuffer δ → M) ∧
      N.height (q ζ) = 0) := by
  obtain ⟨hopen, hsm, hcl, hR, hdz⟩ := N.band_estimates hk hδ
  exact MinimalSurface.not_mem_middle_sphere_of_stability_bound (scaleMetric N.scale N.scale_pos h) hq
    hopen (hsm.of_le (by exact_mod_cast le_top)) hcl hdz hR htrace hIMS05

end DifferentialGeometry.Geometry.Neck

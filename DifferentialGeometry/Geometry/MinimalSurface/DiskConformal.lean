module

public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.MinimalSurface.NeckDiskDistanceProperties
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskMetricLocality
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDisk
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.OpenTargetDifferential
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothExtension

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.Geometry.MinimalSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

def diskConformalFactor (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (q : C(closedDisk, M))
    (z : ℂ) : ℝ :=
  g.inner (diskExtension q z) (diskMapPartial (diskExtension q) z 1)
    (diskMapPartial (diskExtension q) z 1)

theorem inner_mfderiv_of_conformal (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M}
    {z : ℂ} (h : DiskMapConformalAt g U z) (v : ℂ) :
    g.inner (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z v) =
      ‖v‖ ^ 2 * g.inner (U z) (diskMapPartial U z 1) (diskMapPartial U z 1) := by
  obtain ⟨h01, h11⟩ := h
  let A : ℂ →L[ℝ] TangentSpace 𝓘(ℝ, E) (U z) := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z
  change g.inner (U z) (A 1) (A Complex.I) = 0 at h01
  change g.inner (U z) (A 1) (A 1) = g.inner (U z) (A Complex.I) (A Complex.I) at h11
  change g.inner (U z) (A v) (A v) = ‖v‖ ^ 2 * g.inner (U z) (A 1) (A 1)
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  have hAv : A v = v.re • A 1 + v.im • A Complex.I := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
  have hsym : g.inner (U z) (A Complex.I) (A 1) = 0 := by
    rw [g.symm]
    exact h01
  rw [hAv]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [h01, hsym, ← h11]
  have hn : ‖v‖ ^ 2 = v.re * v.re + v.im * v.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [hn]
  ring

theorem diskConformalFactor_nonneg (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (q : C(closedDisk, M)) (z : ℂ) : 0 ≤ diskConformalFactor g q z := by
  unfold diskConformalFactor
  by_cases h : diskMapPartial (E := E) (diskExtension q) z 1 = 0
  · rw [h]
    simp
  · exact (g.pos _ _ h).le


theorem diskExtension_eventuallyEq_of_extension {Y : Type*} [TopologicalSpace Y]
    {u : C(closedDisk, Y)} {U : ℂ → Y} (hU : ∀ w : closedDisk, U w = u w) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    diskExtension u =ᶠ[𝓝 z] U := by
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
  have hy' : y ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hy
  have h := diskExtension_coe u ⟨y, hy'⟩
  change diskExtension u y = u ⟨y, hy'⟩ at h
  rw [h, ← hU ⟨y, hy'⟩]

theorem riemannianCurveSpeed_seg_conformal (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {q : C(closedDisk, M)} (hq : DiskSmoothInterior (E := E) q)
    (hconf : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g (diskExtension q) z)
    {x y : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1) (hy : y ∈ Metric.ball (0 : ℂ) 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    riemannianCurveSpeed g (diskExtension q ∘ fun t : ℝ => x + t • (y - x)) t =
      Real.sqrt (diskConformalFactor g q (x + t • (y - x))) * ‖y - x‖ := by
  have hmem : x + t • (y - x) ∈ Metric.ball (0 : ℂ) 1 := by
    have h := (convex_ball (0 : ℂ) 1) hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have e : x + t • (y - x) = (1 - t) • x + t • y := by module
    rw [e]
    exact h
  have hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (diskExtension q) (Metric.ball (0 : ℂ) 1) :=
    hq.of_le (by exact_mod_cast le_top)
  have hvd : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) t := by
    simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) (x + t • (y - x)) :=
    (hf.contMDiffAt (Metric.isOpen_ball.mem_nhds hmem)).mdifferentiableAt one_ne_zero
  have hs := riemannianCurveSpeed_comp (r := diskExtension q)
    (v := fun t : ℝ => x + t • (y - x)) (t := t) g hmd hvd.differentiableAt
  have hd : deriv (F := TangentSpace 𝓘(ℝ, ℂ) (x + t • (y - x)))
      (fun t : ℝ => x + t • (y - x)) t = y - x := hvd.deriv
  rw [hd] at hs
  rw [hs, inner_mfderiv_of_conformal g (hconf _ hmem), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), mul_comm]
  rfl

theorem diskSegLength_eq_conformal (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {q : C(closedDisk, M)} (hq : DiskSmoothInterior (E := E) q)
    (hconf : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g (diskExtension q) z)
    {x y : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1) (hy : y ∈ Metric.ball (0 : ℂ) 1) :
    diskSegLength g q x y = ∫⁻ t in Icc (0 : ℝ) 1,
      ENNReal.ofReal (Real.sqrt (diskConformalFactor g q (x + t • (y - x))) * ‖y - x‖) := by
  unfold diskSegLength riemannianCurveELength
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  rw [riemannianCurveSpeed_seg_conformal g hq hconf hx hy ht]

theorem diskEDist_le_add_conformal (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {q : C(closedDisk, M)} (hq : DiskSmoothInterior (E := E) q)
    (hconf : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g (diskExtension q) z)
    (z₀ : ℂ) {x y : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1) (hy : y ∈ Metric.ball (0 : ℂ) 1) :
    diskEDist g q z₀ y ≤ diskEDist g q z₀ x + ∫⁻ t in Icc (0 : ℝ) 1,
      ENNReal.ofReal (Real.sqrt (diskConformalFactor g q (x + t • (y - x))) * ‖y - x‖) := by
  have htri : diskEDist g q z₀ y ≤ diskEDist g q z₀ x + diskEDist g q x y := by
    unfold diskEDist
    exact DifferentialGeometry.Geometry.chainEDist_triangle
  refine htri.trans (add_le_add le_rfl ?_)
  have hseg : diskEDist g q x y ≤ diskSegLength g q x y := by
    unfold diskEDist
    exact DifferentialGeometry.Geometry.chainEDist_le_segment hx hy
  exact hseg.trans_eq (diskSegLength_eq_conformal g hq hconf hx hy)

theorem radius_bound_of_conformal [FiniteDimensional ℝ E]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {q : C(closedDisk, M)} (hq : DiskSmoothInterior (E := E) q)
    (hconf : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g (diskExtension q) z)
    {σ : ℝ} (hσ : 0 < σ)
    (hlam : ∀ (d : ℂ → ℝ≥0∞) (z₀ : ℂ) (r : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 → 0 < r → 0 < σ →
      d z₀ = 0 →
      (∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ y ∈ Metric.ball (0 : ℂ) 1, d y ≤ d x +
        ∫⁻ t in Icc (0 : ℝ) 1,
          ENNReal.ofReal (Real.sqrt (diskConformalFactor g q (x + t • (y - x))) * ‖y - x‖)) →
      IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧ d z ≤ ENNReal.ofReal r} →
      (∃ z ∈ Metric.ball (0 : ℂ) 1, d z = ENNReal.ofReal r) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, d z ≤ ENNReal.ofReal r →
        ∀ᶠ w in 𝓝 z, σ ≤ metricScalarAt g (diskExtension q w)) →
      r ≤ 2 * Real.pi * Real.sqrt (2 / (3 * σ))) :
    ∀ (z₀ : ℂ) (r : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 → 0 < r →
      IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧
        diskEDist g q z₀ z ≤ ENNReal.ofReal r} →
      (∃ z ∈ Metric.ball (0 : ℂ) 1, diskEDist g q z₀ z = ENNReal.ofReal r) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, diskEDist g q z₀ z ≤ ENNReal.ofReal r →
        ∀ᶠ w in 𝓝 z, σ ≤ metricScalarAt g (diskExtension q w)) →
      r ≤ 2 * Real.pi * Real.sqrt (2 / (3 * σ)) :=
  fun z₀ r hz₀ hr hK hS hR => hlam (diskEDist g q z₀) z₀ r hz₀ hr hσ
    (by
      unfold diskEDist
      exact DifferentialGeometry.Geometry.chainEDist_self hz₀)
    (fun _ hx _ hy => diskEDist_le_add_conformal g hq hconf z₀ hx hy) hK hS hR


section Opens

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]

omit [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X] in
theorem diskSmoothInterior_comp_val {U : TopologicalSpace.Opens X} {q : C(closedDisk, U)}
    (hq : DiskSmoothInterior (E := E) q) :
    DiskSmoothInterior (E := E)
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) :=
  contMDiff_subtype_val.comp_contMDiffOn hq

theorem diskMapConformalAt_comp_val [FiniteDimensional ℝ E]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) X) {U : TopologicalSpace.Opens X}
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) U) {q : C(closedDisk, U)}
    (hloc : ∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z), G.inner y = (g.restrictOpen U).inner y)
    {z : ℂ} (hz : DiskMapConformalAt G (diskExtension q) z) :
    DiskMapConformalAt g
      (diskExtension ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q)) z := by
  have hpt : ∀ v w : TangentSpace 𝓘(ℝ, E) (diskExtension q z),
      G.inner (diskExtension q z) v w = (g.restrictOpen U).inner (diskExtension q z) v w := by
    intro v w
    have h := (hloc (diskRetraction z)).self_of_nhds
    exact congrArg (fun A => A v w) h
  exact (diskMapConformalAt_restrictOpen g U (diskExtension q) z).mp
    ((diskMapConformalAt_congr_of_metric G (g.restrictOpen U) hpt).mp hz)


omit [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X] in
theorem injective_mfderiv_diskExtension_comp_val {U : TopologicalSpace.Opens X}
    {q : C(closedDisk, U)} {Q : ℂ → U} (hQ : SmoothDiskExtension (E := E) q Q) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) Q z)) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E)
      (diskExtension ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q)) z) := by
  have hev : diskExtension ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) =ᶠ[𝓝 z]
      (Subtype.val ∘ Q) :=
    diskExtension_eventuallyEq_of_extension (fun w => congrArg Subtype.val (hQ.1 w)) hz
  rw [hev.mfderiv_eq, DifferentialGeometry.Topology.mfderiv_subtypeVal_comp]
  exact hinj

theorem radius_bound_of_conformal_open [FiniteDimensional ℝ E]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) X) {U : TopologicalSpace.Opens X}
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) U) {γU : freeLoop U} {q : C(closedDisk, U)}
    (hMor : IsMorreyDisk G γU q)
    (hloc : ∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z), G.inner y = (g.restrictOpen U).inner y)
    {σ : ℝ} (hσ : 0 < σ)
    (hlam : ∀ (d : ℂ → ℝ≥0∞) (z₀ : ℂ) (r : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 → 0 < r → 0 < σ →
      d z₀ = 0 →
      (∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ y ∈ Metric.ball (0 : ℂ) 1, d y ≤ d x +
        ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (diskConformalFactor g
          ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) (x + t • (y - x))) *
            ‖y - x‖)) →
      IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧ d z ≤ ENNReal.ofReal r} →
      (∃ z ∈ Metric.ball (0 : ℂ) 1, d z = ENNReal.ofReal r) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, d z ≤ ENNReal.ofReal r →
        ∀ᶠ w in 𝓝 z, σ ≤ metricScalarAt g (diskExtension
          ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) w)) →
      r ≤ 2 * Real.pi * Real.sqrt (2 / (3 * σ))) :
    ∀ (z₀ : ℂ) (r : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 → 0 < r →
      IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧ diskEDist g
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) z₀ z ≤ ENNReal.ofReal r} →
      (∃ z ∈ Metric.ball (0 : ℂ) 1, diskEDist g
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) z₀ z = ENNReal.ofReal r) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, diskEDist g
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) z₀ z ≤ ENNReal.ofReal r →
        ∀ᶠ w in 𝓝 z, σ ≤ metricScalarAt g (diskExtension
          ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) w)) →
      r ≤ 2 * Real.pi * Real.sqrt (2 / (3 * σ)) :=
  radius_bound_of_conformal g (diskSmoothInterior_comp_val hMor.smoothInterior)
    (fun z hz => diskMapConformalAt_comp_val g G hloc (hMor.conformal z hz)) hσ hlam

end Opens

end DifferentialGeometry.Geometry.MinimalSurface

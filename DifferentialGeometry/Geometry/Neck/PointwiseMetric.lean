module

public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Flat
public import DifferentialGeometry.Geometry.Neck.PointwiseChart

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Neck

abbrev PointwiseMetric.E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := Metric.sphere (0 : PointwiseMetric.E3) 1
abbrev PointwiseMetric.IC := (𝓡 2).prod 𝓘(ℝ)
local instance PointwiseMetric.instFactEqNatFinrankRealE3HAddOfNat : Fact (Module.finrank ℝ PointwiseMetric.E3 = 2 + 1) := ⟨by simp⟩
private local instance (O : Opens (S2 × ℝ)) : SigmaCompactSpace O :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen PointwiseMetric.IC O.isOpen)

def pointwiseMetric (e : PointwiseMetric.E3 ≃ₗᵢ[ℝ] PointwiseMetric.E3) (z₀ : ℝ) {d B L : ℝ}
    (hfit : |z₀| + d⁻¹ + 1 ≤ B) (hBL : B < L)
    (H : SmoothRiemannianMetric PointwiseMetric.IC (openCylinder L)) :
    SmoothRiemannianMetric PointwiseMetric.IC (bufferedCylinder d) :=
  Diffeomorph.pullbackMetric
    (H.restrictOpenOfSubset (roundCylinderImage_bufferedCylinder_le e z₀ hfit hBL))
    (roundCylinderRestrict (n := 2) e z₀ (bufferedCylinder d))

theorem pointwiseMetric_inner (e : PointwiseMetric.E3 ≃ₗᵢ[ℝ] PointwiseMetric.E3) (z₀ : ℝ) {d B L : ℝ}
    (hfit : |z₀| + d⁻¹ + 1 ≤ B) (hBL : B < L)
    (H : SmoothRiemannianMetric PointwiseMetric.IC (openCylinder L))
    (x : bufferedCylinder d) (v w : TangentSpace PointwiseMetric.IC x) :
    (pointwiseMetric e z₀ hfit hBL H).inner x v w =
      H.inner (pointwiseCylinderMap e z₀ hfit hBL x)
        (mfderiv PointwiseMetric.IC PointwiseMetric.IC (pointwiseCylinderMap e z₀ hfit hBL) x v)
        (mfderiv PointwiseMetric.IC PointwiseMetric.IC (pointwiseCylinderMap e z₀ hfit hBL) x w) := by
  rw [pointwiseMetric, Diffeomorph.pullbackMetric_inner,
    SmoothRiemannianMetric.restrictSubset_inner]
  rw [roundCylinderRestrict_mfderiv, roundCylinderRestrict_mfderiv,
    pointwiseCylinderMap_mfderiv, pointwiseCylinderMap_mfderiv]
  rfl

theorem pointwiseMetric_reference (e : PointwiseMetric.E3 ≃ₗᵢ[ℝ] PointwiseMetric.E3) (z₀ : ℝ) {d B L : ℝ}
    (hfit : |z₀| + d⁻¹ + 1 ≤ B) (hBL : B < L) :
    pointwiseMetric e z₀ hfit hBL
      ((roundCylinderMetric (E := PointwiseMetric.E3) (n := 2)).restrictOpen (openCylinder L)) =
      referenceMetric d := by
  rw [pointwiseMetric, SmoothRiemannianMetric.restrictOpen_flat]
  exact pullback_roundCylinderMetric_roundCylinderRestrict e z₀ (bufferedCylinder d)

theorem metricDerivNorm_pointwiseMetric (e : PointwiseMetric.E3 ≃ₗᵢ[ℝ] PointwiseMetric.E3) (z₀ : ℝ) {d B L : ℝ}
    (hfit : |z₀| + d⁻¹ + 1 ≤ B) (hBL : B < L)
    (H HInf : SmoothRiemannianMetric PointwiseMetric.IC (openCylinder L)) (j : ℕ)
    (x : bufferedCylinder d) :
    metricDerivNorm j (pointwiseMetric e z₀ hfit hBL H)
      (pointwiseMetric e z₀ hfit hBL HInf) (referenceMetric d) x =
    metricDerivNorm j H HInf
      ((roundCylinderMetric (E := PointwiseMetric.E3) (n := 2)).restrictOpen (openCylinder L))
      (pointwiseCylinderMap e z₀ hfit hBL x) := by
  dsimp only [pointwiseMetric, referenceMetric]
  rw [metricDerivNorm_pullback_roundCylinderRestrict,
    ← SmoothRiemannianMetric.restrictOpen_flat
      (g := roundCylinderMetric (E := PointwiseMetric.E3) (n := 2))
      (roundCylinderImage_bufferedCylinder_le e z₀ hfit hBL),
    metricDerivNorm_flat]
  rfl

theorem metricDerivENormSupOn_pointwiseMetric (e : PointwiseMetric.E3 ≃ₗᵢ[ℝ] PointwiseMetric.E3) (z₀ : ℝ) {d B L : ℝ}
    (hfit : |z₀| + d⁻¹ + 1 ≤ B) (hBL : B < L)
    (H HInf : SmoothRiemannianMetric PointwiseMetric.IC (openCylinder L))
    (K : Set (bufferedCylinder d)) (p : ℕ) :
    metricDerivENormSupOn K p (pointwiseMetric e z₀ hfit hBL H)
      (pointwiseMetric e z₀ hfit hBL HInf) (referenceMetric d) =
    metricDerivENormSupOn (pointwiseCylinderMap e z₀ hfit hBL '' K) p H HInf
      ((roundCylinderMetric (E := PointwiseMetric.E3) (n := 2)).restrictOpen (openCylinder L)) := by
  simp only [metricDerivENormSupOn, metricDerivNorm_pointwiseMetric, iSup_image]

theorem pointwiseMetric_error_lt (e : PointwiseMetric.E3 ≃ₗᵢ[ℝ] PointwiseMetric.E3) (z₀ : ℝ) {d B L : ℝ}
    (hfit : |z₀| + d⁻¹ + 1 ≤ B) (hBL : B < L)
    (H : SmoothRiemannianMetric PointwiseMetric.IC (openCylinder L)) (k : ℕ) {η : ℝ}
    (hsmall : metricDerivENormSupOn {q : openCylinder L | q.val.2 ∈ Icc (-B) B} k H
      ((roundCylinderMetric (E := PointwiseMetric.E3) (n := 2)).restrictOpen (openCylinder L))
      ((roundCylinderMetric (E := PointwiseMetric.E3) (n := 2)).restrictOpen (openCylinder L)) < ENNReal.ofReal η) :
    metricDerivENormSupOn (controlledCylinder d) k (pointwiseMetric e z₀ hfit hBL H)
      (referenceMetric d) (referenceMetric d) < ENNReal.ofReal η := by
  have h := metricDerivENormSupOn_pointwiseMetric e z₀ hfit hBL H
    ((roundCylinderMetric (E := PointwiseMetric.E3) (n := 2)).restrictOpen (openCylinder L))
    (controlledCylinder d) k
  rw [pointwiseMetric_reference] at h
  rw [h]
  exact (metricDerivENormSupOn_mono
    (image_pointwiseCylinderMap_controlledCylinder_subset e z₀ hfit hBL) le_rfl H
      ((roundCylinderMetric (E := PointwiseMetric.E3) (n := 2)).restrictOpen (openCylinder L))
      ((roundCylinderMetric (E := PointwiseMetric.E3) (n := 2)).restrictOpen (openCylinder L))).trans_lt hsmall

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
theorem original_local {L : ℝ} (Φ : openCylinder L → M)
    (hΦ : ContMDiff PointwiseMetric.IC I ∞ Φ) (hm : ∀ x, Injective (mfderiv PointwiseMetric.IC I Φ x)) :
    IsLocalDiffeomorph PointwiseMetric.IC I ∞ Φ :=
  isLocalDiffeomorph_of_injective_mfderiv Φ hΦ hm (by
    rw [show Module.finrank ℝ E = 3 from Fact.out]
    simp)

omit [T2Space M] in
theorem pointwise_local {L : ℝ} (Φ : openCylinder L → M)
    (hΦ : ContMDiff PointwiseMetric.IC I ∞ Φ) (hm : ∀ x, Injective (mfderiv PointwiseMetric.IC I Φ x))
    (e : PointwiseMetric.E3 ≃ₗᵢ[ℝ] PointwiseMetric.E3) (z₀ : ℝ) {d B : ℝ}
    (hfit : |z₀| + d⁻¹ + 1 ≤ B) (hBL : B < L) :
    IsLocalDiffeomorph PointwiseMetric.IC I ∞ (pointwiseChart Φ e z₀ hfit hBL) :=
  isLocalDiffeomorph_of_injective_mfderiv _ (contMDiff_pointwiseChart Φ hΦ e z₀ hfit hBL)
    (immersion_pointwiseChart Φ hΦ hm e z₀ hfit hBL) (by
      rw [show Module.finrank ℝ E = 3 from Fact.out]
      simp)

theorem scale_pointwiseMetric_eq_pullback {L : ℝ}
    (g : SmoothRiemannianMetric I M) (Φ : openCylinder L → M)
    (hΦ : ContMDiff PointwiseMetric.IC I ∞ Φ) (hinj : Injective Φ)
    (hm : ∀ x, Injective (mfderiv PointwiseMetric.IC I Φ x)) (e : PointwiseMetric.E3 ≃ₗᵢ[ℝ] PointwiseMetric.E3)
    (z₀ : ℝ) {d B : ℝ} (hfit : |z₀| + d⁻¹ + 1 ≤ B) (hBL : B < L)
    (q : ℝ) (hq : 0 < q) (qNew : ℝ) (hqNew : 0 < qNew) :
    scaleMetric (qNew / q) (div_pos hqNew hq)
      (pointwiseMetric e z₀ hfit hBL
        (pullbackMetricOfInjectiveLocalDiffeomorph (scaleMetric q hq g) Φ
          (original_local Φ hΦ hm) hinj)) =
    pullbackMetricOfInjectiveLocalDiffeomorph (scaleMetric qNew hqNew g)
      (pointwiseChart Φ e z₀ hfit hBL) (pointwise_local Φ hΦ hm e z₀ hfit hBL)
      (injective_pointwiseChart Φ hinj e z₀ hfit hBL) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hd := hΦ.mdifferentiable (by simp)
  have hc := (contMDiff_pointwiseCylinderMap e z₀ hfit hBL).mdifferentiable (by simp)
  simp only [scaleMetric_inner, pointwiseMetric_inner,
    pullbackMetricOfInjectiveLocalDiffeomorph_inner, pointwiseChart,
    mfderiv_comp x (hd _) (hc _), ContinuousLinearMap.comp_apply, Function.comp_apply]
  rw [← mul_assoc, div_mul_cancel₀ qNew (ne_of_gt hq)]

end DifferentialGeometry.Geometry.Neck

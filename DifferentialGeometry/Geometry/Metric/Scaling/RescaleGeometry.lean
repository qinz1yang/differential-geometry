module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import Mathlib.Topology.UniformSpace.Equiv
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import DifferentialGeometry.Geometry.Metric.Scaling
public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Balls
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormBridge
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open Set Metric Bundle
open scoped Manifold ContDiff Topology ENNReal

namespace MetricSpace

def rescaleUniformEquiv {X : Type*} (m : MetricSpace X) (c : ℝ) (hc : 0 < c) :
    @UniformEquiv X X m.toUniformSpace (m.rescale c hc).toUniformSpace :=
  @UniformEquiv.mk X X m.toUniformSpace (m.rescale c hc).toUniformSpace (Equiv.refl X)
  (@LipschitzWith.uniformContinuous X X
    m.toPseudoEMetricSpace (m.rescale c hc).toPseudoEMetricSpace ⟨c, hc.le⟩ id
    (m.lipschitzWith_rescale_id c hc))
  (@LipschitzWith.uniformContinuous X X
    (m.rescale c hc).toPseudoEMetricSpace m.toPseudoEMetricSpace
    ⟨c⁻¹, inv_nonneg.mpr hc.le⟩ id (m.lipschitzWith_id_rescale c hc))

theorem rescale_completeSpace_iff {X : Type*} (m : MetricSpace X) (c : ℝ) (hc : 0 < c) :
    @CompleteSpace X (m.rescale c hc).toUniformSpace ↔ @CompleteSpace X m.toUniformSpace :=
  (@UniformEquiv.completeSpace_iff X X m.toUniformSpace (m.rescale c hc).toUniformSpace
    (m.rescaleUniformEquiv c hc)).symm

theorem rescale_dimH {X : Type*} (m : MetricSpace X) (c : ℝ) (hc : 0 < c) (s : Set X) :
    @dimH X (m.rescale c hc).toEMetricSpace s = @dimH X m.toEMetricSpace s := by
  apply le_antisymm
  · simpa only [image_id] using
      (@LipschitzWith.dimH_image_le X X m.toEMetricSpace (m.rescale c hc).toEMetricSpace
        ⟨c, hc.le⟩ id (m.lipschitzWith_rescale_id c hc) s)
  · simpa only [image_id] using
      (@LipschitzWith.dimH_image_le X X (m.rescale c hc).toEMetricSpace m.toEMetricSpace
        ⟨c⁻¹, inv_nonneg.mpr hc.le⟩ id (m.lipschitzWith_id_rescale c hc) s)

theorem rescale_ball {X : Type*} (m : MetricSpace X) (c : ℝ) (hc : 0 < c) (o : X) (r : ℝ) :
    @ball X (m.rescale c hc).toPseudoMetricSpace o (c * r) =
      @ball X m.toPseudoMetricSpace o r := by
  ext x
  change c * @dist X m.toDist x o < c * r ↔ @dist X m.toDist x o < r
  exact mul_lt_mul_iff_right₀ hc

theorem rescale_closedBall {X : Type*} (m : MetricSpace X) (c : ℝ) (hc : 0 < c) (o : X) (r : ℝ) :
    @closedBall X (m.rescale c hc).toPseudoMetricSpace o (c * r) =
      @closedBall X m.toPseudoMetricSpace o r := by
  ext x
  change c * @dist X m.toDist x o ≤ c * r ↔ @dist X m.toDist x o ≤ r
  exact mul_le_mul_iff_right₀ hc

end MetricSpace

noncomputable section

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def finiteScaleMetric {n : ℕ∞ω} (c : ℝ) (hc : 0 < c)
    (G : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) :
    ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _) where
  inner x := c • G.inner x
  symm x v w := by
    simp [smul_apply, smul_eq_mul, G.symm x v w]
  pos x v hv := by
    simpa [smul_apply, smul_eq_mul] using mul_pos hc (G.pos x v hv)
  isVonNBounded x := by
    by_cases hlarge : 1 ≤ c
    · refine (G.isVonNBounded x).subset ?_
      intro v hv
      simp only [Set.mem_ofPred_eq] at hv ⊢
      by_cases hv0 : v = 0
      · simp [hv0]
      · have hpos := G.pos x v hv0
        simp only [smul_apply, smul_eq_mul] at hv
        nlinarith
    · have hsmall : c < 1 := lt_of_not_ge hlarge
      let L : TangentSpace I x →L[ℝ] TangentSpace I x :=
        c⁻¹ • (1 : TangentSpace I x →L[ℝ] TangentSpace I x)
      refine ((G.isVonNBounded x).image L).subset ?_
      intro v hv
      simp only [Set.mem_ofPred_eq] at hv
      refine ⟨c • v, ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq]
        simp only [smul_apply, smul_eq_mul] at hv
        have hscale : G.inner x (c • v) (c • v) = c * (c * G.inner x v v) := by
          simp [smul_eq_mul]
        rw [hscale]
        nlinarith
      · calc
          L (c • v) = c⁻¹ • (c • v) := by
            simp [L, smul_smul, mul_comm]
          _ = v := by rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hc), one_smul]
  contMDiff := by
    let _ : ∀ x : M, ContinuousAdd (TangentSpace I x →L[ℝ] ℝ) := fun _ => inferInstance
    simpa only [Pi.smul_apply] using
      (G.contMDiff.const_smul_section (I := I) (F := E →L[ℝ] E →L[ℝ] ℝ)
        (V := fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) (a := c))

@[simp] theorem finiteScaleMetric_inner {n : ℕ∞ω} (c : ℝ) (hc : 0 < c)
    (G : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (x : M) (v w : TangentSpace I x) :
    (finiteScaleMetric c hc G).inner x v w = c * G.inner x v w :=
  rfl

theorem finiteScaleMetric_eq_scaleMetric (c : ℝ) (hc : 0 < c) (g : SmoothRiemannianMetric I M) :
    finiteScaleMetric c hc g = scaleMetric c hc g :=
  rfl

end DifferentialGeometry

end

namespace DifferentialGeometry.Geometry

open _root_.Manifold MeasureTheory
open scoped ENNReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

theorem riemannianEDist_eq_mul_of_enorm_eq_mul [TopologicalSpace M] [ChartedSpace H M]
    (n₁ n₂ : ∀ x : M, ENorm (TangentSpace I x))
    {a : ℝ≥0∞} (ha0 : a ≠ 0) (hatop : a ≠ ⊤)
    (h : ∀ (x : M) (v : TangentSpace I x), @enorm _ (n₂ x) v = a * @enorm _ (n₁ x) v)
    (x y : M) :
    (letI := n₂; riemannianEDist I x y) = a * (letI := n₁; riemannianEDist I x y) := by
  simp only [Manifold.riemannianEDist]
  rw [ENNReal.mul_iInf_of_ne ha0 hatop]
  refine iInf_congr fun γ => ?_
  rw [ENNReal.mul_iInf_of_ne ha0 hatop]
  refine iInf_congr fun _ => ?_
  rw [← lintegral_const_mul' a _ hatop]
  exact lintegral_congr fun t => h _ _

section FiniteScaleRescale

variable [mM : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

theorem isRiemannianManifold_rescale_finiteScaleMetric {n : ℕ∞ω}
    (b : RiemannianBundle (fun x : M => TangentSpace I x))
    (G : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (hGnorm : letI := b
      ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    (hM : letI := b; IsRiemannianManifold I M) {c : ℝ} (hc : 0 < c) :
    letI := mM.rescale c hc
    letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
      ⟨(finiteScaleMetric (c ^ 2) (pow_pos hc 2) G).toRiemannianMetric⟩
    IsRiemannianManifold I M ∧ ∀ (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt ((finiteScaleMetric (c ^ 2) (pow_pos hc 2) G).inner x w w)) := by
  set Gc := finiteScaleMetric (c ^ 2) (pow_pos hc 2) G with hGc
  have hnew : ∀ (x : M) (w : TangentSpace I x),
      (letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨Gc.toRiemannianMetric⟩;
        ‖w‖ₑ) = ENNReal.ofReal (Real.sqrt (Gc.inner x w w)) := by
    intro x w
    let bundle_LFR28R12 : RiemannianBundle (fun x : M => TangentSpace I x) :=
      ⟨Gc.toRiemannianMetric⟩
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  have hscale : ∀ (x : M) (w : TangentSpace I x),
      (letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨Gc.toRiemannianMetric⟩;
        ‖w‖ₑ) = ENNReal.ofReal c * (letI := b; ‖w‖ₑ) := by
    intro x w
    rw [hnew x w, show (letI := b; ‖w‖ₑ) = ENNReal.ofReal (Real.sqrt (G.inner x w w)) from
      hGnorm x w, ← ENNReal.ofReal_mul hc.le]
    congr 1
    change Real.sqrt (c ^ 2 * G.inner x w w) = _
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le]
  have ha0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have key : ∀ x y : M, _ := fun x y =>
    DifferentialGeometry.Geometry.riemannianEDist_eq_mul_of_enorm_eq_mul
    (fun _ => (letI := b; inferInstance))
    (fun _ => (letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨Gc.toRiemannianMetric⟩;
      inferInstance)) ha0 ENNReal.ofReal_ne_top hscale x y
  let D : M → M → ℝ := fun x y => dist x y
  have hold : ∀ x y : M, ENNReal.ofReal (D x y) = (letI := b; riemannianEDist I x y) := by
    intro x y
    rw [← edist_dist]
    exact (letI := b; hM).out x y
  let metric_LFR28R12 := mM.rescale c hc
  let bundle_LFR28R12 : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨Gc.toRiemannianMetric⟩
  refine ⟨⟨fun x y => ?_⟩, hnew⟩
  calc edist x y = ENNReal.ofReal (c * D x y) := by
        rw [edist_dist]
        rfl
    _ = ENNReal.ofReal c * (letI := b; riemannianEDist I x y) := by
        rw [ENNReal.ofReal_mul hc.le, hold]
    _ = riemannianEDist I x y := (key x y).symm

end FiniteScaleRescale
end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

theorem ofReal_mul_lt_curvatureRadius_scaleMetric_iff (c : ℝ) (hc : 0 < c)
    {g : SmoothRiemannianMetric I M} {p : M} {t : ℝ} :
    ENNReal.ofReal (Real.sqrt c * t) < curvatureRadius (scaleMetric c hc g) p ↔
      ENNReal.ofReal t < curvatureRadius g p := by
  rw [curvatureRadius_scaleMetric, ENNReal.ofReal_mul (Real.sqrt_nonneg c)]
  exact ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hc)).ne'
    ENNReal.ofReal_ne_top

theorem curvatureRadius_scaleMetric_eq_ofReal_mul_iff (c : ℝ) (hc : 0 < c)
    {g : SmoothRiemannianMetric I M} {p : M} {t : ℝ} :
    curvatureRadius (scaleMetric c hc g) p = ENNReal.ofReal (Real.sqrt c * t) ↔
      curvatureRadius g p = ENNReal.ofReal t := by
  rw [curvatureRadius_scaleMetric, ENNReal.ofReal_mul (Real.sqrt_nonneg c)]
  exact ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hc)).ne'
    ENNReal.ofReal_ne_top

theorem curvatureDerivativeNorm_scaleMetric_le_iff (c : ℝ) (hc : 0 < c)
    {g : SmoothRiemannianMetric I M} {k : ℕ} {x : M} {B t : ℝ} :
    curvatureDerivativeNorm (scaleMetric c hc g) k x ≤ B * ((Real.sqrt c * t) ^ (k + 2))⁻¹ ↔
      curvatureDerivativeNorm g k x ≤ B * (t ^ (k + 2))⁻¹ := by
  have hpos : 0 < c * Real.sqrt c ^ k := mul_pos hc (pow_pos (Real.sqrt_pos.mpr hc) k)
  have hrhs : B * ((Real.sqrt c * t) ^ (k + 2))⁻¹ = B * (t ^ (k + 2))⁻¹ / (c * Real.sqrt c ^ k) := by
    rw [mul_pow, pow_add, Real.sq_sqrt hc.le]
    field_simp
  rw [curvatureDerivativeNorm_scaleMetric_div, hrhs]
  exact div_le_div_iff_of_pos_right hpos

end DifferentialGeometry.Geometry.Riemannian

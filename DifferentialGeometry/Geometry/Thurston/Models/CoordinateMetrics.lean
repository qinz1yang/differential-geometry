module

public import Mathlib.Tactic.FunProp
public import DifferentialGeometry.Geometry.Thurston.Atlas
public import DifferentialGeometry.Analysis.Multilinear.Alternating.Wedge
public import DifferentialGeometry.Geometry.Metric.Construction.Coframe
public import Mathlib.Topology.Compactness.LocallyCompact
public import DifferentialGeometry.Geometry.Metric.Homogeneous
public import DifferentialGeometry.Geometry.Metric.PullbackCompleteness
public import DifferentialGeometry.Geometry.Thurston.Models

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

abbrev CoordinateMetrics.coord (i : Fin 3) : ModelCoordinates →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 3 => ℝ) i

def coordinateCoframeForm (k : CoordinateModel) (p : ModelCoordinates) :
    Fin 3 → ModelCoordinates →L[ℝ] ℝ :=
  match k with
  | .hyperbolic => ![Real.exp (-p 2) • CoordinateMetrics.coord 0, Real.exp (-p 2) • CoordinateMetrics.coord 1, CoordinateMetrics.coord 2]
  | .hyperbolicProduct => ![Real.exp (-p 1) • CoordinateMetrics.coord 0, CoordinateMetrics.coord 1, CoordinateMetrics.coord 2]
  | .universalSL2 => ![Real.exp (-p 1) • CoordinateMetrics.coord 0, CoordinateMetrics.coord 1,
      CoordinateMetrics.coord 2 + Real.exp (-p 1) • CoordinateMetrics.coord 0]
  | .nil => ![CoordinateMetrics.coord 0, CoordinateMetrics.coord 1, CoordinateMetrics.coord 2 - p 0 • CoordinateMetrics.coord 1]
  | .sol => ![Real.exp (p 2) • CoordinateMetrics.coord 0, Real.exp (-p 2) • CoordinateMetrics.coord 1, CoordinateMetrics.coord 2]

@[simp] theorem coordinateCoframeForm_apply (k : CoordinateModel)
    (p v : ModelCoordinates) (i : Fin 3) :
    coordinateCoframeForm k p i v = coordinateCoframe k p v i := by
  cases k <;> fin_cases i <;> simp [coordinateCoframeForm, coordinateCoframe, CoordinateMetrics.coord]

theorem coordinateCoframeForm_contDiff (k : CoordinateModel) (i : Fin 3) :
    ContDiff ℝ ∞ (fun p : ModelCoordinates => coordinateCoframeForm k p i) := by
  have hc (j : Fin 3) : ContDiff ℝ ∞ (fun p : ModelCoordinates => p j) :=
    (CoordinateMetrics.coord j).contDiff
  cases k <;> fin_cases i <;> dsimp [coordinateCoframeForm] <;> fun_prop

def coordinateBilinear (k : CoordinateModel) (p : ModelCoordinates) :
    ModelCoordinates →L[ℝ] ModelCoordinates →L[ℝ] ℝ :=
  ∑ i : Fin 3, (coordinateCoframeForm k p i).smulRight (coordinateCoframeForm k p i)

@[simp] theorem coordinateBilinear_apply (k : CoordinateModel)
    (p v w : ModelCoordinates) :
    coordinateBilinear k p v w = coordinateInner k p v w := by
  simp [coordinateBilinear, coordinateInner,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]

theorem coordinateBilinear_contDiff (k : CoordinateModel) :
    ContDiff ℝ ∞ (coordinateBilinear k) := by
  apply ContDiff.sum
  intro i _
  exact (((ContinuousLinearMap.smulRightL ℝ ModelCoordinates
    (ModelCoordinates →L[ℝ] ℝ)).contDiff.comp
      (coordinateCoframeForm_contDiff k i)).clm_apply
        (coordinateCoframeForm_contDiff k i))

theorem coordinateCoframeForm_coeff_contMDiffOn (k : CoordinateModel) :
    ∀ (x₀ : ModelCoordinates) (m : Fin (Module.finrank ℝ ModelCoordinates)) (i : Fin 3),
      ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞
        (fun x => coordinateCoframeForm k x i
          (DifferentialGeometry.Geometry.frameVec (I := 𝓡 3) x₀ m x))
        (trivializationAt ModelCoordinates (TangentSpace (𝓡 3)) x₀).baseSet := by
  intro x₀ m i
  have hcf : ContMDiff (𝓡 3) 𝓘(ℝ, ModelCoordinates →L[ℝ] ℝ) ∞
      (fun p => coordinateCoframeForm k p i) :=
    (coordinateCoframeForm_contDiff k i).contMDiff
  have h : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun p => coordinateCoframeForm k p i (Module.finBasis ℝ ModelCoordinates m)) :=
    hcf.clm_apply contMDiff_const
  have hframe (x : ModelCoordinates) :
      DifferentialGeometry.Geometry.frameVec (I := 𝓡 3) x₀ m x =
        Module.finBasis ℝ ModelCoordinates m := by
    simp only [DifferentialGeometry.Geometry.frameVec, DifferentialGeometry.Geometry.mdlBasis]
    rw [TangentBundle.symmL_model_space]
    change (1 : ModelCoordinates →L[ℝ] ModelCoordinates)
      (Module.finBasis ℝ ModelCoordinates m) = Module.finBasis ℝ ModelCoordinates m
    rw [one_apply_eq_self]
  refine h.contMDiffOn.congr ?_
  intro x _
  rw [hframe x]

theorem coordinateCoframeForm_pos (k : CoordinateModel) :
    ∀ (x : ModelCoordinates) (v : TangentSpace (𝓡 3) x), v ≠ 0 →
      0 < ∑ i : Fin 3, (coordinateCoframeForm k x i v) ^ 2 := by
  intro x v hv
  let v' : ModelCoordinates := v
  have hv' : v' ≠ 0 := hv
  have h := coordinateInner_pos k x v' hv'
  rw [show (∑ i : Fin 3, (coordinateCoframeForm k x i v) ^ 2) =
      ∑ i : Fin 3, coordinateCoframe k x v' i * coordinateCoframe k x v' i by
    apply Finset.sum_congr rfl
    intro i _
    change (coordinateCoframeForm k x i v') ^ 2 =
      coordinateCoframe k x v' i * coordinateCoframe k x v' i
    rw [coordinateCoframeForm_apply, pow_two]]
  simpa only [coordinateInner] using h

def coordinateTangentCoframe (k : CoordinateModel) (p : ModelCoordinates) (i : Fin 3) :
    TangentSpace (𝓡 3) p →L[ℝ] ℝ :=
  coordinateCoframeForm k p i

theorem coordinateTangentCoframe_coeff_contMDiffOn (k : CoordinateModel) :
    ∀ (x₀ : ModelCoordinates) (m : Fin (Module.finrank ℝ ModelCoordinates)) (i : Fin 3),
      ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞
        (fun x => coordinateTangentCoframe k x i
          (DifferentialGeometry.Geometry.frameVec (I := 𝓡 3) x₀ m x))
        (trivializationAt ModelCoordinates (TangentSpace (𝓡 3)) x₀).baseSet := by
  intro x₀ m i
  have h := coordinateCoframeForm_coeff_contMDiffOn k x₀ m i
  refine h.congr ?_
  intro x _
  rfl

theorem coordinateTangentCoframe_pos (k : CoordinateModel) :
    ∀ (x : ModelCoordinates) (v : TangentSpace (𝓡 3) x), v ≠ 0 →
      0 < ∑ i : Fin 3, (coordinateTangentCoframe k x i v) ^ 2 := by
  intro x v hv
  have h := coordinateCoframeForm_pos k x v hv
  calc
    0 < ∑ i : Fin 3, (coordinateTangentCoframe k x i v) ^ 2 := h
    _ = ∑ i : Fin 3, (coordinateCoframeForm k x i v) ^ 2 := rfl

set_option backward.isDefEq.respectTransparency false in

def coordinateModelMetric (k : CoordinateModel) :
    DifferentialGeometry.SmoothRiemannianMetric (𝓡 3) ModelCoordinates :=
  DifferentialGeometry.SmoothRiemannianMetric.ofTrivializedCoframe
    (coordinateTangentCoframe k)
    (coordinateTangentCoframe_coeff_contMDiffOn k) (coordinateTangentCoframe_pos k)

private theorem coordinateModelMetric_eq (k : CoordinateModel) :
    coordinateModelMetric k = DifferentialGeometry.SmoothRiemannianMetric.ofTrivializedCoframe
      (coordinateTangentCoframe k)
      (coordinateTangentCoframe_coeff_contMDiffOn k) (coordinateTangentCoframe_pos k) := rfl

@[simp] theorem coordinateModelMetric_inner (k : CoordinateModel)
    (p v w : ModelCoordinates) :
    (coordinateModelMetric k).inner p v w = coordinateInner k p v w := by
  rw [coordinateModelMetric_eq]
  calc
    (DifferentialGeometry.SmoothRiemannianMetric.ofTrivializedCoframe
      (coordinateTangentCoframe k)
      (coordinateTangentCoframe_coeff_contMDiffOn k)
      (coordinateTangentCoframe_pos k)).inner p v w =
        ∑ i : Fin 3, coordinateTangentCoframe k p i v *
          coordinateTangentCoframe k p i w :=
      DifferentialGeometry.SmoothRiemannianMetric.ofTrivializedCoframe_inner
        (coordinateTangentCoframe k)
        (coordinateTangentCoframe_coeff_contMDiffOn k)
        (coordinateTangentCoframe_pos k) p v w
    _ = coordinateBilinear k p v w := by
      change (∑ i : Fin 3, coordinateCoframeForm k p i v *
        coordinateCoframeForm k p i w) = coordinateBilinear k p v w
      simp [coordinateBilinear, coordinateCoframeForm_apply]
    _ = coordinateInner k p v w := coordinateBilinear_apply k p v w

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
theorem coordinateModelAtlas_iff_actualModelAtlas
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (k : CoordinateModel) :
    CoordinateModelAtlas g k ↔ ModelAtlas g (coordinateModelMetric k) :=
  coordinateModelAtlas_iff_modelAtlas g k (coordinateModelMetric k)
    (coordinateModelMetric_inner k)

theorem coordinateModelMetric_atlas (k : CoordinateModel) :
    CoordinateModelAtlas (coordinateModelMetric k) k :=
  (coordinateModelAtlas_iff_actualModelAtlas _ _).mpr (ModelAtlas.refl _)

end DifferentialGeometry.Geometry

section CoordinateHomogeneity

open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

def coordinateShiftLinear (k : CoordinateModel) (a b : ModelCoordinates) :
    ModelCoordinates →L[ℝ] ModelCoordinates :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (match k with
      | .hyperbolic => ![Real.exp (b 2 - a 2) • CoordinateMetrics.coord 0,
          Real.exp (b 2 - a 2) • CoordinateMetrics.coord 1, CoordinateMetrics.coord 2]
      | .hyperbolicProduct | .universalSL2 =>
          ![Real.exp (b 1 - a 1) • CoordinateMetrics.coord 0, CoordinateMetrics.coord 1, CoordinateMetrics.coord 2]
      | .nil => ![CoordinateMetrics.coord 0, CoordinateMetrics.coord 1, CoordinateMetrics.coord 2 + (b 0 - a 0) • CoordinateMetrics.coord 1]
      | .sol => ![Real.exp (a 2 - b 2) • CoordinateMetrics.coord 0,
          Real.exp (b 2 - a 2) • CoordinateMetrics.coord 1, CoordinateMetrics.coord 2]))

theorem coordinateShiftLinear_inverse (k : CoordinateModel)
    (a b v : ModelCoordinates) :
    coordinateShiftLinear k b a (coordinateShiftLinear k a b v) = v := by
  cases k <;> ext i <;> fin_cases i <;>
    simp [coordinateShiftLinear, CoordinateMetrics.coord, Real.exp_sub] <;> field_simp
  all_goals ring

def coordinateShift (k : CoordinateModel) (a b x : ModelCoordinates) : ModelCoordinates :=
  b + coordinateShiftLinear k a b (x - a)

@[simp] theorem coordinateShift_self (k : CoordinateModel) (a b : ModelCoordinates) :
    coordinateShift k a b a = b := by simp [coordinateShift]

theorem coordinateShift_inverse (k : CoordinateModel) (a b x : ModelCoordinates) :
    coordinateShift k b a (coordinateShift k a b x) = x := by
  simp only [coordinateShift, add_sub_cancel_left, coordinateShiftLinear_inverse,
    add_sub_cancel]

theorem coordinateShift_contDiff (k : CoordinateModel) (a b : ModelCoordinates) :
    ContDiff ℝ ∞ (coordinateShift k a b) :=
  contDiff_const.add ((coordinateShiftLinear k a b).contDiff.comp
    (contDiff_id.sub contDiff_const))

theorem coordinateShift_hasFDerivAt (k : CoordinateModel) (a b x : ModelCoordinates) :
    HasFDerivAt (coordinateShift k a b) (coordinateShiftLinear k a b) x := by
  convert! ((coordinateShiftLinear k a b).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const a)).const_add b using 1

def coordinateShiftDiffeomorph (k : CoordinateModel) (a b : ModelCoordinates) :
    ModelCoordinates ≃ₘ⟮𝓡 3, 𝓡 3⟯ ModelCoordinates where
  toFun := coordinateShift k a b
  invFun := coordinateShift k b a
  left_inv := coordinateShift_inverse k a b
  right_inv := coordinateShift_inverse k b a
  contMDiff_toFun := (coordinateShift_contDiff k a b).contMDiff
  contMDiff_invFun := (coordinateShift_contDiff k b a).contMDiff

theorem coordinateShift_preserves_coframe (k : CoordinateModel)
    (a b x v : ModelCoordinates) :
    coordinateCoframe k (coordinateShift k a b x) (coordinateShiftLinear k a b v) =
      coordinateCoframe k x v := by
  cases k <;> ext i <;> fin_cases i <;>
    simp [coordinateCoframe, coordinateShift, coordinateShiftLinear, CoordinateMetrics.coord,
      Real.exp_sub, Real.exp_add, Real.exp_neg] <;> field_simp
  all_goals ring

theorem coordinateShift_preserves_inner (k : CoordinateModel)
    (a b x v w : ModelCoordinates) :
    coordinateInner k (coordinateShift k a b x)
      (coordinateShiftLinear k a b v) (coordinateShiftLinear k a b w) =
        coordinateInner k x v w := by
  simp only [coordinateInner, coordinateShift_preserves_coframe]

theorem coordinateModelMetric_homogeneous (k : CoordinateModel) :
    HomogeneousMetric (coordinateModelMetric k) := by
  intro a b
  refine ⟨coordinateShiftDiffeomorph k a b, coordinateShift_self k a b, ?_⟩
  intro x v w
  change (coordinateModelMetric k).inner (coordinateShift k a b x)
    (mfderiv (𝓡 3) (𝓡 3) (coordinateShift k a b) x v)
    (mfderiv (𝓡 3) (𝓡 3) (coordinateShift k a b) x w) = _
  rw [mfderiv_eq_fderiv, (coordinateShift_hasFDerivAt k a b x).fderiv]
  change (coordinateModelMetric k).inner (coordinateShift k a b x)
    (coordinateShiftLinear k a b v) (coordinateShiftLinear k a b w) =
      (coordinateModelMetric k).inner x v w
  exact (coordinateModelMetric_inner k _ _ _).trans
    ((coordinateShift_preserves_inner k a b x v w).trans
      (coordinateModelMetric_inner k x v w).symm)

theorem coordinateModelMetric_locallyHomogeneous (k : CoordinateModel) :
    LocallyHomogeneousMetric (coordinateModelMetric k) :=
  (coordinateModelMetric_homogeneous k).locallyHomogeneous

end DifferentialGeometry.Geometry

end CoordinateHomogeneity

section HomogeneousCompleteness

open Bundle Manifold DifferentialGeometry Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [LocallyCompactSpace M]
  [Nonempty M]

theorem coordinateModelMetric_complete (k : CoordinateModel) :
    RiemannianMetricComplete (coordinateModelMetric k) :=
  homogeneousMetric_complete _ (coordinateModelMetric_homogeneous k)

theorem coordinateModels_have_complete_atlases (k : CoordinateModel) :
    CompleteModelAtlas (coordinateModelMetric k) (coordinateModelMetric k) :=
  ⟨homogeneousMetric_complete _ (coordinateModelMetric_homogeneous k), ModelAtlas.refl _⟩

def CoordinateModel.thurstonModel : CoordinateModel → ThurstonModel
  | .hyperbolic => .hyperbolic
  | .hyperbolicProduct => .hyperbolicProduct
  | .universalSL2 => .universalSL2
  | .nil => .nil
  | .sol => .sol

theorem coordinateModelMetric_hasThurstonAtlas (k : CoordinateModel) :
    HasThurstonAtlas (coordinateModelMetric k) k.thurstonModel := by
  cases k <;> exact coordinateModelMetric_atlas _

def coordinateGeometricStructure (k : CoordinateModel) (hk : k ≠ .hyperbolic) :
    GeometricStructure (𝓡 3) ModelCoordinates where
  model := k.thurstonModel
  metric := coordinateModelMetric k
  complete := homogeneousMetric_complete _ (coordinateModelMetric_homogeneous k)
  atlas := coordinateModelMetric_hasThurstonAtlas k
  hyperbolic_finite_volume := by cases k <;> simp_all [CoordinateModel.thurstonModel]

end DifferentialGeometry.Geometry

end HomogeneousCompleteness

section HyperbolicProduct

open scoped ContDiff

namespace DifferentialGeometry.Geometry

theorem coordinateInner_hyp_self (p v : ModelCoordinates) :
    coordinateInner .hyperbolicProduct p v v =
      ((Real.exp (p 1))⁻¹ * v 0) ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  simp only [coordinateInner, coordinateCoframe, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.exp_neg]
  ring

theorem norm_le_mul_sqrt_coordinateInner_of_exp_le {Y : ℝ} (hY : 0 ≤ Y) {p : ModelCoordinates}
    (h : Real.exp (p 1) ≤ Y)
    (v : ModelCoordinates) :
    ‖v‖ ≤ (Y + 1) * Real.sqrt (coordinateInner .hyperbolicProduct p v v) := by
  have he := Real.exp_pos (p 1)
  have hQ : 0 ≤ coordinateInner .hyperbolicProduct p v v := by
    rw [coordinateInner_hyp_self]
    positivity
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Y + 1), ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  rw [coordinateInner_hyp_self]
  have h0 : v 0 = Real.exp (p 1) * ((Real.exp (p 1))⁻¹ * v 0) := by field_simp
  have h1 : v 0 ^ 2 ≤ (Y + 1) ^ 2 * ((Real.exp (p 1))⁻¹ * v 0) ^ 2 := by
    rw [h0, mul_pow]
    have : Real.exp (p 1) ^ 2 ≤ (Y + 1) ^ 2 := by nlinarith
    have hh : (Real.exp (p 1))⁻¹ * (Real.exp (p 1) * ((Real.exp (p 1))⁻¹ * v 0)) =
        (Real.exp (p 1))⁻¹ * v 0 := by field_simp
    rw [hh]
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have h2 : (1 : ℝ) ≤ (Y + 1) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]

end DifferentialGeometry.Geometry

end HyperbolicProduct

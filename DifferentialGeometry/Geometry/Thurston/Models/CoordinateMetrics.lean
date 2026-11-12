module

public import Mathlib.Tactic.FunProp
public import DifferentialGeometry.Geometry.Thurston.Atlas
public import DifferentialGeometry.Analysis.Multilinear.Alternating.Wedge
public import DifferentialGeometry.Geometry.Metric.Construction.Coframe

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

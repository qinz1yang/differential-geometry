module

public import DifferentialGeometry.Geometry.Curvature.Sphere.ConstCurvature
public import DifferentialGeometry.Geometry.Metric.Cylinder.CylinderAxialNormalization
public import DifferentialGeometry.Geometry.Metric.Cylinder.CylinderDeckRecentering
public import DifferentialGeometry.Analysis.Integration.MulLogMinimum
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropyBasic
public import DifferentialGeometry.Geometry.Neck.ModelWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.Parabolic
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropy
public import DifferentialGeometry.Geometry.Metric.Product.ScalarCurvature

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Cylinder
open DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff BigOperators

local notation "SphereAmbient" => EuclideanSpace ℝ (Fin 3)
local notation "SphereTwo" => Metric.sphere (0 : SphereAmbient) 1
local notation "Cylinder" => SphereTwo × ℝ
local notation "CylinderI" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
local notation "sphereMetric" => roundMetric (E := SphereAmbient) (n := 2)

section Marking

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

theorem cylinder_parameter_eq_one_of_scalar_base_one
    (g : SmoothRiemannianMetric I M) (T : ℝ) (hT : 0 < T)
    (d : Cylinder ≃ₘ⟮CylinderI, I⟯ M)
    (hproduct : ∀ (x : SphereTwo) (s : ℝ)
      (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
      g.inner (d (x, s)) (mfderiv CylinderI I d (x, s) (v, a))
        (mfderiv CylinderI I d (x, s) (w, b)) =
          (2 * T) * (sphereMetric).inner x v w + a * b)
    (p : M) (hscalar : metricScalarAt (I := I) g p = 1) : T = 1 := by
  let gP := Diffeomorph.pullbackMetricCross g d
  have hinner : ∀ (x : SphereTwo) (s : ℝ)
      (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
      gP.inner (x, s) (v, a) (w, b) =
        (2 * T) * (sphereMetric).inner x v w + a * b := by
    intro x s v w a b
    exact (Diffeomorph.pullbackMetricCross_inner g d (x, s) (v, a) (w, b)).trans
      (hproduct x s v w a b)
  have hvalue := metricScalarAt_roundCylinder_of_inner_eq gP (2 * T)
    (by positivity) hinner (d.symm p)
  have hpull := metricScalar_cross g d (d.symm p)
  rw [d.apply_symm_apply, hscalar] at hpull
  have heq : (1 : ℝ) = 2 / (2 * T) := hpull.symm.trans hvalue
  have h := (eq_div_iff (by positivity : (2 * T) ≠ 0)).mp heq
  linarith

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] in
private theorem scalarCylinderTranslation_inner
    (g : SmoothRiemannianMetric I M) (d : Cylinder ≃ₘ⟮CylinderI, I⟯ M)
    (c : ℝ) (x : SphereTwo) (s : ℝ)
    (v w : TangentSpace (𝓡 2) x) (a b : ℝ) :
    g.inner (((Metric.Cylinder.cylinderLineTranslation c).trans d) (x, s))
      (mfderiv CylinderI I ((Metric.Cylinder.cylinderLineTranslation c).trans d) (x, s) (v, a))
      (mfderiv CylinderI I ((Metric.Cylinder.cylinderLineTranslation c).trans d) (x, s) (w, b)) =
        g.inner (d (x, s + c)) (mfderiv CylinderI I d (x, s + c) (v, a))
          (mfderiv CylinderI I d (x, s + c) (w, b)) := by
  have hderiv (u : TangentSpace (𝓡 2) x) (r : ℝ) :
      mfderiv CylinderI I ((Metric.Cylinder.cylinderLineTranslation c).trans d) (x, s) (u, r) =
        mfderiv CylinderI I d (x, s + c) (u, r) := by
    change mfderiv CylinderI I
      ((d : Cylinder → M) ∘ Metric.Cylinder.cylinderLineTranslation c) (x, s) (u, r) = _
    have h := mfderiv_comp_apply (x, s)
      (d.mdifferentiable (by decide) (Metric.Cylinder.cylinderLineTranslation c (x, s)))
      ((Metric.Cylinder.cylinderLineTranslation c).mdifferentiable (by decide) (x, s)) (u, r)
    rw [Metric.Cylinder.mfderiv_cylinderLineTranslation, Metric.Cylinder.cylinderLineTranslation_apply] at h
    exact h
  exact congrArg₂ (fun V W => g.inner (d (x, s + c)) V W) (hderiv v a) (hderiv w b)

theorem exists_marked_normalized_cylinder
    (g : ℝ → SmoothRiemannianMetric I M) (T : ℝ) (hT : 0 < T)
    (d : Cylinder ≃ₘ⟮CylinderI, I⟯ M)
    (hproduct : ∀ t : ℝ, t ≤ 0 → ∀ (x : SphereTwo) (s : ℝ)
      (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
      (g t).inner (d (x, s)) (mfderiv CylinderI I d (x, s) (v, a))
        (mfderiv CylinderI I d (x, s) (w, b)) =
          (2 * (T - t)) * (sphereMetric).inner x v w + a * b)
    (p : M) (hscalar : metricScalarAt (I := I) (g 0) p = 1) :
    ∃ (yStar : SphereTwo) (e : Cylinder ≃ₘ⟮CylinderI, I⟯ M),
      e (yStar, 0) = p ∧
      Diffeomorph.pullbackMetricCross (g 0) e = Metric.Cylinder.doubleSphereCylinderMetric ∧
      ∀ t : ℝ, t ≤ 0 → ∀ (x : SphereTwo) (s : ℝ)
        (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
        (g t).inner (e (x, s)) (mfderiv CylinderI I e (x, s) (v, a))
          (mfderiv CylinderI I e (x, s) (w, b)) =
            (2 * (1 - t)) * (sphereMetric).inner x v w + a * b := by
  have hT1 := cylinder_parameter_eq_one_of_scalar_base_one (g 0) T hT d
    (by simpa only [sub_zero] using hproduct 0 le_rfl) p hscalar
  subst T
  let q := d.symm p
  let e := (Metric.Cylinder.cylinderLineTranslation q.2).trans d
  have hmarked : e (q.1, 0) = p := by
    change d (q.1, (0 : ℝ) + q.2) = p
    rw [zero_add]
    exact d.apply_symm_apply p
  have hmetric : ∀ t : ℝ, t ≤ 0 → ∀ (x : SphereTwo) (s : ℝ)
      (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
      (g t).inner (e (x, s)) (mfderiv CylinderI I e (x, s) (v, a))
        (mfderiv CylinderI I e (x, s) (w, b)) =
          (2 * (1 - t)) * (sphereMetric).inner x v w + a * b := by
    intro t ht x s v w a b
    exact (scalarCylinderTranslation_inner (g t) d q.2 x s v w a b).trans
      (hproduct t ht x (s + q.2) v w a b)
  refine ⟨q.1, e, hmarked, ?_, hmetric⟩
  apply SmoothRiemannianMetric.ext_inner
  intro z V W
  rcases z with ⟨x, s⟩
  rcases V with ⟨v, a⟩
  rcases W with ⟨w, b⟩
  have hpull := Diffeomorph.pullbackMetricCross_inner (g 0) e (x, s) (v, a) (w, b)
  have hzero := hmetric 0 le_rfl x s v w a b
  have hmodel := DifferentialGeometry.Geometry.Metric.Cylinder.doubleSphereCylinderMetric_inner x s v w a b
  exact hpull.trans (hzero.trans (by simpa only [sub_zero, mul_one] using hmodel.symm))

end Marking

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

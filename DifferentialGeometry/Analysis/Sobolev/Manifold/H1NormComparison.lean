import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletForms
import DifferentialGeometry.Analysis.Integration.MeasureComparison
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.Basic
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import DifferentialGeometry.Geometry.Operator.WithBoundary.GradientContinuity

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Dirichlet

open DifferentialGeometry.Analysis.Laplacian.WithBoundary
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Operator.WithBoundary
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] [CompactSpace M] in
private theorem dirichletEnergyDensity_eq_normSq
    {q : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M}
    (h : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    (u : SmoothScalarDirichlet q) (x : M) :
    h.inner x
        (gradFun (I := modelWithCornersEuclideanHalfSpace n) h u.toFun x)
        (gradFun (I := modelWithCornersEuclideanHalfSpace n) h u.toFun x) =
      DifferentialGeometry.Tensor0SBundle.normSq0S
        (I := modelWithCornersEuclideanHalfSpace n) h x 1
        (differential1FormFun (I := modelWithCornersEuclideanHalfSpace n) u.toFun x) := by
  rw [DifferentialGeometry.Tensor0SBundle.normSq0S_eq_inner]
  exact (inner0S_differential1FormFun_pair_eq_grad_inner
      (I := modelWithCornersEuclideanHalfSpace n) h u.toFun u.toFun x).symm

omit [T2Space M] [CompactSpace M] in
private theorem dirichletEnergyDensity_continuous
    {q : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M}
    (h : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    (u : SmoothScalarDirichlet q) :
    Continuous (fun x : M => h.inner x
      (gradFun (I := modelWithCornersEuclideanHalfSpace n) h u.toFun x)
      (gradFun (I := modelWithCornersEuclideanHalfSpace n) h u.toFun x)) :=
  continuous_g_inner_gradFun_gradFun h u.smooth u.smooth

private theorem dirichletEnergyDensity_integrable
    {q : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M}
    (h k : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    (u : SmoothScalarDirichlet q) :
    Integrable (fun x : M => h.inner x
      (gradFun (I := modelWithCornersEuclideanHalfSpace n) h u.toFun x)
      (gradFun (I := modelWithCornersEuclideanHalfSpace n) h u.toFun x))
      (riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) k) := by
  let _ : IsFiniteMeasure
      (riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) k) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := modelWithCornersEuclideanHalfSpace n) (M := M) k
  exact (dirichletEnergyDensity_continuous h u).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem dirichletEnergy_self_le_aux
    {q : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M}
    (h : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    {Cg : ℝ} (hCg : 1 ≤ Cg)
    (hequiv : ∀ x : M, ∀ v : TangentSpace (modelWithCornersEuclideanHalfSpace n) x,
      Cg⁻¹ * q.inner x v v ≤ h.inner x v v ∧
        h.inner x v v ≤ Cg * q.inner x v v)
    (Cv : ℝ≥0∞) (_hCv0 : Cv ≠ 0) (hCvtop : Cv ≠ ⊤)
    (hvol : riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) q ≤
      Cv • riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) h)
    (u : SmoothScalarDirichlet q) :
    dirichletEnergy q u u ≤
      Cv.toReal * Cg * dirichletEnergy h u u := by
  have hpoint : ∀ x : M,
      q.inner x
          (gradFun (I := modelWithCornersEuclideanHalfSpace n) q u.toFun x)
          (gradFun (I := modelWithCornersEuclideanHalfSpace n) q u.toFun x) ≤
        Cg * h.inner x
          (gradFun (I := modelWithCornersEuclideanHalfSpace n) h u.toFun x)
          (gradFun (I := modelWithCornersEuclideanHalfSpace n) h u.toFun x) := by
    intro x
    have hsymm := DifferentialGeometry.Tensor0SBundle.metric_equiv_symm
      (I := modelWithCornersEuclideanHalfSpace n) q h x hCg (hequiv x)
    have hnorm := DifferentialGeometry.Tensor0SBundle.normSq0S_upper_le_of_equiv
      (I := modelWithCornersEuclideanHalfSpace n) h q x 1 hCg hsymm
      (differential1FormFun (I := modelWithCornersEuclideanHalfSpace n) u.toFun x)
    rw [pow_one] at hnorm
    simpa only [dirichletEnergyDensity_eq_normSq] using hnorm
  have hqint := dirichletEnergyDensity_integrable q q u
  have hhqint := (dirichletEnergyDensity_integrable h q u).const_mul Cg
  have hhint := (dirichletEnergyDensity_integrable h h u).const_mul Cg
  unfold dirichletEnergy
  calc
    ∫ x, q.inner x
          (gradFun (I := modelWithCornersEuclideanHalfSpace n) q u.toFun x)
          (gradFun (I := modelWithCornersEuclideanHalfSpace n) q u.toFun x)
        ∂(riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) q) ≤
        ∫ x, Cg * h.inner x
          (gradFun (I := modelWithCornersEuclideanHalfSpace n) h u.toFun x)
          (gradFun (I := modelWithCornersEuclideanHalfSpace n) h u.toFun x)
        ∂(riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) q) :=
      integral_mono hqint hhqint hpoint
    _ ≤ Cv.toReal * ∫ x, Cg * h.inner x
          (gradFun (I := modelWithCornersEuclideanHalfSpace n) h u.toFun x)
          (gradFun (I := modelWithCornersEuclideanHalfSpace n) h u.toFun x)
        ∂(riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) h) :=
      MeasureTheory.integral_le_toReal_mul_integral_of_measure_le_smul hCvtop hvol
        (Filter.Eventually.of_forall (fun x => mul_nonneg (le_trans zero_le_one hCg) (by
          by_cases hv : gradFun (I := modelWithCornersEuclideanHalfSpace n) h u.toFun x = 0
          · rw [hv]
            simp
          · exact (h.pos x _ hv).le))) hhint
    _ = Cv.toReal * Cg * ∫ x, h.inner x
          (gradFun (I := modelWithCornersEuclideanHalfSpace n) h u.toFun x)
          (gradFun (I := modelWithCornersEuclideanHalfSpace n) h u.toFun x)
        ∂(riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) h) := by
      rw [integral_const_mul]
      ring

private def rebaseSmoothScalarDirichlet
    {q : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M}
    (h : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    (u : SmoothScalarDirichlet q) : SmoothScalarDirichlet h where
  toFun := u.toFun
  smooth := u.smooth
  interior_support := u.interior_support

omit [T2Space M] [CompactSpace M] in
@[simp] private lemma rebaseSmoothScalarDirichlet_toFun
    {q : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M}
    (h : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    (u : SmoothScalarDirichlet q) :
    (rebaseSmoothScalarDirichlet h u).toFun = u.toFun := rfl

private theorem norm_rebaseSmoothScalarDirichlet_le_aux
    {q : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M}
    (h : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    {Cg : ℝ} (hCg : 1 ≤ Cg)
    (hequiv : ∀ x : M, ∀ v : TangentSpace (modelWithCornersEuclideanHalfSpace n) x,
      Cg⁻¹ * q.inner x v v ≤ h.inner x v v ∧
        h.inner x v v ≤ Cg * q.inner x v v)
    (Cv : ℝ≥0∞) (hCv0 : Cv ≠ 0) (hCvtop : Cv ≠ ⊤)
    (hvol : riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) h ≤
      Cv • riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) q)
    (u : SmoothScalarDirichlet q) :
    ‖rebaseSmoothScalarDirichlet h u‖ ≤
      Real.sqrt (Cv.toReal * Cg) * ‖u‖ := by
  let uh := rebaseSmoothScalarDirichlet h u
  have hmass : dirichletMass h u u ≤ Cv.toReal * dirichletMass q u u := by
    exact MeasureTheory.integral_le_toReal_mul_integral_of_measure_le_smul
      hCvtop hvol (Filter.Eventually.of_forall (fun x => mul_self_nonneg (u.toFun x)))
      (dirichletMass_integrable q u u)
  have hsymm : ∀ x : M, ∀ v : TangentSpace (modelWithCornersEuclideanHalfSpace n) x,
      Cg⁻¹ * h.inner x v v ≤ q.inner x v v ∧
        q.inner x v v ≤ Cg * h.inner x v v := by
    intro x
    exact DifferentialGeometry.Tensor0SBundle.metric_equiv_symm
      (I := modelWithCornersEuclideanHalfSpace n) q h x hCg (hequiv x)
  have henergy := dirichletEnergy_self_le_aux
    (q := h) q hCg hsymm Cv hCv0 hCvtop hvol uh
  have hmass' : dirichletMass h uh uh ≤ Cv.toReal * dirichletMass q u u := by
    simpa only [uh, rebaseSmoothScalarDirichlet, dirichletMass] using hmass
  have henergy' : dirichletEnergy h uh uh ≤
      Cv.toReal * Cg * dirichletEnergy q u u := by
    simpa only [uh, rebaseSmoothScalarDirichlet, dirichletEnergy] using henergy
  have hhdecomp : ‖uh‖ ^ 2 = dirichletMass h uh uh + dirichletEnergy h uh uh := by
    rw [uh.norm_sq_eq_inner_self]
    rfl
  have hqdecomp : ‖u‖ ^ 2 = dirichletMass q u u + dirichletEnergy q u u := by
    rw [u.norm_sq_eq_inner_self]
    rfl
  have hA : 0 ≤ Cv.toReal * Cg :=
    mul_nonneg ENNReal.toReal_nonneg (le_trans zero_le_one hCg)
  have hsq : ‖uh‖ ^ 2 ≤ Cv.toReal * Cg * ‖u‖ ^ 2 := by
    calc
      ‖uh‖ ^ 2 = dirichletMass h uh uh + dirichletEnergy h uh uh := hhdecomp
      _ ≤ Cv.toReal * dirichletMass q u u +
          Cv.toReal * Cg * dirichletEnergy q u u := add_le_add hmass' henergy'
      _ ≤ Cv.toReal * Cg *
          (dirichletMass q u u + dirichletEnergy q u u) := by
        have hmass0 := dirichletMass_self_nonneg q u
        have hmassle : dirichletMass q u u ≤ Cg * dirichletMass q u u := by
          calc
            dirichletMass q u u = 1 * dirichletMass q u u := by ring
            _ ≤ Cg * dirichletMass q u u :=
              mul_le_mul_of_nonneg_right hCg hmass0
        calc
          Cv.toReal * dirichletMass q u u +
              Cv.toReal * Cg * dirichletEnergy q u u ≤
            Cv.toReal * (Cg * dirichletMass q u u) +
              Cv.toReal * Cg * dirichletEnergy q u u :=
            add_le_add
              (mul_le_mul_of_nonneg_left hmassle ENNReal.toReal_nonneg) le_rfl
          _ = Cv.toReal * Cg *
              (dirichletMass q u u + dirichletEnergy q u u) := by ring
      _ = Cv.toReal * Cg * ‖u‖ ^ 2 := by rw [hqdecomp]
  have hrhs : 0 ≤ Real.sqrt (Cv.toReal * Cg) * ‖u‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  apply (abs_le_of_sq_le_sq' ?_ hrhs).2
  calc
    ‖uh‖ ^ 2 ≤ Cv.toReal * Cg * ‖u‖ ^ 2 := hsq
    _ = (Real.sqrt (Cv.toReal * Cg) * ‖u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hA]

end Dirichlet
end Parabolic

namespace Sobolev

open DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Analysis.Laplacian.WithBoundary
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Integral.Measure

theorem dirichletEnergy_self_le_of_metric_equiv_and_volume_le
    {n : ℕ} [NeZero n]
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
    [T2Space M] [CompactSpace M]
    {q h : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M}
    {Cg : ℝ} (hCg : 1 ≤ Cg)
    (hequiv : ∀ x : M, ∀ v : TangentSpace (modelWithCornersEuclideanHalfSpace n) x,
      Cg⁻¹ * q.inner x v v ≤ h.inner x v v ∧
        h.inner x v v ≤ Cg * q.inner x v v)
    (Cv : ℝ≥0∞) (hCv0 : Cv ≠ 0) (hCvtop : Cv ≠ ⊤)
    (hvol : riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) q ≤
      Cv • riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) h)
    (u : SmoothScalarDirichlet q) :
    dirichletEnergy q u u ≤
      Cv.toReal * Cg * dirichletEnergy h u u :=
  DifferentialGeometry.Analysis.Parabolic.Dirichlet.dirichletEnergy_self_le_aux
    h hCg hequiv Cv hCv0 hCvtop hvol u

theorem norm_h1_le_of_metric_equiv_and_volume_le
    {n : ℕ} [NeZero n]
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
    [T2Space M] [CompactSpace M]
    {q h : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M}
    {Cg : ℝ} (hCg : 1 ≤ Cg)
    (hequiv : ∀ x : M, ∀ v : TangentSpace (modelWithCornersEuclideanHalfSpace n) x,
      Cg⁻¹ * q.inner x v v ≤ h.inner x v v ∧
        h.inner x v v ≤ Cg * q.inner x v v)
    (Cv : ℝ≥0∞) (hCvtop : Cv ≠ ⊤)
    (hvol : riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) h ≤
      Cv • riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) q)
    (u : SmoothScalarDirichlet q) (v : SmoothScalarDirichlet h)
    (huv : u.toFun = v.toFun) :
    ‖v‖ ≤ Real.sqrt (Cv.toReal * Cg) * ‖u‖ := by
  by_cases hCv0 : Cv = 0
  · subst Cv
    have hvol0 : riemannianVolumeMeasure
        (I := modelWithCornersEuclideanHalfSpace n) (M := M) h = 0 :=
      le_antisymm (by simpa using hvol) bot_le
    have hinner_zero : @inner ℝ _ _ v v = 0 := by
      rw [InteriorSmoothScalar.inner_def]
      unfold interiorSmoothScalarH1Inner
      simp [hvol0]
    have hsq : ‖v‖ ^ 2 = 0 := by
      rw [v.norm_sq_eq_inner_self]
      exact hinner_zero
    have hnorm_zero : ‖v‖ = 0 := by
      nlinarith [sq_nonneg ‖v‖]
    rw [hnorm_zero]
    simp
  · let uh : SmoothScalarDirichlet h :=
      DifferentialGeometry.Analysis.Parabolic.Dirichlet.rebaseSmoothScalarDirichlet h u
    have huh : uh = v := by
      ext x
      exact congrFun huv x
    have hnorm := DifferentialGeometry.Analysis.Parabolic.Dirichlet.norm_rebaseSmoothScalarDirichlet_le_aux
      (q := q) h hCg hequiv Cv hCv0 hCvtop hvol u
    simpa only [uh, huh] using hnorm

end Sobolev
end Analysis
end DifferentialGeometry

end

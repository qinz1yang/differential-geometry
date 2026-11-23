module

public import DifferentialGeometry.Analysis.FiniteDimensional.BilinearPositivity
public import DifferentialGeometry.Geometry.TensorField.BilinearForm.Coordinates
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Geometry.Manifold.IntegralCurve.Transform
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Differentiability.Tensor

@[expose] public section

section BoundaryHessianCorrection

set_option autoImplicit false

noncomputable section

open Set Metric NormedSpace
open scoped Topology

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]

theorem exists_boundary_hessian_correction (B : E →L[ℝ] E →L[ℝ] ℝ) (l : E →L[ℝ] ℝ)
    (hB : ∀ v : E, l v = 0 → v ≠ 0 → B v v < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : E, v ≠ 0 → B v v - 2 * C * (l v) ^ 2 < 0 := by
  have hcont : Continuous (fun v : E => B v v) := B.continuous.clm_apply continuous_id
  let K : Set E := sphere (0 : E) 1 ∩ {v : E | 0 ≤ B v v}
  have hK : IsCompact K :=
    (isCompact_sphere (0 : E) 1).inter_right (isClosed_le continuous_const hcont)
  have hreduce {C : ℝ}
      (hunit : ∀ v : E, ‖v‖ = 1 → B v v - 2 * C * (l v) ^ 2 < 0) :
      ∀ v : E, v ≠ 0 → B v v - 2 * C * (l v) ^ 2 < 0 := by
    intro v hv
    have hform : B v v - 2 * C * (l v) ^ 2 =
        ‖v‖ ^ 2 * (B (normalize v) (normalize v) - 2 * C * (l (normalize v)) ^ 2) := by
      conv_lhs => rw [← norm_smul_normalize v]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    rw [hform]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos (norm_pos_iff.mpr hv))
      (hunit (normalize v) (norm_normalize hv))
  by_cases hne : K.Nonempty
  · obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hne (l.continuous.pow 2).continuousOn
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by
      rw [mem_sphere_zero_iff_norm.mp hw.1]
      exact one_ne_zero)
    have hlw : l w ≠ 0 := fun hz => (not_lt_of_ge hw.2) (hB w hz hw0)
    have hδ : 0 < (l w) ^ 2 := sq_pos_of_ne_zero hlw
    let C : ℝ := (‖B‖ + 1) / (2 * (l w) ^ 2)
    have hc : 0 < C := div_pos (by positivity) (by positivity)
    have hCδ : 2 * C * (l w) ^ 2 = ‖B‖ + 1 := by
      dsimp only [C]
      field_simp
    refine ⟨C, hc, hreduce ?_⟩
    intro v hv
    by_cases hb : 0 ≤ B v v
    · have hminv : (l w) ^ 2 ≤ (l v) ^ 2 :=
        hmin ⟨mem_sphere_zero_iff_norm.mpr hv, hb⟩
      have hbound : B v v ≤ ‖B‖ := by
        have hn := B.le_opNorm₂ v v
        rw [Real.norm_eq_abs, hv, mul_one, mul_one] at hn
        exact (le_abs_self _).trans hn
      nlinarith [mul_le_mul_of_nonneg_left hminv (by positivity : 0 ≤ 2 * C)]
    · have hbneg := lt_of_not_ge hb
      nlinarith [sq_nonneg (l v)]
  · refine ⟨1, zero_lt_one, hreduce ?_⟩
    intro v hv
    have hb : B v v < 0 := by
      by_contra hn
      exact hne ⟨v, mem_sphere_zero_iff_norm.mpr hv, le_of_not_gt hn⟩
    nlinarith [sq_nonneg (l v)]

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

end
end BoundaryHessianCorrection

section BoundaryDefiningHessian

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [manifoldTopology : TopologicalSpace M]
  [manifoldCharts : ChartedSpace H M] [manifoldSmooth : IsManifold I ∞ M]

theorem boundary_defining_hessian (g : SmoothRiemannianMetric I M) (u : M → ℝ)
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (p : M) (hp : u p = 0) (C : ℝ)
    (v w : TangentSpace I p) :
    abstractHessian g (fun y => u y - C * (u y) ^ 2) p v w =
      abstractHessian g u p v w - 2 * C * mvfderiv I u p v * mvfderiv I u p w := by
  let F : M → ℝ := fun y => u y - C * (u y * u y)
  let a : M → ℝ := fun y => 1 - 2 * C * u y
  let D := cotangentCov (leviCivitaConnection g)
  have hdu (y : M) : MDifferentiableAt I 𝓘(ℝ) u y :=
    hu.mdifferentiable (by simp) y
  have hDF : mvfderiv I F = a • mvfderiv I u := by
    funext y
    change mvfderiv I (u - (fun y : M => C) * (u * u)) y = _
    rw [mvfderiv_sub (hdu y) (mdifferentiableAt_const.mul ((hdu y).mul (hdu y))),
      mvfderiv_mul mdifferentiableAt_const ((hdu y).mul (hdu y)),
      mvfderiv_mul (hdu y) (hdu y), mvfderiv_const]
    ext z
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, zero_apply, Pi.smul_apply', a]
    ring
  have ha : ContMDiff I 𝓘(ℝ) ∞ a :=
    contMDiff_const.sub (contMDiff_const.mul hu)
  have hcot : MDiffAtCotangent (mvfderiv I u) p :=
    (cotangentCov_mvfderiv_smooth hu p).mdifferentiableAt (by simp)
  have hD := D.isCovariantDerivativeOnUniv.leibniz hcot
    (ha.mdifferentiable (by simp) p)
  have hDa : mvfderiv I a p = (-2 * C) • mvfderiv I u p := by
    change mvfderiv I ((fun y : M => 1) - (fun y : M => 2 * C) * u) p = _
    rw [mvfderiv_sub mdifferentiableAt_const (mdifferentiableAt_const.mul (hdu p)),
      mvfderiv_const, mvfderiv_mul mdifferentiableAt_const (hdu p), mvfderiv_const]
    ext z
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, zero_apply]
    ring
  change D (mvfderiv I (fun y => u y - C * (u y) ^ 2)) p v w = _
  simp only [pow_two]
  change D (mvfderiv I F) p v w = _
  rw [hDF, hD, hDa]
  simp only [a, hp, mul_zero, sub_zero, one_smul, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  change abstractHessian g u p v w + (-2 * C * mvfderiv I u p v) * mvfderiv I u p w = _
  ring

theorem exists_boundary_defining_hessian_correction (g : SmoothRiemannianMetric I M)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (p : M) (hp : u p = 0)
    (hneg : ∀ v : TangentSpace I p, mvfderiv I u p v = 0 → v ≠ 0 →
      abstractHessian g u p v v < 0) :
    ∃ C : ℝ, 0 < C ∧
      (∀ v : TangentSpace I p, v ≠ 0 →
        abstractHessian g (fun y => u y - C * (u y) ^ 2) p v v < 0) ∧
      ∀ᶠ y in 𝓝 p, (0 ≤ u y - C * (u y) ^ 2 ↔ 0 ≤ u y) := by
  obtain ⟨C, hc, hC⟩ :=
    exists_boundary_hessian_correction (abstractHessian g u p) (mvfderiv I u p) hneg
  refine ⟨C, hc, ?_, ?_⟩
  · intro v hv
    rw [boundary_defining_hessian g u hu p hp C v v]
    nlinarith [hC v hv]
  · have hsmall : ∀ᶠ y in 𝓝 p, C * u y < 1 := by
      apply (continuous_const.mul hu.continuous).continuousAt.eventually
        (isOpen_Iio.mem_nhds ?_)
      change C * u p < 1
      rw [hp, mul_zero]
      exact zero_lt_one
    filter_upwards [hsmall] with y hy
    have hfactor : u y - C * (u y) ^ 2 = u y * (1 - C * u y) := by ring
    rw [hfactor, mul_nonneg_iff_of_pos_right (by linarith : 0 < 1 - C * u y)]

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

end
end BoundaryDefiningHessian

set_option autoImplicit false

noncomputable section

open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]

private theorem boundary_ambient_hessian_continuous
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) (u : E → ℝ) (hu : ContDiff ℝ ∞ u) (p : E) :
    ContinuousAt (fun y : E =>
      ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun z : E => TangentSpace 𝓘(ℝ, E) z →L[ℝ]
          TangentSpace 𝓘(ℝ, E) z →L[ℝ] ℝ) p)
        ⟨y, abstractHessian g u y⟩).2) p := by
  let D := cotangentCov (leviCivitaConnection g)
  let hlev : CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection g) ∞ :=
    (leviCivitaConnection_contMDiffCovariantDerivative g)
  let dualSmooth : CovariantDerivative.ContMDiffCovariantDerivative D ∞ :=
    cotangentCov_isContMDiff (cov := leviCivitaConnection g) (hcov := hlev)
  have hdu := cotangentCov_mvfderiv_smooth (I := 𝓘(ℝ, E)) hu.contMDiff
  have hH : ContMDiff 𝓘(ℝ, E)
      (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y : E => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y
        (abstractHessian g u y)) := by
    apply contMDiffOn_univ.mp
    apply dualSmooth.contMDiff.contMDiff
    simpa only [ENat.coe_top_add_one] using hdu.contMDiffOn
  have hcoord := (contMDiffAt_section (IB := 𝓘(ℝ, E))
    (F := E →L[ℝ] E →L[ℝ] ℝ)
    (E := fun y : E => TangentSpace 𝓘(ℝ, E) y →L[ℝ]
      TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ) p).mp (hH p)
  exact hcoord.continuousAt

theorem boundary_hessian_negative_neighborhood
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) (u : E → ℝ) (hu : ContDiff ℝ ∞ u) (p : E)
    (hneg : ∀ v : E, v ≠ 0 → abstractHessian g u p v v < 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball p r, ∀ v : E, v ≠ 0 →
      abstractHessian g u y v v < 0 := by
  let B : E → E →L[ℝ] E →L[ℝ] ℝ := fun y =>
    ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun z : E => TangentSpace 𝓘(ℝ, E) z →L[ℝ]
        TangentSpace 𝓘(ℝ, E) z →L[ℝ] ℝ) p) ⟨y, abstractHessian g u y⟩).2
  have hB (y : E) (v w : E) : B y v w = abstractHessian g u y v w := by
    have hy : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).baseSet := by
      simp [TangentBundle.trivializationAt_baseSet]
    dsimp only [B]
    rw [BilinearForm.trivializationAt_apply p hy,
      TangentBundle.symmL_model_space]
    rfl
  have hH : ContinuousAt (fun y => -B y) p :=
    (boundary_ambient_hessian_continuous g u hu p).neg
  have hp : -B p ∈
      {A : E →L[ℝ] E →L[ℝ] ℝ | ∀ v : E, v ≠ 0 → 0 < A v v} := by
    intro v hv
    simpa only [neg_apply, hB] using neg_pos.mpr (hneg v hv)
  have hnear := hH.eventually (Analysis.isOpen_pos_diagonal.mem_nhds hp)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨r, hr, fun y hy v hv => ?_⟩
  have hn := hball (by simpa only [Metric.mem_ball] using hy) v hv
  simpa only [neg_apply, neg_pos, hB] using hn

theorem exists_boundary_defining_hessian_neighborhood
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) (u : E → ℝ) (hu : ContDiff ℝ ∞ u)
    (p : E) (hp : u p = 0)
    (hneg : ∀ v : E, fderiv ℝ u p v = 0 → v ≠ 0 → abstractHessian g u p v v < 0) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧
      (∀ y ∈ Metric.ball p r, ∀ v : E, v ≠ 0 →
        abstractHessian g (fun z => u z - C * (u z) ^ 2) y v v < 0) ∧
      ∀ y ∈ Metric.ball p r, (0 ≤ u y - C * (u y) ^ 2 ↔ 0 ≤ u y) := by
  have hdu (v : TangentSpace 𝓘(ℝ, E) p) :
      mvfderiv 𝓘(ℝ, E) u p v = fderiv ℝ u p (v : E) := by
    unfold mvfderiv
    rw [mfderiv_eq_fderiv]
    rfl
  obtain ⟨C, hc, hH, hsign⟩ :=
    exists_boundary_defining_hessian_correction g u hu.contMDiff p hp (by
      intro v hz hv
      apply hneg v ?_ hv
      rw [← hdu v]
      exact hz)
  have hF : ContDiff ℝ ∞ (fun z => u z - C * (u z) ^ 2) :=
    hu.sub (contDiff_const.mul (hu.pow 2))
  obtain ⟨r, hr, hcollar⟩ := boundary_hessian_negative_neighborhood g
    (fun z => u z - C * (u z) ^ 2) hF p hH
  obtain ⟨δ, hδ, hδsign⟩ := Metric.eventually_nhds_iff.mp hsign
  refine ⟨C, min r δ, hc, lt_min hr hδ, ?_, ?_⟩
  · intro y hy v hv
    apply hcollar y ?_ v hv
    exact (Metric.mem_ball.mp hy).trans_le (min_le_left r δ)
  · intro y hy
    exact hδsign ((Metric.mem_ball.mp hy).trans_le (min_le_right r δ))

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

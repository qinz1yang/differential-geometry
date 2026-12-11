module

public import DifferentialGeometry.Geometry.Connection.Laplacian.VectorBundle

public section

noncomputable section

open Bundle CovariantDerivative
open scoped Manifold ContDiff BigOperators Topology

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

theorem rawBundleConnLap_eq_sum_hessian_of_orthonormal
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    {σ : ∀ x, V x} {x : M}
    (hDσ : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] F))
      (fun y => (⟨y, cov σ y⟩ : TotalSpace (E →L[ℝ] F)
        (fun y => TangentSpace I y →L[ℝ] V y))) x)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    rawBundleConnLap g cov σ x =
      ∑ i, cov.hessian (leviCivitaConnection g) σ x (e i) (e i) := by
  classical
  by_cases hdim : Module.finrank ℝ E = 0
  · let _ : IsEmpty (Fin (Module.finrank ℝ E)) := by simp [hdim]
    simp [rawBundleConnLap]
  let _ : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  rw [rawBundleConnLap_eq_sum_hessian g cov hDσ]
  let A := cov.hessian (leviCivitaConnection g) σ x
  let C : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] V x :=
    { toFun := fun v => (A v).toLinearMap
      map_add' := by intro v w; ext z; simp
      map_smul' := by intro c v; ext z; simp }
  have hframe : ∀ u : TangentSpace I x,
      (∑ i : Fin (Module.finrank ℝ E),
        g.inner x (smoothOrthoFrame g x i x) u •
          smoothOrthoFrame g x i x) = u :=
    DifferentialGeometry.Geometry.Metric.OrthonormalFrame.orthonormal_tangent_expansion g x
      (fun i => smoothOrthoFrame g x i x)
      (smoothOrthoFrame_orthonormal_at_center g x)
  have hparse := DifferentialGeometry.Geometry.Metric.OrthonormalFrame.parseval_family_sum_bilin_eq g x
    (W := fun i => smoothOrthoFrame g x i x) hframe e he C
  change (∑ i : Fin (Module.finrank ℝ E),
    C (smoothOrthoFrame g x i x) (smoothOrthoFrame g x i x)) =
      ∑ i : Fin (Module.finrank ℝ E), C (e i) (e i)
  exact hparse


theorem rawBundleConnLap_eq_sum_covariantDerivative_of_orthonormal
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    {σ : ∀ x, V x} {x : M}
    (hDσ : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] F))
      (fun y => (⟨y, cov σ y⟩ : TotalSpace (E →L[ℝ] F)
        (fun y => TangentSpace I y →L[ℝ] V y))) x)
    (e : Fin (Module.finrank ℝ E) → ∀ y, TangentSpace I y)
    (he : ∀ i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (heDiff : ∀ i, MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% (e i)) x) :
    rawBundleConnLap g cov σ x =
      ∑ i, (cov (fun y => cov σ y (e i y)) x (e i x) -
        cov σ x (leviCivitaConnection g (e i) x (e i x))) := by
  rw [rawBundleConnLap_eq_sum_hessian_of_orthonormal g cov hDσ (fun i => e i x) he]
  apply Finset.sum_congr rfl
  intro i _
  exact cov.hessian_apply (leviCivitaConnection g) hDσ (heDiff i) (e i x)

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]

theorem rawBundleConnLap_eq_sum_hessian_of_orthonormal_of_contMDiffAt
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : ContMDiffCovariantDerivative cov ∞)
    {σ : ∀ x, V x} {x : M}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% σ) x)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    rawBundleConnLap g cov σ x =
      ∑ i, cov.hessian (leviCivitaConnection g) σ x (e i) (e i) :=
  rawBundleConnLap_eq_sum_hessian_of_orthonormal g cov
    ((hcov.contMDiffAt (m := 1) hσ (by norm_num)).mdifferentiableAt (by simp)) e he

theorem rawBundleConnLap_eq_sum_covariantDerivative_of_orthonormal_of_contMDiffAt
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : ContMDiffCovariantDerivative cov ∞)
    {σ : ∀ x, V x} {x : M}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% σ) x)
    (e : Fin (Module.finrank ℝ E) → ∀ y, TangentSpace I y)
    (he : ∀ i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (heDiff : ∀ i, MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% (e i)) x) :
    rawBundleConnLap g cov σ x =
      ∑ i, (cov (fun y => cov σ y (e i y)) x (e i x) -
        cov σ x (leviCivitaConnection g (e i) x (e i x))) :=
  rawBundleConnLap_eq_sum_covariantDerivative_of_orthonormal g cov
    ((hcov.contMDiffAt (m := 1) hσ (by norm_num)).mdifferentiableAt (by simp)) e he heDiff

end DifferentialGeometry.Geometry.Connection

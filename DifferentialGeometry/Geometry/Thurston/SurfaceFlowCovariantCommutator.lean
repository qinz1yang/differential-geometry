module

public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.RicciScalar
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Components
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.TensorForm
public import DifferentialGeometry.Geometry.Operator.HessianDivergence
public import DifferentialGeometry.Geometry.Operator.OrthonormalTrace
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Operator.RoughLaplacian.Hessian

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Tensor.RicciIdentity
open Bundle Filter Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] in
theorem covStep_two_eval (g : SmoothRiemannianMetric I M)
    (P : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (A B C : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (x : M) :
    covStep g 2 P x ![A x, B x, C x] =
      mvfderiv (I := I) (fun y => P y ![B y, C y]) x (A x) -
        (P x ![leviCivitaConnection g (fun y => B y) x (A x), C x] +
          P x ![B x, leviCivitaConnection g (fun y => C y) x (A x)]) := by
  have h := covStep_eval_smooth_slots g 2 P A ![B, C] x
  rw [Fin.sum_univ_two] at h
  have e1 : (Fin.cons (A x) (fun q : Fin 2 => (![B, C] : Fin 2 → _) q x) : Fin 3 → _) =
      ![A x, B x, C x] := by
    funext i; fin_cases i <;> rfl
  have e2 : (fun y : M => P y (fun q : Fin 2 => (![B, C] : Fin 2 → _) q y)) =
      fun y : M => P y ![B y, C y] := by
    funext y; congr 1; funext i; fin_cases i <;> rfl
  have u0 : Function.update (fun b : Fin 2 => (![B, C] : Fin 2 → _) b x) 0
      (leviCivitaConnection g (fun y => (![B, C] : Fin 2 → _) 0 y) x (A x)) =
      ![leviCivitaConnection g (fun y => B y) x (A x), C x] := by
    funext i; fin_cases i <;> rfl
  have u1 : Function.update (fun b : Fin 2 => (![B, C] : Fin 2 → _) b x) 1
      (leviCivitaConnection g (fun y => (![B, C] : Fin 2 → _) 1 y) x (A x)) =
      ![B x, leviCivitaConnection g (fun y => C y) x (A x)] := by
    funext i; fin_cases i <;> rfl
  rw [e1, e2, u0, u1] at h
  exact h

omit [I.Boundaryless] in
theorem covStep_three_eval (g : SmoothRiemannianMetric I M)
    (P : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 3)
    (A B C D : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (x : M) :
    covStep g 3 P x ![A x, B x, C x, D x] =
      mvfderiv (I := I) (fun y => P y ![B y, C y, D y]) x (A x) -
        (P x ![leviCivitaConnection g (fun y => B y) x (A x), C x, D x] +
          P x ![B x, leviCivitaConnection g (fun y => C y) x (A x), D x] +
          P x ![B x, C x, leviCivitaConnection g (fun y => D y) x (A x)]) := by
  have h := covStep_eval_smooth_slots g 3 P A ![B, C, D] x
  rw [Fin.sum_univ_three] at h
  have e1 : (Fin.cons (A x) (fun q : Fin 3 => (![B, C, D] : Fin 3 → _) q x) : Fin 4 → _) =
      ![A x, B x, C x, D x] := by
    funext i; fin_cases i <;> rfl
  have e2 : (fun y : M => P y (fun q : Fin 3 => (![B, C, D] : Fin 3 → _) q y)) =
      fun y : M => P y ![B y, C y, D y] := by
    funext y; congr 1; funext i; fin_cases i <;> rfl
  have u0 : Function.update (fun b : Fin 3 => (![B, C, D] : Fin 3 → _) b x) 0
      (leviCivitaConnection g (fun y => (![B, C, D] : Fin 3 → _) 0 y) x (A x)) =
      ![leviCivitaConnection g (fun y => B y) x (A x), C x, D x] := by
    funext i; fin_cases i <;> rfl
  have u1 : Function.update (fun b : Fin 3 => (![B, C, D] : Fin 3 → _) b x) 1
      (leviCivitaConnection g (fun y => (![B, C, D] : Fin 3 → _) 1 y) x (A x)) =
      ![B x, leviCivitaConnection g (fun y => C y) x (A x), D x] := by
    funext i; fin_cases i <;> rfl
  have u2 : Function.update (fun b : Fin 3 => (![B, C, D] : Fin 3 → _) b x) 2
      (leviCivitaConnection g (fun y => (![B, C, D] : Fin 3 → _) 2 y) x (A x)) =
      ![B x, C x, leviCivitaConnection g (fun y => D y) x (A x)] := by
    funext i; fin_cases i <;> rfl
  rw [e1, e2, u0, u1, u2] at h
  exact h

omit [I.Boundaryless] [T2Space M] in
theorem metricCompatible_mvfderiv (g : SmoothRiemannianMetric I M)
    (A B C : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (x : M) :
    mvfderiv (I := I) (fun y => g.inner y (B y) (C y)) x (A x) =
      g.inner x (leviCivitaConnection g (fun y => B y) x (A x)) (C x) +
        g.inner x (B x) (leviCivitaConnection g (fun y => C y) x (A x)) :=
  leviCivitaConnection_isMetricCompatible (I := I) g
    ((B.contMDiff x).mdifferentiableAt (by simp))
    ((C.contMDiff x).mdifferentiableAt (by simp)) (mem_univ x) (A x)

omit [I.Boundaryless] in
theorem covStep_two_of_eq_smul_metric (g : SmoothRiemannianMetric I M)
    (P : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hP : ∀ y (v w : TangentSpace I y), P y ![v, w] = φ y * g.inner y v w)
    (x : M) (a b c : TangentSpace I x) :
    covStep g 2 P x ![a, b, c] = mvfderiv (I := I) φ x a * g.inner x b c := by
  obtain ⟨A, rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
    (n := (⊤ : ℕ∞)) x a
  obtain ⟨B, rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
    (n := (⊤ : ℕ∞)) x b
  obtain ⟨C, rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
    (n := (⊤ : ℕ∞)) x c
  rw [covStep_two_eval, hP, hP]
  have hfun : (fun y => P y ![B y, C y]) = fun y => φ y * g.inner y (B y) (C y) := by
    funext y; exact hP y (B y) (C y)
  rw [hfun, mvfderiv_fun_mul ((hφ x).mdifferentiableAt (by simp))
    (inner_sections_mdifferentiableAt g B C x)]
  simp only [add_apply, smul_apply, smul_eq_mul, metricCompatible_mvfderiv]
  ring

omit [I.Boundaryless] in
theorem covStep_three_of_eq_dsmul_metric (g : SmoothRiemannianMetric I M)
    (P : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 3) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hP : ∀ y (a v w : TangentSpace I y),
      P y ![a, v, w] = mvfderiv (I := I) φ y a * g.inner y v w)
    (x : M) (a' a b c : TangentSpace I x) :
    covStep g 3 P x ![a', a, b, c] = covStep g 1 (duSec φ hφ) x ![a', a] * g.inner x b c := by
  obtain ⟨A', rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
    (n := (⊤ : ℕ∞)) x a'
  obtain ⟨A, rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
    (n := (⊤ : ℕ∞)) x a
  obtain ⟨B, rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
    (n := (⊤ : ℕ∞)) x b
  obtain ⟨C, rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
    (n := (⊤ : ℕ∞)) x c
  have hd : ∀ y (v : TangentSpace I y), duSec φ hφ y ![v] = mvfderiv (I := I) φ y v := by
    intro y v
    rw [duSec_apply]
    have e : (![v] : Fin 1 → TangentSpace I y) = fun _ => v := by
      funext i; fin_cases i; rfl
    rw [e, differential1FormFun_apply_eq_mvfderiv]
  rw [covStep_three_eval, hP, hP, hP]
  have hfun : (fun y => P y ![A y, B y, C y]) =
      fun y => duSec φ hφ y ![A y] * g.inner y (B y) (C y) := by
    funext y; rw [hP, hd]
  have hmd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => duSec φ hφ y ![A y]) x := by
    have h := tensorField_apply_mdifferentiableAt (duSec φ hφ) ![A] x
    convert h using 3 with y
    funext i; fin_cases i; rfl
  rw [hfun, mvfderiv_fun_mul hmd (inner_sections_mdifferentiableAt g B C x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [covStep_one_eval g (duSec φ hφ) A' A x]
  simp only [metricCompatible_mvfderiv, hd]
  ring

end DifferentialGeometry.Geometry

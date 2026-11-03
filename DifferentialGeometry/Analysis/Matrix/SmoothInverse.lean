module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Elementwise

namespace DifferentialGeometry
namespace Analysis

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem contDiffOn_matrix_det {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X → Matrix n n ℝ} {s : Set X}
    (hA : ∀ i j : n, ContDiffOn ℝ ∞ (fun x => A x i j) s) :
    ContDiffOn ℝ ∞ (fun x => (A x).det) s := by
  classical
  have hexp : (fun x => (A x).det) =
      (fun x => ∑ σ : Equiv.Perm n,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A x (σ i) i) := by
    funext x
    rw [Matrix.det_apply]
    simp [Units.smul_def]
  rw [hexp]
  refine ContDiffOn.sum (s := Finset.univ) (fun σ _ => ?_)
  exact ContDiffOn.mul (contDiffOn_const (c := ((Equiv.Perm.sign σ : ℤ) : ℝ)))
    (contDiffOn_prod (fun i _ => hA (σ i) i))

theorem contDiffOn_matrix_adjugate_entry {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {A : X → Matrix n n ℝ} {s : Set X}
    (hA : ∀ i j : n, ContDiffOn ℝ ∞ (fun x => A x i j) s) (k l : n) :
    ContDiffOn ℝ ∞ (fun x => (A x).adjugate k l) s := by
  classical
  simp_rw [Matrix.adjugate_apply]
  refine contDiffOn_matrix_det (A := fun x => (A x).updateRow l (Pi.single k 1)) ?_
  intro a b
  rcases eq_or_ne a l with h | h
  · subst h
    simp only [Matrix.updateRow_self]
    exact contDiffOn_const
  · simp only [Matrix.updateRow_ne h]
    exact hA a b

theorem contDiffOn_matrix_inv_entry {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {A : X → Matrix n n ℝ} {s : Set X}
    (hA : ∀ i j : n, ContDiffOn ℝ ∞ (fun x => A x i j) s)
    (hdet : ∀ x ∈ s, (A x).det ≠ 0) (k l : n) :
    ContDiffOn ℝ ∞ (fun x => (A x)⁻¹ k l) s := by
  have hcongr : (fun x => (A x)⁻¹ k l) =
      fun x => ((A x).det)⁻¹ * (A x).adjugate k l := by
    funext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [hcongr]
  exact ((contDiffOn_matrix_det hA).inv hdet).mul
    (contDiffOn_matrix_adjugate_entry hA k l)

theorem contDiffOn_matrix_inv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X → Matrix n n ℝ} {s : Set X}
    (hA : ContDiffOn ℝ ∞ A s) (hpos : ∀ x ∈ s, (A x).PosDef) :
    ContDiffOn ℝ ∞ (fun x => (A x)⁻¹) s := by
  have hentry : ∀ i j : n, ContDiffOn ℝ ∞ (fun x => A x i j) s := by
    intro i j
    exact contDiffOn_pi.mp (contDiffOn_pi.mp hA i) j
  change ContDiffOn ℝ ∞ (fun x (i : n) (j : n) => (A x)⁻¹ i j) s
  rw [contDiffOn_pi]
  intro i
  rw [contDiffOn_pi]
  intro j
  exact contDiffOn_matrix_inv_entry hentry
    (fun x hx => ne_of_gt (hpos x hx).det_pos) i j

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem contMDiffOn_matrix_det {A : M → Matrix n n ℝ} {s : Set M}
    (hA : ∀ i j : n, ContMDiffOn I 𝓘(ℝ) ∞ (fun x => A x i j) s) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x => (A x).det) s := by
  classical
  have hexp : (fun x => (A x).det) =
      (fun x => ∑ σ : Equiv.Perm n,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A x (σ i) i) := by
    funext x
    rw [Matrix.det_apply]
    simp [Units.smul_def]
  rw [hexp]
  refine contMDiffOn_finsetSum (fun σ _ => ?_)
  refine ContMDiffOn.mul (contMDiffOn_const (c := ((Equiv.Perm.sign σ : ℤ) : ℝ))) ?_
  exact contMDiffOn_finsetProd (fun i _ => hA (σ i) i)

theorem contMDiffOn_matrix_adjugate_entry {A : M → Matrix n n ℝ} {s : Set M}
    (hA : ∀ i j : n, ContMDiffOn I 𝓘(ℝ) ∞ (fun x => A x i j) s) (k l : n) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x => (A x).adjugate k l) s := by
  classical
  simp_rw [Matrix.adjugate_apply]
  refine contMDiffOn_matrix_det (A := fun x => (A x).updateRow l (Pi.single k 1)) ?_
  intro a b
  rcases eq_or_ne a l with h | h
  · subst h
    simp only [Matrix.updateRow_self]
    exact contMDiffOn_const
  · simp only [Matrix.updateRow_ne h]
    exact hA a b

theorem contMDiffOn_matrix_inv_entry {A : M → Matrix n n ℝ} {s : Set M}
    (hA : ∀ i j : n, ContMDiffOn I 𝓘(ℝ) ∞ (fun x => A x i j) s)
    (hpos : ∀ x ∈ s, (A x).PosDef) (k l : n) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x => (A x)⁻¹ k l) s := by
  have hdet : ∀ x ∈ s, (A x).det ≠ 0 :=
    fun x hx => ne_of_gt (hpos x hx).det_pos
  have hcongr : (fun x => (A x)⁻¹ k l) =
      fun x => ((A x).det)⁻¹ * (A x).adjugate k l := by
    funext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [hcongr]
  exact ((contMDiffOn_matrix_det hA).inv₀ hdet).mul
    (contMDiffOn_matrix_adjugate_entry hA k l)

end Analysis
end DifferentialGeometry

module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [Fintype ι]

private theorem contMDiffOn_matrix_entry
    (A : M → ι → ι → ℝ) {s : Set M}
    (hA : ContMDiffOn I 𝓘(ℝ, ι → ι → ℝ) ∞ A s) (i j : ι) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x : M => A x i j) s := by
  have hrow : ContMDiffOn I 𝓘(ℝ, ι → ℝ) ∞ (fun x : M => A x i) s :=
    (contMDiffOn_pi_space.mp hA) i
  exact (contMDiffOn_pi_space.mp hrow) j

private theorem contMDiffOn_matrix_det_of_entries
    [DecidableEq ι] (A : M → ι → ι → ℝ) {s : Set M}
    (hA : ∀ i j : ι,
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x : M => A x i j) s) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x : M => (Matrix.of (A x)).det) s := by
  classical
  have hexp : (fun x : M => (Matrix.of (A x)).det) =
      fun x : M => ∑ σ : Equiv.Perm ι,
        (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, A x (σ i) i := by
    funext x
    rw [Matrix.det_apply]
    simp [Units.smul_def, Matrix.of_apply]
  rw [hexp]
  refine contMDiffOn_finsetSum (fun σ _ => ?_)
  refine ContMDiffOn.mul contMDiffOn_const ?_
  exact contMDiffOn_finsetProd (fun i _ => hA (σ i) i)

private theorem contMDiffOn_matrix_det
    [DecidableEq ι] (A : M → ι → ι → ℝ) {s : Set M}
    (hA : ContMDiffOn I 𝓘(ℝ, ι → ι → ℝ) ∞ A s) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x : M => (Matrix.of (A x)).det) s :=
  contMDiffOn_matrix_det_of_entries A (contMDiffOn_matrix_entry A hA)

private theorem contMDiffOn_matrix_adjugate_entry
    [DecidableEq ι] (A : M → ι → ι → ℝ) {s : Set M}
    (hA : ContMDiffOn I 𝓘(ℝ, ι → ι → ℝ) ∞ A s) (i j : ι) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x : M => (Matrix.of (A x)).adjugate i j) s := by
  classical
  have hentry : ∀ r c : ι,
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞
        (fun x : M => if r = j then (Pi.single i 1 : ι → ℝ) c else A x r c) s := by
    intro r c
    by_cases hr : r = j
    · subst r
      simpa only [ite_true] using
        (contMDiffOn_const (c := (Pi.single i 1 : ι → ℝ) c) :
          ContMDiffOn I 𝓘(ℝ, ℝ) ∞
            (fun _ : M => (Pi.single i 1 : ι → ℝ) c) s)
    · simp only [hr, ite_false]
      exact contMDiffOn_matrix_entry A hA r c
  have hdet := contMDiffOn_matrix_det_of_entries
    (fun x : M => fun r c => if r = j then (Pi.single i 1 : ι → ℝ) c else A x r c)
    hentry
  convert hdet using 1
  funext x
  rw [Matrix.adjugate_apply]
  congr 1
  ext r c
  by_cases hr : r = j
  · subst r
    rw [Matrix.updateRow_self, Matrix.of_apply]
    simp
  · rw [Matrix.updateRow_ne hr, Matrix.of_apply]
    simp [hr]

theorem ContMDiffOn.matrix_inv_entry
    [DecidableEq ι] (A : M → ι → ι → ℝ) {s : Set M}
    (hA : ContMDiffOn I 𝓘(ℝ, ι → ι → ℝ) ∞ A s)
    (hpos : ∀ x ∈ s, (Matrix.of (A x)).PosDef) (i j : ι) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x : M => (Matrix.of (A x))⁻¹ i j) s := by
  classical
  have hdet : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x : M => (Matrix.of (A x)).det) s :=
    contMDiffOn_matrix_det A hA
  have hdet_ne : ∀ x ∈ s, (Matrix.of (A x)).det ≠ 0 :=
    fun x hx => (hpos x hx).det_pos.ne'
  have hinvdet : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x : M => (Matrix.of (A x)).det⁻¹) s :=
    hdet.inv₀ hdet_ne
  have hadj : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x : M => (Matrix.of (A x)).adjugate i j) s :=
    contMDiffOn_matrix_adjugate_entry A hA i j
  have hprod : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x : M => (Matrix.of (A x)).det⁻¹ *
        (Matrix.of (A x)).adjugate i j) s :=
    hinvdet.mul hadj
  convert hprod using 1
  funext x
  rw [Matrix.inv_def]
  simp [Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]

module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Matrix.Norms.Operator Manifold Topology

namespace DifferentialGeometry.Analysis
namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

protected theorem hasDerivWithinAt_inv
    {A B : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ} {J : Set ℝ} {t : ℝ}
    (hAB : ∀ r, A r * B r = 1) (hBA : ∀ r, B r * A r = 1)
    (hA : HasDerivWithinAt A A' J t) :
    HasDerivWithinAt B (-(B t * A' * B t)) J t := by
  let u : (Matrix ι ι ℝ)ˣ := ⟨A t, B t, hAB t, hBA t⟩
  have hB : ∀ r, Ring.inverse (A r) = B r := by
    intro r
    rw [← Matrix.nonsing_inv_eq_ringInverse]
    exact Matrix.inv_eq_left_inv (hBA r)
  have hF : HasFDerivAt (Ring.inverse : Matrix ι ι ℝ → Matrix ι ι ℝ)
      (-(ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℝ) (B t) (B t))) (A t) := by
    simpa [u] using hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hderiv : HasDerivWithinAt (fun r => Ring.inverse (A r))
      (-(B t * A' * B t)) J t := by
    refine (hF.comp_hasFDerivWithinAt t hA.hasFDerivWithinAt).hasDerivWithinAt.congr_deriv ?_
    change (-(ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℝ) (B t) (B t)))
      ((ContinuousLinearMap.toSpanSingleton ℝ A') 1) = -(B t * A' * B t)
    rw [ContinuousLinearMap.toSpanSingleton_apply]
    simp [ContinuousLinearMap.mulLeftRight_apply]
  simpa [Function.comp_def, hB] using hderiv

theorem transpose_eq_of_mul_eq_one
    {A B : Matrix ι ι ℝ} (hBA : B * A = 1)
    (hA : Matrix.transpose A = A) :
    Matrix.transpose B = B := by
  have hB : B = A⁻¹ := (Matrix.inv_eq_left_inv hBA).symm
  calc
    Matrix.transpose B = Matrix.transpose (A⁻¹) := by rw [hB]
    _ = (Matrix.transpose A)⁻¹ := Matrix.transpose_nonsing_inv A
    _ = A⁻¹ := by rw [hA]
    _ = B := Matrix.inv_eq_left_inv hBA

omit [DecidableEq ι] in
theorem neg_mul_neg_two_mul_apply_eq_sum_of_symm
    {B : Matrix ι ι ℝ} (hsymm : ∀ a c : ι, B a c = B c a)
    (R : ι → ι → ℝ) (i j : ι) :
    (-(B * Matrix.of (fun a c => -2 * R a c) * B)) i j =
      2 * ∑ a : ι, ∑ c : ι, B i a * B j c * R a c := by
  simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.of_apply]
  calc
    -∑ c, (∑ a, B i a * (-2 * R a c)) * B c j
        = ∑ c, ∑ a, 2 * (B i a * R a c * B c j) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
    _ = 2 * ∑ a : ι, ∑ c : ι, B i a * B j c * R a c := by
          rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hsymm c j]
          ring

theorem neg_mul_neg_two_mul_apply_eq_sum
    {A B : Matrix ι ι ℝ} (hBA : B * A = 1)
    (hAt : Matrix.transpose A = A) (R : ι → ι → ℝ) (i j : ι) :
    (-(B * Matrix.of (fun a c => -2 * R a c) * B)) i j =
      2 * ∑ a : ι, ∑ c : ι, B i a * B j c * R a c := by
  have hBsymm : Matrix.transpose B = B := transpose_eq_of_mul_eq_one hBA hAt
  have hsymm : ∀ a c : ι, B a c = B c a := by
    intro a c
    have h := congrFun (congrFun hBsymm a) c
    simpa [Matrix.transpose_apply] using h.symm
  exact neg_mul_neg_two_mul_apply_eq_sum_of_symm hsymm R i j

end Matrix

section ManifoldMatrixInverse

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

protected theorem mvfderiv_congr_of_eventuallyEq {f₁ f : M → ℝ} {x : M}
    (h : f₁ =ᶠ[𝓝 x] f) : mvfderiv I f₁ x = mvfderiv I f x := by
  have hx : f₁ x = f x := h.eq_of_nhds
  simp only [mvfderiv]
  rw [Filter.EventuallyEq.mfderiv_eq h, hx]
  simp [tangentSpaceCast]
  rfl

theorem mvfzero_finset_prod {ι' : Type*} {s : Finset ι'} {g : ι' → M → ℝ} {x : M}
    {w : TangentSpace I x} (hg : ∀ i ∈ s, MDiffAt (g i) x)
    (h0 : ∀ i ∈ s, mvfderiv I (g i) x w = 0) :
    MDiffAt (fun p => ∏ i ∈ s, g i p) x ∧
      mvfderiv I (fun p => ∏ i ∈ s, g i p) x w = 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
      constructor
      · simpa using mdifferentiableAt_const (I := I) (M := M) (I' := 𝓘(ℝ)) (M' := ℝ)
          (c := (1 : ℝ)) (x := x)
      · simp [mvfderiv_const]
  | insert a s ha ih =>
      have hga : MDiffAt (g a) x := hg a (Finset.mem_insert_self a s)
      have h0a : mvfderiv I (g a) x w = 0 := h0 a (Finset.mem_insert_self a s)
      have hgs : ∀ i ∈ s, MDiffAt (g i) x := fun i hi => hg i (Finset.mem_insert_of_mem hi)
      have h0s : ∀ i ∈ s, mvfderiv I (g i) x w = 0 := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
      obtain ⟨hms, h0s'⟩ := ih hgs h0s
      have hfun : (fun p => ∏ i ∈ insert a s, g i p) = g a * fun p => ∏ i ∈ s, g i p := by
        funext p
        rw [Finset.prod_insert ha]
        rfl
      rw [hfun]
      refine ⟨hga.mul hms, ?_⟩
      rw [mvfderiv_mul hga hms]
      simp only [add_apply, smul_apply, smul_eq_mul, h0a, h0s', mul_zero, add_zero]

theorem mvfzero_finset_sum {ι' : Type*} {s : Finset ι'} {g : ι' → M → ℝ} {x : M}
    {w : TangentSpace I x} (hg : ∀ i ∈ s, MDiffAt (g i) x)
    (h0 : ∀ i ∈ s, mvfderiv I (g i) x w = 0) :
    MDiffAt (fun p => ∑ i ∈ s, g i p) x ∧
      mvfderiv I (fun p => ∑ i ∈ s, g i p) x w = 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
      constructor
      · simpa using mdifferentiableAt_const (I := I) (M := M) (I' := 𝓘(ℝ)) (M' := ℝ)
          (c := (0 : ℝ)) (x := x)
      · simp [mvfderiv_const]
  | insert a s ha ih =>
      have hga : MDiffAt (g a) x := hg a (Finset.mem_insert_self a s)
      have h0a : mvfderiv I (g a) x w = 0 := h0 a (Finset.mem_insert_self a s)
      have hgs : ∀ i ∈ s, MDiffAt (g i) x := fun i hi => hg i (Finset.mem_insert_of_mem hi)
      have h0s : ∀ i ∈ s, mvfderiv I (g i) x w = 0 := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
      obtain ⟨hms, h0s'⟩ := ih hgs h0s
      have hfun : (fun p => ∑ i ∈ insert a s, g i p) = g a + fun p => ∑ i ∈ s, g i p := by
        funext p
        rw [Finset.sum_insert ha]
        rfl
      rw [hfun]
      refine ⟨hga.add hms, ?_⟩
      rw [mvfderiv_add hga hms]
      simp only [add_apply, h0a, h0s', add_zero]

theorem mvfzero_const_mul (c : ℝ) {g : M → ℝ} {x : M} {w : TangentSpace I x}
    (hg : MDiffAt g x) (h0 : mvfderiv I g x w = 0) :
    MDiffAt (fun p => c * g p) x ∧ mvfderiv I (fun p => c * g p) x w = 0 := by
  have hc : MDiffAt (fun _ : M => c) x :=
    mdifferentiableAt_const (I := I) (M := M) (I' := 𝓘(ℝ)) (M' := ℝ) (c := c) (x := x)
  have hfun : (fun p => c * g p) = (fun _ : M => c) * g := rfl
  rw [hfun]
  refine ⟨hc.mul hg, ?_⟩
  rw [mvfderiv_mul hc hg]
  simp only [smul_apply, smul_eq_mul, mvfderiv_const, smul_zero, h0, mul_zero, add_zero]

theorem mvfzero_det {G : M → Matrix ι ι ℝ} {x : M} {w : TangentSpace I x}
    (hG : ∀ i j, MDiffAt (fun p => G p i j) x)
    (h0 : ∀ i j, mvfderiv I (fun p => G p i j) x w = 0) :
    MDiffAt (fun p => (G p).det) x ∧ mvfderiv I (fun p => (G p).det) x w = 0 := by
  classical
  have hfun : (fun p => (G p).det) =
      fun p => ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ k, G p (σ k) k := by
    funext p
    rw [Matrix.det_apply]
    simp [Units.smul_def]
  rw [hfun]
  refine mvfzero_finset_sum (s := Finset.univ)
    (g := fun σ : Equiv.Perm ι => fun p => (Equiv.Perm.sign σ : ℝ) * ∏ k, G p (σ k) k) ?_ ?_
  · intro σ _
    obtain ⟨h1, h2⟩ := mvfzero_finset_prod (s := Finset.univ)
      (g := fun k => fun p => G p (σ k) k) (fun k _ => hG (σ k) k) (fun k _ => h0 (σ k) k)
    exact (mvfzero_const_mul _ h1 h2).1
  · intro σ _
    obtain ⟨h1, h2⟩ := mvfzero_finset_prod (s := Finset.univ)
      (g := fun k => fun p => G p (σ k) k) (fun k _ => hG (σ k) k) (fun k _ => h0 (σ k) k)
    exact (mvfzero_const_mul _ h1 h2).2

theorem mvfzero_adjugate {G : M → Matrix ι ι ℝ} {x : M} {w : TangentSpace I x}
    (hG : ∀ i j, MDiffAt (fun p => G p i j) x)
    (h0 : ∀ i j, mvfderiv I (fun p => G p i j) x w = 0) (i j : ι) :
    MDiffAt (fun p => (G p).adjugate i j) x ∧
      mvfderiv I (fun p => (G p).adjugate i j) x w = 0 := by
  classical
  have hfun : (fun p => (G p).adjugate i j) =
      fun p => ((G p).updateRow j (Pi.single i 1)).det := by
    funext p
    rw [Matrix.adjugate_apply]
  rw [hfun]
  have hentry : ∀ a b : ι,
      (fun p => ((G p).updateRow j (Pi.single i 1)) a b) =
        ((if a = j then fun _ : M => (Pi.single i (1 : ℝ) : ι → ℝ) b
          else fun p => G p a b) : M → ℝ) := by
    intro a b
    by_cases haj : a = j
    · rw [ite_eq_left haj, haj]
      funext p
      rw [Matrix.updateRow_self]
    · rw [ite_eq_right haj]
      funext p
      rw [Matrix.updateRow_ne haj]
  refine mvfzero_det (G := fun p => (G p).updateRow j (Pi.single i 1)) ?_ ?_
  · intro a b
    rw [hentry a b]
    by_cases haj : a = j
    · rw [ite_eq_left haj]
      exact mdifferentiableAt_const (I := I) (M := M) (I' := 𝓘(ℝ)) (M' := ℝ)
        (c := (Pi.single i (1 : ℝ) : ι → ℝ) b) (x := x)
    · rw [ite_eq_right haj]
      exact hG a b
  · intro a b
    rw [hentry a b]
    by_cases haj : a = j
    · rw [ite_eq_left haj]
      simp [mvfderiv_const]
    · rw [ite_eq_right haj]
      exact h0 a b

theorem mvfderiv_matrix_inv_eq_zero_of_entry_mvfderiv_eq_zero {G : M → Matrix ι ι ℝ} {x : M}
    {w : TangentSpace I x}
    (hG : ∀ i j, MDiffAt (fun p => G p i j) x)
    (h0 : ∀ i j, mvfderiv I (fun p => G p i j) x w = 0)
    (hdet : (G x).det ≠ 0) (i j : ι) :
    mvfderiv I (fun p => (G p)⁻¹ i j) x w = 0 := by
  classical
  obtain ⟨hDdiff, hD0⟩ := mvfzero_det hG h0
  obtain ⟨hAddiff, hA0⟩ := mvfzero_adjugate hG h0 i j
  have hev : ∀ᶠ p in 𝓝 x, (G p).det ≠ 0 := hDdiff.continuousAt.eventually_ne hdet
  have hinvdiff : MDiffAt (fun p => ((G p).det)⁻¹) x := hDdiff.inv hdet
  have hinv0 : mvfderiv I (fun p => ((G p).det)⁻¹) x w = 0 := by
    have hmem : (fun p => ((G p).det)⁻¹) * (fun p => (G p).det)
        =ᶠ[𝓝 x] (fun _ : M => (1 : ℝ)) := by
      filter_upwards [hev] with p hp
      exact inv_mul_cancel₀ hp
    have h1 : mvfderiv I ((fun p => ((G p).det)⁻¹) * fun p => (G p).det) x w = 0 := by
      rw [DifferentialGeometry.Analysis.mvfderiv_congr_of_eventuallyEq hmem]
      simp [mvfderiv_const]
    rw [mvfderiv_mul hinvdiff hDdiff] at h1
    simp only [add_apply, smul_apply, smul_eq_mul, hD0, mul_zero, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_left hdet
  have hfun : (fun p => (G p)⁻¹ i j) =
      (fun p => ((G p).det)⁻¹) * (fun p => (G p).adjugate i j) := by
    funext p
    rw [Matrix.inv_def]
    simp [Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [hfun, mvfderiv_mul hinvdiff hAddiff]
  simp only [add_apply, smul_apply, smul_eq_mul, hinv0, hA0, mul_zero, add_zero]

end ManifoldMatrixInverse

end DifferentialGeometry.Analysis

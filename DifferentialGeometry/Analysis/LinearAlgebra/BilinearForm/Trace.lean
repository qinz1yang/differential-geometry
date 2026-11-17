module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix

theorem bilin_eq_zero_of_nonpos_of_trace_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ V) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hs : ∀ v w, B v w = B w v) (hn : ∀ v, B v v ≤ 0)
    (ht : ∑ i, B (b i) (b i) = 0) : B = 0 := by
  classical
  have hd (i : ι) : B (b i) (b i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hn (b i))).mp ht i (Finset.mem_univ i)
  have hc (i j : ι) : B (b i) (b j) = 0 := by
    have hp := hn (b i + b j)
    have hm := hn (b i - b j)
    simp only [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply] at hp hm
    rw [hd i, hd j, hs (b j) (b i)] at hp hm
    linarith
  apply b.ext
  intro i
  apply b.ext
  intro j
  simpa only [LinearMap.zero_apply] using hc i j

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {F : Type*} [AddCommGroup F] [Module ℝ F]

private theorem exists_coeff_inv_gram_eq
    (gb : LinearMap.BilinForm ℝ F) (u e : ι → F)
    (hspan : ∀ k, e k ∈ Submodule.span ℝ (Set.range u))
    (hON : ∀ k l, gb (e k) (e l) = if k = l then 1 else 0) :
    ∃ C : Matrix ι ι ℝ, (∀ k, ∑ i, C k i • u i = e k) ∧
      (Matrix.of fun i j => gb (u i) (u j))⁻¹ = C.transpose * C := by
  choose C hC using fun k => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hspan k)
  let C' : Matrix ι ι ℝ := Matrix.of C
  let G : Matrix ι ι ℝ := Matrix.of fun i j => gb (u i) (u j)
  have hCGC : C' * (G * C'.transpose) = 1 := by
    ext k l
    have h := hON k l
    rw [← hC k, ← hC l] at h
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul] at h
    rw [Matrix.one_apply, ← h]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, C', G,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  refine ⟨C', fun k => hC k, ?_⟩
  have h1 : G * C'.transpose * C' = 1 := mul_eq_one_comm.mp hCGC
  exact Matrix.inv_eq_right_inv (by rw [← Matrix.mul_assoc]; exact h1)

theorem trace_inv_gram_mul_eq_sum_orthonormal
    (gb φ : LinearMap.BilinForm ℝ F) (u e : ι → F)
    (hspan : ∀ k, e k ∈ Submodule.span ℝ (Set.range u))
    (hON : ∀ k l, gb (e k) (e l) = if k = l then 1 else 0) :
    trace ((Matrix.of fun i j => gb (u i) (u j))⁻¹ * Matrix.of fun i j => φ (u i) (u j)) =
      ∑ k, φ (e k) (e k) := by
  obtain ⟨C, hC, hinv⟩ := exists_coeff_inv_gram_eq gb u e hspan hON
  rw [hinv, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hC k]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {Fa : Type*} [AddCommGroup Fa] [Module ℝ Fa]

omit [DecidableEq ι] in
private theorem index_sum_smul_left
    (Q : V → V → ℝ) (A : Submodule ℝ V)
    (hadd : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, Q (x + y) z = Q x z + Q y z)
    (hsmul : ∀ c : ℝ, ∀ x ∈ A, ∀ z ∈ A, Q (c • x) z = c * Q x z)
    (J : ι → V) (hJ : ∀ i, J i ∈ A) (c : ι → ℝ) {z : V} (hz : z ∈ A) :
    Q (∑ i, c i • J i) z = ∑ i, c i * Q (J i) z := by
  classical
  have hzero : Q 0 z = 0 := by
    have h := hsmul 0 z hz z hz
    rwa [zero_smul, zero_mul] at h
  suffices h : ∀ s : Finset ι, Q (∑ i ∈ s, c i • J i) z = ∑ i ∈ s, c i * Q (J i) z from
    h _
  intro s
  refine Finset.induction_on s ?_ ?_
  · simpa only [Finset.sum_empty] using hzero
  · intro i s hi ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      hadd _ (A.smul_mem _ (hJ i)) _ (A.sum_mem fun j _ => A.smul_mem _ (hJ j)) z hz,
      hsmul _ _ (hJ i) z hz, ih]

private theorem index_add_self
    (Q : V → V → ℝ) (A : Submodule ℝ V)
    (hadd : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, Q (x + y) z = Q x z + Q y z)
    (hsymm : ∀ x ∈ A, ∀ y ∈ A, Q x y = Q y x) {x y : V} (hx : x ∈ A) (hy : y ∈ A) :
    Q (x + y) (x + y) = Q x x + 2 * Q x y + Q y y := by
  have hxy := A.add_mem hx hy
  rw [hadd x hx y hy _ hxy, hsymm x hx _ hxy, hsymm y hy _ hxy, hadd x hx y hy x hx,
    hadd x hx y hy y hy, hsymm y hy x hx]
  ring

theorem trace_inv_gram_mul_boundary_le_sum_index
    (Q : V → V → ℝ) (A : Submodule ℝ V) (eva : V →ₗ[ℝ] Fa) (evb : V →ₗ[ℝ] F)
    (gb : LinearMap.BilinForm ℝ F) (Na : ι → Fa →ₗ[ℝ] ℝ)
    (Nb : ι → F →ₗ[ℝ] ℝ)
    (J W : ι → V)
    (hadd : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, Q (x + y) z = Q x z + Q y z)
    (hsmul : ∀ c : ℝ, ∀ x ∈ A, ∀ z ∈ A, Q (c • x) z = c * Q x z)
    (hsymm : ∀ x ∈ A, ∀ y ∈ A, Q x y = Q y x)
    (hbdry : ∀ i, ∀ x ∈ A, Q (J i) x = (1 / 2) * (Nb i (evb x) - Na i (eva x)))
    (hnonneg : ∀ x ∈ A, eva x = 0 → evb x = 0 → 0 ≤ Q x x)
    (hJ : ∀ i, J i ∈ A) (hW : ∀ k, W k ∈ A)
    (hJa : ∀ i, eva (J i) = 0) (hWa : ∀ k, eva (W k) = 0)
    (hspan : ∀ k, evb (W k) ∈ Submodule.span ℝ (Set.range fun i => evb (J i)))
    (hON : ∀ k l, gb (evb (W k)) (evb (W l)) = if k = l then 1 else 0) :
    trace ((Matrix.of fun i j => gb (evb (J i)) (evb (J j)))⁻¹ *
        Matrix.of fun i j => Nb i (evb (J j))) ≤ 2 * ∑ k, Q (W k) (W k) := by
  obtain ⟨C, hC, hinv⟩ :=
    exists_coeff_inv_gram_eq gb (fun i => evb (J i)) (fun k => evb (W k)) hspan hON
  let Jt : ι → V := fun k => ∑ i, C k i • J i
  have hJt : ∀ k, Jt k ∈ A := fun k => A.sum_mem fun i _ => A.smul_mem _ (hJ i)
  have hJtb : ∀ k, evb (Jt k) = evb (W k) := by
    intro k
    simp only [Jt, map_sum, map_smul]
    exact hC k
  have hJta : ∀ k, eva (Jt k) = 0 := by
    intro k
    simp only [Jt, map_sum, map_smul, hJa, smul_zero, Finset.sum_const_zero]
  have hQJ : ∀ i, ∀ x ∈ A, eva x = 0 → Q (J i) x = (1 / 2) * Nb i (evb x) := by
    intro i x hx hxa
    rw [hbdry i x hx, hxa, map_zero, sub_zero]
  have hdiag : ∀ k, (C * Matrix.of (fun i j => Nb i (evb (J j))) * C.transpose) k k =
      2 * Q (Jt k) (Jt k) := by
    intro k
    rw [index_sum_smul_left Q A hadd hsmul J hJ (C k) (hJt k)]
    simp only [hQJ _ _ (hJt k) (hJta k), Jt, map_sum, map_smul, smul_eq_mul, Finset.mul_sum,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hmin : ∀ k, Q (Jt k) (Jt k) ≤ Q (W k) (W k) := by
    intro k
    have hX : W k - Jt k ∈ A := A.sub_mem (hW k) (hJt k)
    have hXa : eva (W k - Jt k) = 0 := by rw [map_sub, hWa, hJta, sub_zero]
    have hXb : evb (W k - Jt k) = 0 := by rw [map_sub, hJtb, sub_self]
    have hcross : Q (Jt k) (W k - Jt k) = 0 := by
      rw [index_sum_smul_left Q A hadd hsmul J hJ (C k) hX]
      simp only [hQJ _ _ hX hXa, hXb, map_zero, mul_zero, Finset.sum_const_zero]
    have hexp := index_add_self Q A hadd hsymm (hJt k) hX
    rw [add_sub_cancel, hcross] at hexp
    have hnn := hnonneg _ hX hXa hXb
    linarith
  rw [hinv, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Matrix.diag_apply, hdiag k]
  linarith [hmin k]

end

module

public import DifferentialGeometry.Analysis.InnerProductSpace.Trace
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Analysis.LinearAlgebra.BilinearForm.Trace

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry

namespace SmoothRiemannianMetric

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

theorem abs_trace_le_of_sqrt_metric_bound
    (g : SmoothRiemannianMetric I N) (x : N)
    (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x) (c : ℝ)
    (hA : ∀ v, Real.sqrt (g.inner x (A v) (A v)) ≤ c * Real.sqrt (g.inner x v v)) :
    |LinearMap.trace ℝ (TangentSpace I x) A| ≤ (Module.finrank ℝ E : ℝ) * c := by
  classical
  have hfr : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  by_cases hdim : Module.finrank ℝ E = 0
  · have hsub : Subsingleton (TangentSpace I x) :=
      (Module.finrank_eq_zero_iff_of_free ℝ (TangentSpace I x)).mp (by rw [hfr]; exact hdim)
    have hA0 : A = 0 := by
      ext v
      exact @Subsingleton.elim _ hsub (A v) 0
    rw [hA0]
    simp [hdim]
  · have hpos : 0 < Module.finrank ℝ (TangentSpace I x) := by
      rw [hfr]
      exact Nat.pos_of_ne_zero hdim
    have hnt : Nontrivial (TangentSpace I x) :=
      (Module.finrank_pos_iff_of_free ℝ (TangentSpace I x)).mp hpos
    obtain ⟨v, hv⟩ := @exists_ne (TangentSpace I x) hnt 0
    have hgpos : 0 < Real.sqrt (g.inner x v v) :=
      Real.sqrt_pos.mpr (g.pos x v hv)
    have hcnonneg : 0 ≤ c := by
      by_contra hcneg
      have hneg : c * Real.sqrt (g.inner x v v) < 0 :=
        mul_neg_of_neg_of_pos (lt_of_not_ge hcneg) hgpos
      have hnonneg : 0 ≤ Real.sqrt (g.inner x (A v) (A v)) := Real.sqrt_nonneg _
      linarith only [hA v, hneg, hnonneg]
    have h := LinearMap.abs_trace_le_of_sqrt_apply_le_mul_sqrt_apply
      (g.inner x).toBilinForm
      (fun v w => by simpa only [ContinuousLinearMap.toBilinForm_apply] using g.symm x v w)
      (fun v hv => by simpa only [ContinuousLinearMap.toBilinForm_apply] using g.pos x v hv)
      A c hcnonneg (fun v => by
        simpa only [ContinuousLinearMap.toBilinForm_apply] using hA v)
    simpa only [hfr] using h

end SmoothRiemannianMetric

namespace Analysis.LinearAlgebra.TraceBound

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {F : Type*} [AddCommGroup F] [Module ℝ F]
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {Fa : Type*} [AddCommGroup Fa] [Module ℝ Fa]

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

theorem half_trace_inv_gram_mul_gramDeriv_le_sum_index
    (Q : V → V → ℝ) (A : Submodule ℝ V) (eva : V →ₗ[ℝ] Fa) (evb : V →ₗ[ℝ] F)
    (gb R : LinearMap.BilinForm ℝ F) (Na : ι → Fa →ₗ[ℝ] ℝ)
    (Nb : ι → F →ₗ[ℝ] ℝ)
    (J W : ι → V) {c : ℝ} (hc : 0 ≤ c)
    (hadd : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, Q (x + y) z = Q x z + Q y z)
    (hsmul : ∀ c : ℝ, ∀ x ∈ A, ∀ z ∈ A, Q (c • x) z = c * Q x z)
    (hsymm : ∀ x ∈ A, ∀ y ∈ A, Q x y = Q y x)
    (hbdry : ∀ i, ∀ x ∈ A, Q (J i) x = (1 / 2) * (Nb i (evb x) - Na i (eva x)))
    (hnonneg : ∀ x ∈ A, eva x = 0 → evb x = 0 → 0 ≤ Q x x)
    (hJ : ∀ i, J i ∈ A) (hW : ∀ k, W k ∈ A)
    (hJa : ∀ i, eva (J i) = 0) (hWa : ∀ k, eva (W k) = 0)
    (hspan : ∀ k, evb (W k) ∈ Submodule.span ℝ (Set.range fun i => evb (J i)))
    (hON : ∀ k l, gb (evb (W k)) (evb (W l)) = if k = l then 1 else 0) :
    (1 / 2) * trace ((Matrix.of fun i j => gb (evb (J i)) (evb (J j)))⁻¹ *
        (c • (Matrix.of (fun i j => Nb i (evb (J j))) +
            (Matrix.of fun i j => Nb i (evb (J j))).transpose) +
          (2 : ℝ) • Matrix.of fun i j => R (evb (J i)) (evb (J j)))) ≤
      2 * c * ∑ k, Q (W k) (W k) + ∑ k, R (evb (W k)) (evb (W k)) := by
  obtain ⟨C, -, hinv⟩ :=
    exists_coeff_inv_gram_eq gb (fun i => evb (J i)) (fun k => evb (W k)) hspan hON
  let N : Matrix ι ι ℝ := Matrix.of fun i j => Nb i (evb (J j))
  have hT : trace ((Matrix.of fun i j => gb (evb (J i)) (evb (J j)))⁻¹ * N.transpose) =
      trace ((Matrix.of fun i j => gb (evb (J i)) (evb (J j)))⁻¹ * N) := by
    rw [hinv, ← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.trace_mul_comm]
  have hmain := trace_inv_gram_mul_boundary_le_sum_index Q A eva evb gb Na Nb J W hadd hsmul
    hsymm hbdry hnonneg hJ hW hJa hWa hspan hON
  have hR := trace_inv_gram_mul_eq_sum_orthonormal gb R (fun i => evb (J i))
    (fun k => evb (W k)) hspan hON
  change (1 / 2) * trace ((Matrix.of fun i j => gb (evb (J i)) (evb (J j)))⁻¹ *
      (c • (N + N.transpose) + (2 : ℝ) • Matrix.of fun i j => R (evb (J i)) (evb (J j))))
    ≤ _
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add, hT, hR, smul_eq_mul, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hmain hc]

end Analysis.LinearAlgebra.TraceBound

end DifferentialGeometry

end

module

public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section

open scoped BigOperators

namespace DifferentialGeometry.TensorMetric

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private def coordCLM {n : ℕ} (b : Module.Basis (Fin n) ℝ V) (i : Fin n) : V →L[ℝ] ℝ :=
  (b.coord i).toContinuousLinearMap

private def chartMonomial {n s : ℕ} (b : Module.Basis (Fin n) ℝ V)
    (I : Fin s → Fin n) : ContinuousMultilinearMap ℝ (fun _ : Fin s => V) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin s) ℝ).compContinuousLinearMap
    (fun k : Fin s => coordCLM b (I k))

private lemma chartMonomial_apply {n s : ℕ} (b : Module.Basis (Fin n) ℝ V)
    (I : Fin s → Fin n) (v : Fin s → V) :
    chartMonomial (s := s) b I v = ∏ k : Fin s, b.coord (I k) (v k) := by
  rw [chartMonomial, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]
  rfl

private lemma chartMonomial_basis {n s : ℕ} (b : Module.Basis (Fin n) ℝ V)
    (I J : Fin s → Fin n) :
    chartMonomial (s := s) b I (fun k => b (J k)) = if I = J then 1 else 0 := by
  rw [chartMonomial_apply]
  by_cases hIJ : I = J
  · subst hIJ
    simp [Module.Basis.coord_apply]
  · rw [ite_eq_right hIJ]
    obtain ⟨k, hk⟩ : ∃ k : Fin s, I k ≠ J k := by
      by_contra h
      push Not at h
      exact hIJ (funext h)
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp [Ne.symm hk]

private def basisEvalMap {n s : ℕ} (b : Module.Basis (Fin n) ℝ V) :
    ContinuousMultilinearMap ℝ (fun _ : Fin s => V) ℝ →ₗ[ℝ]
      ((Fin s → Fin n) → ℝ) where
  toFun T I := T (fun i => b (I i))
  map_add' T T' := by
    funext I
    simp
  map_smul' c T := by
    funext I
    simp

private def basisExpansionMap {n s : ℕ} (b : Module.Basis (Fin n) ℝ V) :
    ((Fin s → Fin n) → ℝ) →ₗ[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin s => V) ℝ where
  toFun f := ∑ I : Fin s → Fin n, f I • chartMonomial (s := s) b I
  map_add' f g := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    rfl

private lemma basisEvalMap_expansion {n s : ℕ} (b : Module.Basis (Fin n) ℝ V)
    (f : (Fin s → Fin n) → ℝ) :
    basisEvalMap (s := s) b (basisExpansionMap (s := s) b f) = f := by
  funext J
  simp only [basisEvalMap, basisExpansionMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_apply]
  have hterm : ∀ I : Fin s → Fin n,
      (f I • chartMonomial (s := s) b I) (fun i => b (J i)) =
        f I * (if I = J then 1 else 0) := by
    intro I
    rw [smul_apply, smul_eq_mul, chartMonomial_basis]
  rw [Finset.sum_congr rfl (fun I _ => hterm I)]
  rw [Finset.sum_eq_single J]
  · simp
  · intro I _ hIJ
    simp [hIJ]
  · intro hJ
    exact (hJ (Finset.mem_univ J)).elim

omit [FiniteDimensional ℝ V] in
private lemma basisEvalMap_injective {n s : ℕ} (b : Module.Basis (Fin n) ℝ V) :
    Function.Injective (basisEvalMap (s := s) b) := by
  intro T T' h
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  refine Module.Basis.ext_multilinear (fun _ : Fin s => b) ?_
  intro J
  have hJ := congrFun h J
  simpa [basisEvalMap] using hJ

private lemma basisEvalMap_surjective {n s : ℕ} (b : Module.Basis (Fin n) ℝ V) :
    Function.Surjective (basisEvalMap (s := s) b) := by
  intro f
  exact ⟨basisExpansionMap (s := s) b f, basisEvalMap_expansion b f⟩

private def basisEvalEquiv {n s : ℕ} (b : Module.Basis (Fin n) ℝ V) :
    ContinuousMultilinearMap ℝ (fun _ : Fin s => V) ℝ ≃ₗ[ℝ]
      ((Fin s → Fin n) → ℝ) :=
  LinearEquiv.ofBijective (basisEvalMap (s := s) b)
    ⟨basisEvalMap_injective b, basisEvalMap_surjective b⟩

theorem fiberNormSq_le_sum_component_sq {n : ℕ} (b : Module.Basis (Fin n) ℝ V) (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ T : ContinuousMultilinearMap ℝ (fun _ : Fin s => V) ℝ,
        ‖T‖ ^ 2 ≤ C * ∑ I : Fin s → Fin n, (T (fun i => b (I i))) ^ 2 := by
  classical
  let K : ℝ := ∑ I : Fin s → Fin n, ‖chartMonomial (s := s) b I‖
  have hK_nn : 0 ≤ K :=
    Finset.sum_nonneg (fun I _ => norm_nonneg _)
  have hmono_le : ∀ I : Fin s → Fin n, ‖chartMonomial (s := s) b I‖ ≤ K := by
    intro I
    exact Finset.single_le_sum (fun J _ => norm_nonneg _) (Finset.mem_univ I)
  refine ⟨K ^ 2 * (Fintype.card (Fin s → Fin n) : ℝ) + 1, by positivity, ?_⟩
  intro T
  have hexp : basisExpansionMap (s := s) b (basisEvalMap (s := s) b T) = T :=
    basisEvalMap_injective b (by rw [basisEvalMap_expansion])
  have hT_bound : ‖T‖ ≤ K * ∑ I : Fin s → Fin n, ‖T (fun i => b (I i))‖ := by
    have hT_eq : ‖T‖ = ‖basisExpansionMap (s := s) b (basisEvalMap (s := s) b T)‖ := by
      rw [hexp]
    rw [hT_eq]
    simp only [basisExpansionMap, LinearMap.coe_mk, AddHom.coe_mk, basisEvalMap]
    calc ‖∑ I : Fin s → Fin n,
          T (fun i => b (I i)) • chartMonomial (s := s) b I‖ ≤
          ∑ I : Fin s → Fin n, ‖T (fun i => b (I i)) • chartMonomial (s := s) b I‖ :=
        norm_sum_le _ _
      _ = ∑ I : Fin s → Fin n,
            ‖T (fun i => b (I i))‖ * ‖chartMonomial (s := s) b I‖ := by
        refine Finset.sum_congr rfl (fun I _ => ?_)
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ I : Fin s → Fin n, ‖T (fun i => b (I i))‖ * K := by
        refine Finset.sum_le_sum (fun I _ => ?_)
        exact mul_le_mul_of_nonneg_left (hmono_le I) (norm_nonneg _)
      _ = K * ∑ I : Fin s → Fin n, ‖T (fun i => b (I i))‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun I _ => ?_)
        ring
  have hS_nn : 0 ≤ ∑ I : Fin s → Fin n, ‖T (fun i => b (I i))‖ :=
    Finset.sum_nonneg (fun I _ => norm_nonneg _)
  have hT_sq : ‖T‖ ^ 2 ≤
      K ^ 2 * (∑ I : Fin s → Fin n, ‖T (fun i => b (I i))‖) ^ 2 := by
    rw [← mul_pow]
    rw [sq_le_sq]
    rw [abs_of_nonneg (norm_nonneg T), abs_of_nonneg (mul_nonneg hK_nn hS_nn)]
    calc ‖T‖ ≤ K * ∑ I : Fin s → Fin n, ‖T (fun i => b (I i))‖ := hT_bound
      _ = K * ∑ I : Fin s → Fin n, ‖T (fun i => b (I i))‖ := rfl
  have hCS : (∑ I : Fin s → Fin n, ‖T (fun i => b (I i))‖) ^ 2 ≤
      (Fintype.card (Fin s → Fin n) : ℝ) *
        ∑ I : Fin s → Fin n, ‖T (fun i => b (I i))‖ ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset (Fin s → Fin n)))
      (f := fun I => ‖T (fun i => b (I i))‖)
  have hKsq_nn : 0 ≤ K ^ 2 := sq_nonneg _
  have h_right : K ^ 2 * (∑ I : Fin s → Fin n, ‖T (fun i => b (I i))‖) ^ 2 ≤
      K ^ 2 * ((Fintype.card (Fin s → Fin n) : ℝ) *
        ∑ I : Fin s → Fin n, ‖T (fun i => b (I i))‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hCS hKsq_nn
  have hsum_eq : ∑ I : Fin s → Fin n, ‖T (fun i => b (I i))‖ ^ 2 =
      ∑ I : Fin s → Fin n, (T (fun i => b (I i))) ^ 2 := by
    refine Finset.sum_congr rfl (fun I _ => ?_)
    rw [Real.norm_eq_abs, sq_abs]
  calc ‖T‖ ^ 2 ≤ K ^ 2 * (∑ I : Fin s → Fin n,
        ‖T (fun i => b (I i))‖) ^ 2 := hT_sq
    _ ≤ K ^ 2 * ((Fintype.card (Fin s → Fin n) : ℝ) *
          ∑ I : Fin s → Fin n, ‖T (fun i => b (I i))‖ ^ 2) := h_right
    _ = (K ^ 2 * (Fintype.card (Fin s → Fin n) : ℝ)) *
          ∑ I : Fin s → Fin n, (T (fun i => b (I i))) ^ 2 := by
      rw [hsum_eq]
      ring
    _ ≤ (K ^ 2 * (Fintype.card (Fin s → Fin n) : ℝ) + 1) *
          ∑ I : Fin s → Fin n, (T (fun i => b (I i))) ^ 2 := by
      have hsum_nn : 0 ≤ ∑ I : Fin s → Fin n, (T (fun i => b (I i))) ^ 2 :=
        Finset.sum_nonneg (fun I _ => sq_nonneg _)
      have hle : K ^ 2 * (Fintype.card (Fin s → Fin n) : ℝ) ≤
          K ^ 2 * (Fintype.card (Fin s → Fin n) : ℝ) + 1 := by linarith
      exact mul_le_mul_of_nonneg_right hle hsum_nn

end DifferentialGeometry.TensorMetric

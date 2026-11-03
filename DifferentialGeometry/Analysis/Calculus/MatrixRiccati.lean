module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix.Norms.Operator BigOperators

namespace DifferentialGeometry
namespace Analysis

variable {n : Type*} [DecidableEq n]

omit [DecidableEq n] in
theorem hasDerivAt_matrix
    [Finite n]
    (A : ℝ → Matrix n n ℝ) (A' : Matrix n n ℝ) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) t) :
    HasDerivAt A A' t := by
  let : Fintype n := Fintype.ofFinite n
  exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => hA i j

variable [Fintype n]

omit [DecidableEq n] in
theorem hasDerivAt_trace
    (A : ℝ → Matrix n n ℝ) (A' : Matrix n n ℝ) (t : ℝ)
    (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s => trace (A s)) (trace A') t := by
  simpa only [trace, Matrix.diag_apply] using
    (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) i)

omit [DecidableEq n] in
theorem hasDerivWithinAt_trace
    (A : ℝ → Matrix n n ℝ) (A' : Matrix n n ℝ) (J : Set ℝ) (t : ℝ)
    (hA : HasDerivWithinAt A A' J t) :
    HasDerivWithinAt (fun s => trace (A s)) (trace A') J t := by
  simpa only [trace, Matrix.diag_apply] using
    (HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hA i) i)

omit [Fintype n] [DecidableEq n] in
theorem hasDerivWithinAt_matrix
    [Finite n]
    (A : ℝ → Matrix n n ℝ) (A' : Matrix n n ℝ) (J : Set ℝ) (t : ℝ)
    (hA : ∀ i j, HasDerivWithinAt (fun s => A s i j) (A' i j) J t) :
    HasDerivWithinAt A A' J t := by
  let : Fintype n := Fintype.ofFinite n
  exact hasDerivWithinAt_pi.mpr fun i => hasDerivWithinAt_pi.mpr fun j => hA i j

theorem hasDerivWithinAt_trace_mul {ι : Type*} [Fintype ι]
    (B T : ℝ → Matrix ι ι ℝ) (Bdot Tdot : Matrix ι ι ℝ)
    (J : Set ℝ) (t : ℝ)
    (hB : HasDerivWithinAt B Bdot J t)
    (hT : HasDerivWithinAt T Tdot J t) :
    HasDerivWithinAt (fun s => (B s * T s).trace)
      ((Bdot * T t + B t * Tdot).trace) J t := by
  classical
  have h := hB.mul hT
  have htrace := hasDerivWithinAt_trace (B * T)
    (Bdot * T t + B t * Tdot) J t h
  simpa only [Pi.mul_apply] using htrace

theorem hasDerivAt_inv_mul
    (G B : ℝ → Matrix n n ℝ) (G' B' : Matrix n n ℝ) (t : ℝ)
    (hG : HasDerivAt G G' t) (hB : HasDerivAt B B' t)
    (hunit : IsUnit (G t)) :
    HasDerivAt (fun s => (G s)⁻¹ * B s)
      (-((G t)⁻¹ * G' * (G t)⁻¹) * B t + (G t)⁻¹ * B') t := by
  obtain ⟨u, hu⟩ := hunit
  have hinvF :
      HasFDerivAt (Ring.inverse : Matrix n n ℝ → Matrix n n ℝ)
        (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ)
          (↑u⁻¹ : Matrix n n ℝ) (↑u⁻¹ : Matrix n n ℝ)) (G t) := by
    rw [← hu]
    exact hasFDerivAt_ringInverse u
  have hinv :
      HasDerivAt (fun s => Ring.inverse (G s))
        (-((G t)⁻¹ * G' * (G t)⁻¹)) t := by
    simpa [Function.comp_def, hu, ContinuousLinearMap.mulLeftRight_apply,
      Matrix.nonsing_inv_eq_ringInverse] using! hinvF.comp_hasDerivAt t hG
  simpa [Matrix.nonsing_inv_eq_ringInverse, Matrix.mul_assoc] using! hinv.mul hB

theorem trace_inv_mul_conj
    (G A : Matrix n n ℝ) (hdet : IsUnit G.det) :
    trace (G⁻¹ * (A * G)) = trace A := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle,
    Matrix.mul_nonsing_inv G hdet, Matrix.one_mul]

theorem trace_sq_le_mul
    (A : Matrix n n ℝ) (hA : A.IsSymm) :
    (trace A) ^ 2 ≤ (Fintype.card n : ℝ) * trace (A ^ 2) := by
  have hdiag :
      (∑ i : n, A i i) ^ 2 ≤
        (Fintype.card n : ℝ) * ∑ i : n, (A i i) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (α := ℝ)
      (s := (Finset.univ : Finset n)) (f := fun i => A i i)
    simpa [Finset.card_univ] using h
  have hrow (i : n) : (A i i) ^ 2 ≤ ∑ j : n, (A i j) ^ 2 := by
    exact Finset.single_le_sum (fun j _ => sq_nonneg (A i j)) (Finset.mem_univ i)
  have hsum : ∑ i : n, (A i i) ^ 2 ≤ ∑ i : n, ∑ j : n, (A i j) ^ 2 :=
    Finset.sum_le_sum fun i _ => hrow i
  have hcard : (0 : ℝ) ≤ Fintype.card n := by positivity
  have htraceSq : trace (A ^ 2) = ∑ i : n, ∑ j : n, (A i j) ^ 2 := by
    simp only [trace, Matrix.diag_apply, pow_two, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hA.apply i j]
  rw [trace, htraceSq]
  exact hdiag.trans (mul_le_mul_of_nonneg_left hsum hcard)

theorem trace_sq_eq_iff
    [Nonempty n] (A : Matrix n n ℝ) (hA : A.IsSymm) :
    (trace A) ^ 2 = (Fintype.card n : ℝ) * trace (A ^ 2) ↔
      A = (trace A / (Fintype.card n : ℝ)) • (1 : Matrix n n ℝ) := by
  let N : ℝ := Fintype.card n
  have hNpos : 0 < N := by positivity
  have hdiag :
      (∑ i : n, A i i) ^ 2 ≤ N * ∑ i : n, (A i i) ^ 2 := by
    simpa [N, Finset.card_univ] using
      (sq_sum_le_card_mul_sum_sq (α := ℝ)
        (s := (Finset.univ : Finset n)) (f := fun i => A i i))
  have hrow (i : n) : (A i i) ^ 2 ≤ ∑ j : n, (A i j) ^ 2 := by
    exact Finset.single_le_sum (fun j _ => sq_nonneg (A i j)) (Finset.mem_univ i)
  have hsum : ∑ i : n, (A i i) ^ 2 ≤ ∑ i : n, ∑ j : n, (A i j) ^ 2 :=
    Finset.sum_le_sum fun i _ => hrow i
  have htraceSq : trace (A ^ 2) = ∑ i : n, ∑ j : n, (A i j) ^ 2 := by
    simp only [trace, Matrix.diag_apply, pow_two, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hA.apply i j]
  constructor
  · intro heq
    have heq' :
        (∑ i : n, A i i) ^ 2 = N * ∑ i : n, ∑ j : n, (A i j) ^ 2 := by
      rw [htraceSq] at heq
      simpa only [trace, Matrix.diag_apply, N] using heq
    have hdiag_eq :
        (∑ i : n, A i i) ^ 2 = N * ∑ i : n, (A i i) ^ 2 := by
      apply le_antisymm hdiag
      calc
        N * ∑ i : n, (A i i) ^ 2 ≤ N * ∑ i : n, ∑ j : n, (A i j) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum hNpos.le
        _ = (∑ i : n, A i i) ^ 2 := heq'.symm
    have hsum_eq :
        ∑ i : n, (A i i) ^ 2 = ∑ i : n, ∑ j : n, (A i j) ^ 2 := by
      apply (mul_left_cancel₀ hNpos.ne')
      rw [← hdiag_eq, heq']
    have hrow_eq (i : n) : (A i i) ^ 2 = ∑ j : n, (A i j) ^ 2 :=
      (Finset.sum_eq_sum_iff_of_le fun i _ => hrow i).mp hsum_eq i (Finset.mem_univ i)
    let μ : ℝ := trace A / N
    have hvar : ∑ i : n, (A i i - μ) ^ 2 = 0 := by
      have hdiag_eq' : (trace A) ^ 2 = N * ∑ i : n, (A i i) ^ 2 := by
        simpa only [trace, Matrix.diag_apply] using hdiag_eq
      simp_rw [show ∀ i : n, (A i i - μ) ^ 2 =
          (A i i) ^ 2 - (2 * μ) * A i i + μ ^ 2 by intro i; ring]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [μ]
      rw [show ∑ i : n, A i i = trace A by rfl]
      field_simp
      nlinarith
    have hdiag_val (i : n) : A i i = μ := by
      have hi : (A i i - μ) ^ 2 = 0 := by
        simpa using congr_fun ((Fintype.sum_eq_zero_iff_of_nonneg
          (fun j => sq_nonneg (A j j - μ))).mp hvar) i
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
    have hoff (i j : n) (hij : i ≠ j) : A i j = 0 := by
      have hle : ∀ k ∈ (Finset.univ : Finset n),
          (if k = i then (A i i) ^ 2 else 0) ≤ (A i k) ^ 2 := by
        intro k _
        by_cases hki : k = i
        · subst k
          simp
        · simp [hki, sq_nonneg]
      have hpoint := (Finset.sum_eq_sum_iff_of_le hle).mp (by
        simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hrow_eq i) j
        (Finset.mem_univ j)
      have hsquare : (A i j) ^ 2 = 0 := by simpa [hij.symm] using hpoint.symm
      exact sq_eq_zero_iff.mp hsquare
    ext i j
    by_cases hij : i = j
    · subst j
      simp [hdiag_val i, μ, N]
    · simp [hij, hoff i j hij]
  · intro hscalar
    rw [hscalar]
    simp only [Matrix.trace_smul, Matrix.trace_one, pow_two, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_eq_mul]
    field_simp [show (Fintype.card n : ℝ) ≠ 0 by positivity]

theorem trace_mul_evolution_eq {ι : Type*} [Fintype ι]
    (G A L C : Matrix ι ι ℝ) :
    2 * trace ((L - 2 • C - 2 • (A * G * A)) * G * A * G) +
      2 * trace (A * (2 • (G * A * G)) * A * G) =
    2 * trace (L * G * A * G) - 4 * trace (C * G * A * G) := by
  simp only [Matrix.mul_assoc]
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_sub, Matrix.trace_smul]
  have h : A * (G * A) * (G * (A * G)) =
      A * (G * (A * G) * (A * G)) := by
    noncomm_ring
  rw [h]
  ring


private theorem trace_mul_of_symm_right {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (R : ι → ι → ℝ) (hR : ∀ i j, R i j = R j i) :
    (M * Matrix.of R).trace = ∑ i : ι, ∑ j : ι, M i j * R i j := by
  simp only [Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.of_apply]
  rw [hR j i]

private theorem trace_of_mul_of_symm_left {ι : Type*} [Fintype ι]
    (A : ι → ι → ℝ) (M : Matrix ι ι ℝ) (hA : ∀ i j, A i j = A j i) :
    (Matrix.of A * M).trace = ∑ i : ι, ∑ j : ι, A i j * M i j := by
  simp only [Matrix.trace]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.of_apply]
  rw [hA j i]

private theorem trace_mul_evolution_entry
    {ι : Type*} [Fintype ι] (G A L C : Matrix ι ι ℝ)
    (hG : G.IsSymm) (hA : A.IsSymm) :
    let R : Matrix ι ι ℝ := G * A * G
    let Q : Matrix ι ι ℝ := A * G * A
    let B : Matrix ι ι ℝ := L - 2 • C - 2 • Q
    let M : Matrix ι ι ℝ := 2 • (R * A * G) + 2 • (G * A * R) + G * B * G
    (∑ i : ι, ∑ j : ι, B i j * R i j) +
        (∑ i : ι, ∑ j : ι, A i j * M i j) =
      2 * (∑ i : ι, ∑ j : ι, L i j * R i j) -
        4 * (∑ i : ι, ∑ j : ι, C i j * R i j) := by
  let R : Matrix ι ι ℝ := G * A * G
  let Q : Matrix ι ι ℝ := A * G * A
  let B : Matrix ι ι ℝ := L - 2 • C - 2 • Q
  let M : Matrix ι ι ℝ := 2 • (R * A * G) + 2 • (G * A * R) + G * B * G
  change (∑ i : ι, ∑ j : ι, B i j * R i j) +
      (∑ i : ι, ∑ j : ι, A i j * M i j) =
    2 * (∑ i : ι, ∑ j : ι, L i j * R i j) -
      4 * (∑ i : ι, ∑ j : ι, C i j * R i j)
  have hRsymm : R.IsSymm := by
    dsimp only [R]
    change (G * A * G)ᵀ = G * A * G
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hG.eq, hA.eq]
    noncomm_ring
  have hRfun : ∀ i j, R i j = R j i := fun i j => (hRsymm.apply i j).symm
  have hAfun : ∀ i j, A i j = A j i := fun i j => (hA.apply i j).symm
  have h1 : (∑ i : ι, ∑ j : ι, B i j * R i j) = (B * R).trace :=
    (trace_mul_of_symm_right B (fun i j => R i j) hRfun).symm
  have h2 : (∑ i : ι, ∑ j : ι, A i j * M i j) = (A * M).trace :=
    (trace_of_mul_of_symm_left (fun i j => A i j) M hAfun).symm
  have hMexp : A * M = 2 • (A * (R * A * G)) + 2 • (A * (G * A * R)) +
      A * (G * B * G) := by
    dsimp only [M]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
  have hsmul : (A * (2 • R) * A * G).trace = 2 * (A * R * A * G).trace := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul]
    norm_num
  have hcomm : A * (G * A * R) = A * R * A * G := by
    dsimp only [R]
    noncomm_ring
  have hcyc : (A * (G * B * G)).trace = (B * R).trace := by
    rw [show A * (G * B * G) = (A * G) * (B * G) by noncomm_ring]
    rw [Matrix.trace_mul_comm]
    congr 1
    dsimp only [R]
    noncomm_ring
  have hassoc : A * (R * A * G) = A * R * A * G := by
    noncomm_ring
  have h3 : (A * M).trace = (B * R).trace + 2 * (A * (2 • R) * A * G).trace := by
    rw [hMexp]
    simp only [Matrix.trace_add, Matrix.trace_smul]
    rw [hassoc, hcomm, hcyc, hsmul]
    simp only [nsmul_eq_mul]
    ring
  have hmain : 2 * (B * R).trace + 2 * (A * (2 • R) * A * G).trace =
      2 * (L * R).trace - 4 * (C * R).trace := by
    dsimp only [B, Q, R]
    simpa only [Matrix.mul_assoc] using
      (DifferentialGeometry.Analysis.trace_mul_evolution_eq G A L C)
  have hL : (L * R).trace = ∑ i : ι, ∑ j : ι, L i j * R i j :=
    trace_mul_of_symm_right L (fun i j => R i j) hRfun
  have hC : (C * R).trace = ∑ i : ι, ∑ j : ι, C i j * R i j :=
    trace_mul_of_symm_right C (fun i j => R i j) hRfun
  rw [h1, h2, h3, ← hL, ← hC]
  linarith

private theorem matrix_evolution_summand
    {ι : Type*} [Fintype ι] (G A B R : Matrix ι ι ℝ)
    (hG : G.IsSymm) (hR : R.IsSymm) (i j : ι) :
    (2 • (R * A * G) + 2 • (G * A * R) + G * B * G) i j =
      ∑ a : ι, ∑ b : ι,
        (2 * R i a * G j b * A a b +
          G i a * (2 * R j b) * A a b + G i a * G j b * B a b) := by
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    nsmul_eq_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
  norm_num
  have h1 : (∑ x : ι, ∑ x_1 : ι,
      2 * (R i x_1 * A x_1 x * G x j)) =
      (∑ x : ι, ∑ x_1 : ι,
        2 * R i x * G j x_1 * A x x_1) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [(hG.apply b j).symm]
    ring
  have h2 : (∑ x : ι, ∑ x_1 : ι,
      2 * (G i x_1 * A x_1 x * R x j)) =
      (∑ x : ι, ∑ x_1 : ι,
        G i x * (2 * R j x_1) * A x x_1) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [(hR.apply b j).symm]
    ring
  have h3 : (∑ j_1 : ι, ∑ i_1 : ι,
      G i i_1 * B i_1 j_1 * G j_1 j) =
      (∑ x : ι, ∑ x_1 : ι,
        G i x * G j x_1 * B x x_1) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [(hG.apply b j).symm]
    ring
  rw [h1, h2, h3]

theorem trace_mul_evolution_eq_sum {ι : Type*} [Fintype ι]
    (G A L C : Matrix ι ι ℝ)
    (hG : G.IsSymm) (hA : A.IsSymm) :
    (∑ i : ι, ∑ j : ι,
        (L - 2 • C - 2 • (A * G * A)) i j * (G * A * G) i j) +
      (∑ i : ι, ∑ j : ι, A i j *
        (∑ a : ι, ∑ b : ι,
          (2 * (G * A * G) i a * G j b * A a b +
            G i a * (2 * (G * A * G) j b) * A a b +
              G i a * G j b * (L - 2 • C - 2 • (A * G * A)) a b))) =
      2 * (∑ i : ι, ∑ j : ι, L i j * (G * A * G) i j) -
        4 * (∑ i : ι, ∑ j : ι, C i j * (G * A * G) i j) := by
  let R : Matrix ι ι ℝ := G * A * G
  have hR : R.IsSymm := by
    dsimp only [R]
    change (G * A * G)ᵀ = G * A * G
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hG.eq, hA.eq]
    noncomm_ring
  have h := trace_mul_evolution_entry G A L C hG hA
  dsimp only at h
  rw [← h]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [matrix_evolution_summand G A (L - 2 • C - 2 • (A * G * A))
    (G * A * G) hG hR i j]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable def metricGram (g : InnerProductSpace.Core ℝ V) :
    Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
  Matrix.of fun i j => g.inner (Module.finBasis ℝ V i) (Module.finBasis ℝ V j)

omit [FiniteDimensional ℝ V] in
private theorem inner_symm (g : InnerProductSpace.Core ℝ V) (x y : V) :
    g.inner x y = g.inner y x := by
  have h := g.conj_inner_symm y x
  simpa using h

omit [FiniteDimensional ℝ V] in
private theorem inner_sum_left {ι : Type*} (g : InnerProductSpace.Core ℝ V)
    (s : Finset ι) (f : ι → V) (y : V) :
    g.inner (∑ i ∈ s, f i) y = ∑ i ∈ s, g.inner (f i) y := by
  let F : V →+ ℝ :=
    { toFun := fun x => g.inner x y
      map_zero' := by
        have h := g.add_left (0 : V) 0 y
        simp only [add_zero] at h
        linarith
      map_add' := fun x z => g.add_left x z y }
  exact map_sum F f s

omit [FiniteDimensional ℝ V] in
private theorem inner_sum_right {ι : Type*} (g : InnerProductSpace.Core ℝ V)
    (s : Finset ι) (x : V) (f : ι → V) :
    g.inner x (∑ i ∈ s, f i) = ∑ i ∈ s, g.inner x (f i) := by
  let F : V →+ ℝ :=
    { toFun := fun y => g.inner x y
      map_zero' := by
        have h0 : g.inner (0 : V) x = 0 := by
          have h := g.add_left (0 : V) 0 x
          simp only [add_zero] at h
          linarith
        simpa [inner_symm g x 0] using h0
      map_add' := fun y z => by
        rw [inner_symm g x (y + z), g.add_left y z x,
          inner_symm g y x, inner_symm g z x] }
  exact map_sum F f s

omit [FiniteDimensional ℝ V] in
private theorem inner_smul_right (g : InnerProductSpace.Core ℝ V)
    (x y : V) (r : ℝ) :
    g.inner x (r • y) = r * g.inner x y := by
  calc
    g.inner x (r • y) = g.inner (r • y) x := inner_symm g _ _
    _ = r * g.inner y x := by
      simpa using g.smul_left y x r
    _ = r * g.inner x y := by
      rw [inner_symm g y x]

private theorem metricGram_isUnit (g : InnerProductSpace.Core ℝ V) :
    IsUnit (metricGram g) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  let z : Fin (Module.finrank ℝ V) → ℝ := x - y
  have hz : (metricGram g) *ᵥ z = 0 := by
    simp [z, Matrix.mulVec_sub, hxy]
  have hzcoord (i : Fin (Module.finrank ℝ V)) :
      ∑ j, metricGram g i j * z j = 0 := by
    have := congrFun hz i
    simpa [Matrix.mulVec, dotProduct] using this
  let w : V := ∑ i, z i • Module.finBasis ℝ V i
  have hinner (i : Fin (Module.finrank ℝ V)) :
      g.inner w (Module.finBasis ℝ V i) = 0 := by
    calc
      g.inner w (Module.finBasis ℝ V i) =
          ∑ j, g.inner (z j • Module.finBasis ℝ V j)
            (Module.finBasis ℝ V i) := by
        rw [show w = ∑ j, z j • Module.finBasis ℝ V j by rfl]
        exact inner_sum_left g Finset.univ _ _
      _ = ∑ j, z j * g.inner (Module.finBasis ℝ V j)
            (Module.finBasis ℝ V i) := by
        apply Finset.sum_congr rfl
        intro j _
        simpa using g.smul_left (Module.finBasis ℝ V j) (Module.finBasis ℝ V i) (z j)
      _ = ∑ j, metricGram g i j * z j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [inner_symm g (Module.finBasis ℝ V j) (Module.finBasis ℝ V i)]
        simp [metricGram]
        ring
      _ = 0 := hzcoord i
  have hw : w = 0 := by
    apply g.definite
    calc
      g.inner w w = ∑ i, g.inner w (z i • Module.finBasis ℝ V i) := by
        rw [show w = ∑ i, z i • Module.finBasis ℝ V i by rfl]
        exact inner_sum_right g Finset.univ w _
      _ = ∑ i, z i * g.inner w (Module.finBasis ℝ V i) := by
        apply Finset.sum_congr rfl
        intro i _
        exact inner_smul_right g w (Module.finBasis ℝ V i) (z i)
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [hinner i, mul_zero]
  have hzsum : ∑ i, z i • Module.finBasis ℝ V i = 0 := by
    simpa [w] using hw
  have hz0 : ∀ i, z i = 0 :=
    (Fintype.linearIndependent_iff.mp (Module.finBasis ℝ V).linearIndependent) z hzsum
  have hzfun : z = 0 := funext hz0
  exact sub_eq_zero.mp hzfun

private theorem metricGram_isSymm (g : InnerProductSpace.Core ℝ V) :
    (metricGram g).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  exact inner_symm g (Module.finBasis ℝ V j) (Module.finBasis ℝ V i)

noncomputable def metricTracePair
    (g : InnerProductSpace.Core ℝ V) (T : V →L[ℝ] V →L[ℝ] ℝ) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ V), ∑ j : Fin (Module.finrank ℝ V),
    (metricGram g)⁻¹ i j *
      T (Module.finBasis ℝ V i) (Module.finBasis ℝ V j)

noncomputable def metricBilinInner
    (g : InnerProductSpace.Core ℝ V)
    (A B : V →L[ℝ] V →L[ℝ] ℝ) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ V), ∑ j : Fin (Module.finrank ℝ V),
    ∑ k : Fin (Module.finrank ℝ V), ∑ l : Fin (Module.finrank ℝ V),
      (metricGram g)⁻¹ i k * (metricGram g)⁻¹ j l *
        A (Module.finBasis ℝ V i) (Module.finBasis ℝ V j) *
          B (Module.finBasis ℝ V k) (Module.finBasis ℝ V l)

theorem trace_inv_mul_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    (G A B : Matrix n n ℝ) (hG : G.IsSymm) :
    (G⁻¹ * A * G⁻¹ * Bᵀ).trace =
      ∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n,
        G⁻¹ i k * G⁻¹ j l * A i j * B k l := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  simp only [← Finset.sum_product']
  let e : n × n × n × n ≃ n × n × n × n :=
    { toFun := fun p => (p.2.2.2, p.2.2.1, p.1, p.2.1)
      invFun := fun p => (p.2.2.1, p.2.2.2, p.2.1, p.1)
      left_inv := by rintro ⟨i, j, k, l⟩; rfl
      right_inv := by rintro ⟨i, j, k, l⟩; rfl }
  apply Finset.sum_equiv e
  · intro p
    simp [e]
  · intro p _
    change G⁻¹ p.1 p.2.2.2 * A p.2.2.2 p.2.2.1 * G⁻¹ p.2.2.1 p.2.1 * B p.1 p.2.1 =
      G⁻¹ p.2.2.2 p.1 * G⁻¹ p.2.2.1 p.2.1 * A p.2.2.2 p.2.2.1 * B p.1 p.2.1
    rw [(hG.inv.apply p.1 p.2.2.2).symm]
    ring

theorem hasDerivAt_metricTrace
    (g : ℝ → InnerProductSpace.Core ℝ V)
    (T : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (g' T' : V →L[ℝ] V →L[ℝ] ℝ) (t : ℝ)
    (hg : ∀ v w, HasDerivAt (fun s => (g s).inner v w) (g' v w) t)
    (hT : ∀ v w, HasDerivAt (fun s => T s v w) (T' v w) t) :
    HasDerivAt (fun s => metricTracePair (g s) (T s))
      (metricTracePair (g t) T' - metricBilinInner (g t) g' (T t)) t := by
  let b := Module.finBasis ℝ V
  let G : ℝ → Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
    fun s => metricGram (g s)
  let M : ℝ → Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
    fun s => Matrix.of fun i j => T s (b j) (b i)
  let G' : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
    Matrix.of fun i j => g' (b i) (b j)
  let M' : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
    Matrix.of fun i j => T' (b j) (b i)
  have hG : HasDerivAt G G' t := by
    apply hasDerivAt_matrix
    intro i j
    simpa [G, G', metricGram] using hg (b i) (b j)
  have hM : HasDerivAt M M' t := by
    apply hasDerivAt_matrix
    intro i j
    simpa [M, M'] using hT (b j) (b i)
  have hunit : IsUnit (G t) := metricGram_isUnit (g t)
  have hprod := hasDerivAt_inv_mul G M G' M' t hG hM hunit
  have htrace := hasDerivAt_trace (fun s => (G s)⁻¹ * M s) _ t hprod
  have htrace_fun : (fun s => metricTracePair (g s) (T s)) =
      fun s => ((G s)⁻¹ * M s).trace := by
    funext s
    simp [metricTracePair, G, M, Matrix.trace, Matrix.mul_apply, b]
  have h1 : ((G t)⁻¹ * M').trace = metricTracePair (g t) T' := by
    simp [metricTracePair, G, M', Matrix.trace, Matrix.mul_apply, b]
  have h2 : (((G t)⁻¹ * G' * (G t)⁻¹) * M t).trace =
      metricBilinInner (g t) g' (T t) := by
    let B : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
      Matrix.of fun i j => T t (Module.finBasis ℝ V i) (Module.finBasis ℝ V j)
    have hB : M t = Bᵀ := by
      ext i j
      simp [M, B, b]
    rw [hB]
    simpa [metricBilinInner, G, G', B, b] using
      trace_inv_mul_eq_sum (G t) G' B (metricGram_isSymm (g t))
  rw [htrace_fun]
  refine htrace.congr_deriv ?_
  simp only [Matrix.trace_add, Matrix.trace_neg, Matrix.neg_mul]
  rw [h1, h2]
  ring

theorem hasDerivAt_riccati
    (G M : ℝ → Matrix n n ℝ) (Q : Matrix n n ℝ) (t : ℝ)
    (hG : HasDerivAt G ((2 : ℝ) • M t) t)
    (hM : HasDerivAt M (Q + M t * (G t)⁻¹ * M t) t)
    (hunit : IsUnit (G t)) :
    HasDerivAt (fun s => trace ((G s)⁻¹ * M s))
      (trace ((G t)⁻¹ * Q) - trace (((G t)⁻¹ * M t) ^ 2)) t := by
  have hprod := hasDerivAt_inv_mul G M ((2 : ℝ) • M t)
    (Q + M t * (G t)⁻¹ * M t) t hG hM hunit
  refine (hasDerivAt_trace _ _ t hprod).congr_deriv ?_
  simp only [Matrix.mul_smul, Matrix.trace_add, Matrix.mul_add, pow_two,
    smul_mul_assoc, neg_mul, Matrix.trace_neg, Matrix.trace_smul]
  simp only [Matrix.mul_assoc]
  simp only [smul_eq_mul]
  ring

end Analysis
end DifferentialGeometry

end

module

public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric
public import DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.CoerciveBilinearInverse
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
public import DifferentialGeometry.Geometry.Curvature.Riemann.Bianchi
public import DifferentialGeometry.Geometry.TensorField.Coordinates.Norm

public section

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Metric.TensorInner.Estimates


open DifferentialGeometry.Geometry.Curvature

open scoped Manifold ContDiff BigOperators

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem exists_orthonormal_basis_norm_le_of_coercive
    (g : SmoothRiemannianMetric I M) (x : M)
    {c : ℝ} (hc : 0 < c)
    (hlow : ∀ v : TangentSpace I x, c * ‖v‖ ^ 2 ≤ g.inner x v v) :
    ∃ basis : Module.Basis
        (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x),
      (∀ i j, g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0) ∧
        ∀ i, ‖(basis i : TangentSpace I x)‖ ≤ (Real.sqrt c)⁻¹ := by
  obtain ⟨basis, hON⟩ := Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g x
  refine ⟨basis, hON, fun i => ?_⟩
  have h1 : c * ‖(basis i : TangentSpace I x)‖ ^ 2 ≤ 1 := by
    have h := hlow (basis i)
    rw [hON i i, ite_eq_left rfl] at h
    exact h
  have hs : Real.sqrt c > 0 := Real.sqrt_pos.mpr hc
  have hsq : Real.sqrt c * Real.sqrt c = c :=
    Real.mul_self_sqrt (le_of_lt hc)
  rw [inv_eq_one_div, le_div_iff₀ hs]
  nlinarith [h1, hsq, norm_nonneg (basis i : TangentSpace I x),
    sq_nonneg (‖(basis i : TangentSpace I x)‖ * Real.sqrt c - 1)]

theorem sqrt_normSq0S_le_of_metric_equiv_of_component_bound
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g₀ g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    (basis : Module.Basis Idx ℝ (TangentSpace I x))
    (hinv₀ : TensorInner.Cotangent.MetricInverseInBasis (I := I) g₀ x basis
      (Tensor0S.Coordinates.identityInvMetric (Idx := Idx)))
    {C B : ℝ} (hC : 1 ≤ C)
    (hequiv : ∀ v : TangentSpace I x,
      C⁻¹ * g₀.inner x v v ≤ g.inner x v v ∧
        g.inner x v v ≤ C * g₀.inner x v v)
    (T : TensorField.Tensor0SSpace s I x) (hBnn : 0 ≤ B)
    (hB : ∀ slots : Fin s → Idx,
      |TensorField.Coordinates.component0S (I := I) basis T slots| ≤ B) :
    Real.sqrt (FiberMetric.normSq0S (I := I) g x s T) ≤
      Real.sqrt (C ^ s) *
        (Real.sqrt (Fintype.card (Fin s → Idx) : ℝ) * B) := by
  have hflat := Tensor0S.Coordinates.normSq0S_le_card_of_component_bound
    (I := I) g₀ x s basis hinv₀ T B hBnn hB
  have hroot : Real.sqrt (FiberMetric.normSq0S (I := I) g₀ x s T) ≤
      Real.sqrt (Fintype.card (Fin s → Idx) : ℝ) * B := by
    calc
      Real.sqrt (FiberMetric.normSq0S (I := I) g₀ x s T) ≤
          Real.sqrt ((Fintype.card (Fin s → Idx) : ℝ) * B ^ 2) :=
        Real.sqrt_le_sqrt hflat
      _ = Real.sqrt (Fintype.card (Fin s → Idx) : ℝ) *
          Real.sqrt (B ^ 2) :=
        Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (Fintype.card (Fin s → Idx) : ℝ) * B := by
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hBnn]
  exact (Tensor0S.Coordinates.sqrt_normSq0S_le_of_metric_equiv (I := I)
    g₀ g x s hC hequiv T).trans
      (mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _))

theorem sqrt_normSq0S_le_of_component_bound_of_coercive
    {Idx : Type*} [Fintype Idx]
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    (basis : Module.Basis Idx ℝ (TangentSpace I x))
    {c B : ℝ} (hc : 0 < c)
    (hlow : ∀ v : TangentSpace I x,
      c * ‖v‖ * ‖v‖ ≤ g.inner x v v)
    (T : TensorField.Tensor0SSpace s I x) (hBnn : 0 ≤ B)
    (hB : ∀ slots : Fin s → Idx,
      |TensorField.Coordinates.component0S (I := I) basis T slots| ≤ B) :
    let coordSum :=
      ∑ i : Idx, ‖(basis.coord i).toContinuousLinearMap‖
    let epsBasis := c⁻¹ * coordSum ^ 2 + 1
    Real.sqrt (FiberMetric.normSq0S (I := I) g x s T) ≤
      Real.sqrt
          (((1 + epsBasis) * (Fintype.card Idx : ℝ)) ^ s) *
        (Real.sqrt (Fintype.card (Fin s → Idx) : ℝ) * B) := by
  classical
  dsimp only
  let coordSum : ℝ :=
    ∑ i : Idx, ‖(basis.coord i).toContinuousLinearMap‖
  let epsBasis : ℝ := c⁻¹ * coordSum ^ 2 + 1
  let gInv := TensorInner.Cotangent.InverseMetric.basisInvMetric (I := I) g x basis
  have hcoordSum_nonneg : 0 ≤ coordSum :=
    Finset.sum_nonneg fun i _ => norm_nonneg
      (basis.coord i).toContinuousLinearMap
  have hcoord_le (i : Idx) :
      ‖(basis.coord i).toContinuousLinearMap‖ ≤ coordSum := by
    exact Finset.single_le_sum
      (fun j _ => norm_nonneg (basis.coord j).toContinuousLinearMap)
      (Finset.mem_univ i)
  have hco : IsCoercive (g.inner x) := ⟨c, hc, hlow⟩
  have hsharp_eq (i : Idx) :
      (TensorInner.Fiber.tangentFlatEquiv (I := I) g x).symm (basis.coord i) =
        IsCoercive.sharp hco (basis.coord i).toContinuousLinearMap := by
    apply (TensorInner.Fiber.tangentFlatEquiv (I := I) g x).injective
    rw [(TensorInner.Fiber.tangentFlatEquiv (I := I) g x).apply_symm_apply]
    ext v
    change basis.coord i v =
      g.inner x
        (IsCoercive.sharp hco (basis.coord i).toContinuousLinearMap) v
    exact congrArg (fun eta : TangentSpace I x →L[ℝ] ℝ => eta v)
      (IsCoercive.apply_sharp hco
        (basis.coord i).toContinuousLinearMap).symm
  have hgInv_bound (i j : Idx) :
      |gInv i j| ≤ c⁻¹ * coordSum ^ 2 := by
    have hsharp := IsCoercive.sharp_norm_le hco hc hlow
      (basis.coord i).toContinuousLinearMap
    have heval := (basis.coord j).toContinuousLinearMap.le_opNorm
      (IsCoercive.sharp hco (basis.coord i).toContinuousLinearMap)
    calc
      |gInv i j| =
          ‖(basis.coord j).toContinuousLinearMap
            (IsCoercive.sharp hco
              (basis.coord i).toContinuousLinearMap)‖ := by
        rw [Real.norm_eq_abs]
        simp only [gInv, TensorInner.Cotangent.InverseMetric.basisInvMetric, hsharp_eq i]
        rfl
      _ ≤ ‖(basis.coord j).toContinuousLinearMap‖ *
          ‖hco.sharp (basis.coord i).toContinuousLinearMap‖ := heval
      _ ≤ coordSum *
          (c⁻¹ * ‖(basis.coord i).toContinuousLinearMap‖) :=
        mul_le_mul (hcoord_le j) hsharp
          (norm_nonneg _) hcoordSum_nonneg
      _ ≤ coordSum * (c⁻¹ * coordSum) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hcoord_le i) (inv_nonneg.mpr hc.le))
          hcoordSum_nonneg
      _ = c⁻¹ * coordSum ^ 2 := by ring
  have heps_nonneg : 0 ≤ epsBasis := by
    dsimp only [epsBasis]
    positivity
  have hnear : ∀ i j : Idx,
      |gInv i j - (if i = j then (1 : ℝ) else 0)| ≤ epsBasis := by
    intro i j
    calc
      |gInv i j - (if i = j then (1 : ℝ) else 0)| ≤
          |gInv i j| + |(if i = j then (1 : ℝ) else 0)| :=
        by simpa using
          (abs_sub_le (gInv i j) 0
            (if i = j then (1 : ℝ) else 0))
      _ ≤ c⁻¹ * coordSum ^ 2 + 1 := by
        apply add_le_add (hgInv_bound i j)
        split_ifs <;> simp
      _ = epsBasis := rfl
  have hginv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv :=
    TensorInner.Cotangent.basisInvMetric_isInverse (I := I) g x basis
  have hnorm := Tensor0S.Coordinates.normSq0S_le_pow_sum_comp_sq
    (I := I) g x s basis gInv epsBasis heps_nonneg hginv hnear T
  have hsum :
      (∑ slots : Fin s → Idx,
          FiberMetric.tensor0SComponent (I := I) T (fun i => basis i) slots ^ 2) ≤
        (Fintype.card (Fin s → Idx) : ℝ) * B ^ 2 := by
    calc
      (∑ slots : Fin s → Idx,
          FiberMetric.tensor0SComponent (I := I) T (fun i => basis i) slots ^ 2) ≤
          ∑ _slots : Fin s → Idx, B ^ 2 := by
        apply Finset.sum_le_sum
        intro slots _
        have habs :
            |FiberMetric.tensor0SComponent (I := I) T (fun i => basis i) slots| ≤
              |B| := by
          simpa only [FiberMetric.tensor0SComponent_apply, TensorField.Coordinates.component0S_apply,
            abs_of_nonneg hBnn] using hB slots
        simpa only [sq_abs] using sq_le_sq.mpr habs
      _ = (Fintype.card (Fin s → Idx) : ℝ) * B ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hfactor_nonneg :
      0 ≤ ((1 + epsBasis) * (Fintype.card Idx : ℝ)) ^ s := by
    positivity
  have hnorm' :
      FiberMetric.normSq0S (I := I) g x s T ≤
        ((1 + epsBasis) * (Fintype.card Idx : ℝ)) ^ s *
          ((Fintype.card (Fin s → Idx) : ℝ) * B ^ 2) :=
    hnorm.trans (mul_le_mul_of_nonneg_left hsum hfactor_nonneg)
  calc
    Real.sqrt (FiberMetric.normSq0S (I := I) g x s T) ≤
        Real.sqrt
          (((1 + epsBasis) * (Fintype.card Idx : ℝ)) ^ s *
            ((Fintype.card (Fin s → Idx) : ℝ) * B ^ 2)) :=
      Real.sqrt_le_sqrt hnorm'
    _ = Real.sqrt
          (((1 + epsBasis) * (Fintype.card Idx : ℝ)) ^ s) *
        Real.sqrt ((Fintype.card (Fin s → Idx) : ℝ) * B ^ 2) :=
      Real.sqrt_mul hfactor_nonneg _
    _ = Real.sqrt
          (((1 + epsBasis) * (Fintype.card Idx : ℝ)) ^ s) *
        (Real.sqrt (Fintype.card (Fin s → Idx) : ℝ) * B) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq_eq_abs,
        abs_of_nonneg hBnn]

theorem cotangentSharp_eq_sum_orthonormal_basis
    {n : ℕ} (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (horth : ∀ i j : Fin n,
      g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0)
    (β : TensorField.Tensor0SSpace 1 I x) :
    TensorInner.Cotangent.cotangentSharp (I := I) g x β =
      ∑ e : Fin n, (β (fun _ : Fin 1 => basis e)) • basis e := by
  classical
  let gInv : Fin n → Fin n → ℝ := fun i j => if i = j then 1 else 0
  have hdiag : ∀ i : Fin n, gInv i i = 1 := by intro i; simp [gInv]
  have hoff : ∀ i k : Fin n, i ≠ k → gInv i k = 0 := by
    intro i k hk; simp [gInv, hk]
  have hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv := by
    intro i j
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_eq_single i]
      · rw [hdiag i, one_mul]; exact horth i j
      · intro k _ hk; rw [hoff i k (fun h => hk h.symm), zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [Finset.sum_eq_single j]
      · rw [hdiag j, mul_one]; exact horth i j
      · intro k _ hk; rw [hoff k j hk, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
  rw [TensorInner.Cotangent.cotangentSharp_eq_sum_inv (I := I) g x basis gInv hinv β]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [hdiag i, one_mul, TensorInner.Cotangent.cotangentToDual_apply]
  · intro j _ hj; rw [hoff i j (fun h => hj h.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem tensor0S_snoc_sum_last
    {n r : ℕ} {x : M}
    (T : TensorField.Tensor0SSpace (r + 1) I x)
    (A : Fin r → TangentSpace I x)
    (coef : Fin n → ℝ) (vecs : Fin n → TangentSpace I x) :
    T (Fin.snoc A (∑ e : Fin n, coef e • vecs e)) =
      ∑ e : Fin n, coef e * T (Fin.snoc A (vecs e)) := by
  classical
  have hupd : ∀ Z : TangentSpace I x,
      Fin.snoc (α := fun _ : Fin (r + 1) => TangentSpace I x) A Z =
        Function.update (Fin.snoc (α := fun _ : Fin (r + 1) => TangentSpace I x) A (0 : TangentSpace I x)) (Fin.last r) Z := by
    intro Z
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc]
    · intro j
      simp [Fin.snoc, Function.update]
  rw [hupd (∑ e : Fin n, coef e • vecs e)]
  rw [show T (Function.update (Fin.snoc (α := fun _ : Fin (r + 1) => TangentSpace I x) A (0 : TangentSpace I x)) (Fin.last r)
        (∑ e : Fin n, coef e • vecs e)) =
      T.toMultilinearMap (Function.update (Fin.snoc (α := fun _ : Fin (r + 1) => TangentSpace I x) A (0 : TangentSpace I x))
        (Fin.last r) (∑ e : Fin n, coef e • vecs e)) from rfl]
  rw [T.toMultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [show T.toMultilinearMap (Function.update (Fin.snoc (α := fun _ : Fin (r + 1) => TangentSpace I x) A (0 : TangentSpace I x))
        (Fin.last r) (coef e • vecs e)) =
      T (Function.update (Fin.snoc (α := fun _ : Fin (r + 1) => TangentSpace I x) A (0 : TangentSpace I x))
        (Fin.last r) (coef e • vecs e)) from rfl]
  rw [T.map_update_smul, ← hupd (vecs e)]
  simp [smul_eq_mul]


section
variable [IsManifold I 1 M]
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] in
theorem tensor0S_vec5_sum_last
    {n : ℕ} {x : M}
    (T : TensorField.Tensor0SSpace 5 I x)
    (A B C D : TangentSpace I x)
    (coef : Fin n → ℝ) (vecs : Fin n → TangentSpace I x) :
    T (vec5 (I := I) A B C D (∑ e : Fin n, coef e • vecs e)) =
      ∑ e : Fin n, coef e * T (vec5 (I := I) A B C D (vecs e)) := by
  classical
  have hupd : ∀ Z : TangentSpace I x,
      vec5 (I := I) A B C D Z =
        Function.update (vec5 (I := I) A B C D (0 : TangentSpace I x)) 4 Z := by
    intro Z; funext i; fin_cases i <;> simp [vec5, Function.update]
  rw [hupd]
  rw [show T (Function.update (vec5 (I := I) A B C D (0 : TangentSpace I x)) 4
        (∑ e : Fin n, coef e • vecs e)) =
      T.toMultilinearMap (Function.update
        (vec5 (I := I) A B C D (0 : TangentSpace I x)) 4
        (∑ e : Fin n, coef e • vecs e)) from rfl]
  rw [T.toMultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [show T.toMultilinearMap (Function.update
        (vec5 (I := I) A B C D (0 : TangentSpace I x)) 4 (coef e • vecs e)) =
      T (Function.update (vec5 (I := I) A B C D (0 : TangentSpace I x)) 4
        (coef e • vecs e)) from rfl]
  rw [T.map_update_smul, ← hupd]
  simp [smul_eq_mul]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] in
theorem tensor0S_vec4_sum_last
    {n : ℕ} {x : M}
    (T : TensorField.Tensor0SSpace 4 I x)
    (A B C : TangentSpace I x)
    (coef : Fin n → ℝ) (vecs : Fin n → TangentSpace I x) :
    T (vec4 (I := I) A B C (∑ e : Fin n, coef e • vecs e)) =
      ∑ e : Fin n, coef e * T (vec4 (I := I) A B C (vecs e)) := by
  classical
  have hupd : ∀ Z : TangentSpace I x,
      vec4 (I := I) A B C Z =
        Function.update (vec4 (I := I) A B C (0 : TangentSpace I x)) 3 Z := by
    intro Z; funext i; fin_cases i <;> simp [vec4, Function.update]
  rw [hupd]
  rw [show T (Function.update (vec4 (I := I) A B C (0 : TangentSpace I x)) 3
        (∑ e : Fin n, coef e • vecs e)) =
      T.toMultilinearMap (Function.update
        (vec4 (I := I) A B C (0 : TangentSpace I x)) 3
        (∑ e : Fin n, coef e • vecs e)) from rfl]
  rw [T.toMultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [show T.toMultilinearMap (Function.update
        (vec4 (I := I) A B C (0 : TangentSpace I x)) 3 (coef e • vecs e)) =
      T (Function.update (vec4 (I := I) A B C (0 : TangentSpace I x)) 3
        (coef e • vecs e)) from rfl]
  rw [T.map_update_smul, ← hupd]
  simp [smul_eq_mul]

end

theorem abs_tensor_sharp_last_le
    {n r : ℕ} (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (horth : ∀ i j : Fin n,
      g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0)
    (T : TensorField.Tensor0SSpace (r + 1) I x) (A : Fin r → TangentSpace I x)
    (β : TensorField.Tensor0SSpace 1 I x) :
    |T (Fin.snoc A (TensorInner.Cotangent.cotangentSharp (I := I) g x β))| ≤
      (n : ℝ) * (Real.sqrt (∑ e : Fin n, (T (Fin.snoc A (basis e))) ^ 2) *
        Real.sqrt (∑ e : Fin n, (β (fun _ : Fin 1 => basis e)) ^ 2)) := by
  classical
  set NT : ℝ :=
    Real.sqrt (∑ e : Fin n, (T (Fin.snoc A (basis e))) ^ 2) with hNT
  set Nβ : ℝ :=
    Real.sqrt (∑ e : Fin n, (β (fun _ : Fin 1 => basis e)) ^ 2) with hNβ
  have hNTnn : 0 ≤ NT := Real.sqrt_nonneg _
  have hNβnn : 0 ≤ Nβ := Real.sqrt_nonneg _
  have hexp : T (Fin.snoc A (TensorInner.Cotangent.cotangentSharp (I := I) g x β)) =
      ∑ e : Fin n, (β (fun _ : Fin 1 => basis e)) *
        T (Fin.snoc A (basis e)) := by
    rw [cotangentSharp_eq_sum_orthonormal_basis (I := I) g basis horth β]
    exact tensor0S_snoc_sum_last (I := I) T A
      (fun e : Fin n => β (fun _ : Fin 1 => basis e)) (fun e => basis e)
  rw [hexp]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ : Fin n => NT * Nβ) ?_) ?_
  · intro e _
    rw [abs_mul, mul_comm]
    have hTbnd : |T (Fin.snoc A (basis e))| ≤ NT := by
      rw [hNT, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum
          (f := fun e' : Fin n => (T (Fin.snoc A (basis e'))) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ e))
    have hβbnd : |β (fun _ : Fin 1 => basis e)| ≤ Nβ := by
      rw [hNβ, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum
          (f := fun e' : Fin n => (β (fun _ : Fin 1 => basis e')) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ e))
    exact mul_le_mul hTbnd hβbnd (abs_nonneg _) hNTnn
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]


section
variable [IsManifold I 1 M]
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] in
theorem sum_sq_update_le_compNormSqMulti {n r : ℕ}
    {x : M}
    (T : TensorField.Tensor0SSpace r I x)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (idx : Fin r → Fin n) (q : Fin r) :
    (∑ e : Fin n,
        (T (fun p : Fin r => basis (Function.update idx q e p))) ^ 2) ≤
      TensorField.Coordinates.compNormSqMulti (fun jdx : Fin r → Fin n => T (fun p => basis (jdx p))) := by
  classical
  set F : Fin n → (Fin r → Fin n) := fun e => Function.update idx q e with hF
  set P : (Fin r → Fin n) → ℝ :=
    fun jdx => (T (fun p => basis (jdx p))) ^ 2 with hP
  have hinj : Set.InjOn F (Finset.univ : Finset (Fin n)) := by
    intro e₁ _ e₂ _ heq
    have := congrFun heq q
    simpa [hF, Function.update_self] using this
  have himg : (∑ e : Fin n, P (F e)) = ∑ jdx ∈ Finset.univ.image F, P jdx :=
    (Finset.sum_image (fun e _ e' _ h => hinj (Finset.mem_univ e) (Finset.mem_univ e') h)).symm
  have hlhs : (∑ e : Fin n,
        (T (fun p : Fin r => basis (Function.update idx q e p))) ^ 2) =
      ∑ e : Fin n, P (F e) := rfl
  rw [hlhs, himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => sq_nonneg _)

end


end DifferentialGeometry.Geometry.Metric.TensorInner.Estimates

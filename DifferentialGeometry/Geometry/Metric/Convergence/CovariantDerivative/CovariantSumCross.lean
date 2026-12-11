module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Product
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ConnectionChange
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.TotallySplit

@[expose] public section

open DifferentialGeometry.RicciFlow

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold Topology ContDiff BigOperators Matrix MatrixOrder
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

namespace DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative


section MatrixDet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma det_le_of_posSemidef_le
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosDef)
    (hAB : ∀ x : ι → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) :
    A.det ≤ B.det := by
  classical
  have quad_symm : ∀ (S : Matrix ι ι ℝ), Sᵀ = S → ∀ x z : ι → ℝ,
      x ⬝ᵥ (S *ᵥ z) = (S *ᵥ x) ⬝ᵥ z := by
    intro S hS x z
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS]
  set M := CFC.sqrt B with hM_def
  have hM_nonneg : (0 : Matrix ι ι ℝ) ≤ M := by rw [hM_def]; exact CFC.sqrt_nonneg B
  have hM_psd : M.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hM_nonneg
  have hM_herm : Mᴴ = M := hM_psd.isHermitian
  have hMsymm : Mᵀ = M := by
    ext i j
    simpa [Matrix.transpose_apply, star_trivial] using hM_psd.isHermitian.apply i j
  have hMM : M * M = B := by
    rw [hM_def]; exact CFC.sqrt_mul_sqrt_self B (Matrix.nonneg_iff_posSemidef.mpr hB.posSemidef)
  have hdetB_pos : 0 < B.det := hB.det_pos
  have hdetMM : M.det * M.det = B.det := by rw [← Matrix.det_mul, hMM]
  have hdetM_ne : M.det ≠ 0 := fun h0 => hdetB_pos.ne' (by rw [← hdetMM, h0, zero_mul])
  have hdetM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdetM_ne
  have hMinv_r : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdetM_unit
  have hMinv_l : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdetM_unit
  have hMinvsymm : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMsymm]
  have hC_psd : (M⁻¹ * A * M⁻¹).PosSemidef := by
    have h := hA.conjTranspose_mul_mul_same M⁻¹
    rwa [Matrix.conjTranspose_nonsing_inv, hM_herm] at h
  have hC_ray : ∀ x : ι → ℝ, x ⬝ᵥ ((M⁻¹ * A * M⁻¹) *ᵥ x) ≤ x ⬝ᵥ x := by
    intro x
    have hMw : M *ᵥ (M⁻¹ *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, hMinv_r, Matrix.one_mulVec]
    have e1 : x ⬝ᵥ ((M⁻¹ * A * M⁻¹) *ᵥ x) = (M⁻¹ *ᵥ x) ⬝ᵥ (A *ᵥ (M⁻¹ *ᵥ x)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact quad_symm M⁻¹ hMinvsymm x (A *ᵥ (M⁻¹ *ᵥ x))
    have e3 : (M⁻¹ *ᵥ x) ⬝ᵥ (B *ᵥ (M⁻¹ *ᵥ x)) = x ⬝ᵥ x := by
      rw [← hMM, ← Matrix.mulVec_mulVec,
        quad_symm M hMsymm (M⁻¹ *ᵥ x) (M *ᵥ (M⁻¹ *ᵥ x)), hMw]
    calc x ⬝ᵥ ((M⁻¹ * A * M⁻¹) *ᵥ x)
        = (M⁻¹ *ᵥ x) ⬝ᵥ (A *ᵥ (M⁻¹ *ᵥ x)) := e1
      _ ≤ (M⁻¹ *ᵥ x) ⬝ᵥ (B *ᵥ (M⁻¹ *ᵥ x)) := hAB (M⁻¹ *ᵥ x)
      _ = x ⬝ᵥ x := e3
  have hdetC : (M⁻¹ * A * M⁻¹).det ≤ 1 := Matrix.det_le_one_of_posSemidef_of_dotProduct_le_self hC_psd hC_ray
  have hACM : M * (M⁻¹ * A * M⁻¹) * M = A := by
    rw [show M * (M⁻¹ * A * M⁻¹) * M = (M * M⁻¹) * A * (M⁻¹ * M) by simp only [mul_assoc]]
    rw [hMinv_r, hMinv_l, one_mul, mul_one]
  have hdetA : A.det = B.det * (M⁻¹ * A * M⁻¹).det := by
    have hcongr := congrArg Matrix.det hACM
    rw [Matrix.det_mul, Matrix.det_mul] at hcongr
    rw [← hcongr, ← hdetMM]; ring
  rw [hdetA]
  exact mul_le_of_le_one_right hdetB_pos.le hdetC

end MatrixDet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section DiffStepNorm

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem covariant_derivative_step_zero (gRef : SmoothRiemannianMetric I M) (s : ℕ) :
    covStep (I := I) gRef s 0 = 0 := by
  have h := covStep_add (I := I) gRef s 0 0
  rw [add_zero] at h
  have hc : covStep (I := I) gRef s 0 + covStep (I := I) gRef s 0 =
      covStep (I := I) gRef s 0 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel hc

omit [T2Space M] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem exists_g_onbasis (g : SmoothRiemannianMetric I M) (x : M) :
    ∃ basis : Module.Basis (Fin (Module.finrank Real (TangentSpace I x))) Real (TangentSpace I x),
      (∀ i j, g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0) ∧
        TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
          (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
  classical
  let D := (TensorInner.Fiber.tangentMetricData (I := I) g x).metric
  let : InnerProductSpace.Core Real (TangentSpace I x) := D.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real (TangentSpace I x) _ _ _ D.toCore
  let : InnerProductSpace Real (TangentSpace I x) :=
    @InnerProductSpace.ofCore Real (TangentSpace I x) _ _ _ D.toCore.toCore
  let ob := stdOrthonormalBasis Real (TangentSpace I x)
  let basis := ob.toBasis
  have hON : ∀ i j, g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0 := by
    intro i j
    have hinner : Inner.inner Real (ob i) (ob j) = D.inner (ob i) (ob j) :=
      MetricFiberData.toCore_inner D (ob i) (ob j)
    change g.inner x (ob.toBasis i) (ob.toBasis j) = if i = j then (1 : Real) else 0
    rw [← TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner
      (TensorInner.Fiber.tangentMetricData (I := I) g x) (ob.toBasis i) (ob.toBasis j)]
    change D.inner (ob i) (ob j) = if i = j then (1 : Real) else 0
    rw [← hinner]; exact ob.inner_eq_ite i j
  have hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    intro i j
    constructor <;> simp [TensorInner.Tensor0S.Coordinates.identityInvMetric, TensorInner.Tensor0S.Coordinates.diagonalInvMetric, hON]
  exact ⟨basis, hON, hinv⟩

omit [T2Space M] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem sqrt_covariant_tensor_norm_sq_zero (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ) :
    Real.sqrt (normSq0S (I := I) g x s (0 : TensorField.Tensor0SSpace s I x)) = 0 := by
  classical
  obtain ⟨basis, _, hinv⟩ := exists_g_onbasis (I := I) g x
  rw [TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x s basis hinv]
  rw [show (∑ slots : Fin s → Fin (Module.finrank Real (TangentSpace I x)),
      (TensorField.Coordinates.component0S (I := I) basis (0 : TensorField.Tensor0SSpace s I x) slots) ^ 2) = 0 from ?_]
  · exact Real.sqrt_zero
  · refine Finset.sum_eq_zero (fun slots _ => ?_)
    rw [TensorField.Coordinates.component0S_apply]; simp

noncomputable def Dtower (n : ℕ) (q : ℝ) (r : ℕ) (Racc : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | (N + 1) => 1 + Racc N +
      (((r + N : ℕ) : ℝ) * Real.sqrt ((n : ℝ) ^ (r + N + 1)) * q) * Dtower n q r Racc N

theorem Dtower_nonneg (n : ℕ) {q : ℝ} (hq : 0 ≤ q) (r : ℕ) {Racc : ℕ → ℝ}
    (hR : ∀ m, 0 ≤ Racc m) (N : ℕ) : 0 ≤ Dtower n q r Racc N := by
  induction N with
  | zero => simp [Dtower]
  | succ N ih =>
      have h1 : 0 ≤ Racc N := hR N
      have h2 : (0 : ℝ) ≤ ((r + N : ℕ) : ℝ) * Real.sqrt ((n : ℝ) ^ (r + N + 1)) * q := by
        positivity
      have h3 : (0 : ℝ) ≤ (((r + N : ℕ) : ℝ) * Real.sqrt ((n : ℝ) ^ (r + N + 1)) * q) *
          Dtower n q r Racc N := mul_nonneg h2 ih
      simp only [Dtower]; linarith

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem sqrt_normSq_iterCov_le_of_metricUniformEquivalent
    {K : Set M} (g₁ g₂ : SmoothRiemannianMetric I M) (r : ℕ)
    (T : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) r)
    (x : M) {Λ Λ' : ℝ} (Racc : ℕ → ℝ) (hRnn : ∀ m, 0 ≤ Racc m)
    (hEq : MetricUniformEquivalentOn (I := I) K g₁ g₂ Λ)
    (hjet : MetricCovDerivOrderBoundOn (I := I) K 1 g₂ g₁ Λ')
    (hx : x ∈ K) (N : ℕ)
    (hAcc : ∀ m, m < N →
      Real.sqrt (normSq0S (I := I) g₂ x (r + m + 1)
          (covStep (I := I) g₂ (r + m) (telescAccum (I := I) g₁ g₂ r T m) x)) ≤
        Racc m * ∑ k ∈ Finset.range (m + 2),
          Real.sqrt (normSq0S (I := I) g₂ x (r + k) (iterCov (I := I) g₂ r T k x))) :
    Real.sqrt (normSq0S (I := I) g₂ x (r + N) (iterCov (I := I) g₁ r T N x)) ≤
      Dtower (Module.finrank ℝ E) ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) r Racc N *
        ∑ k ∈ Finset.range (N + 1),
          Real.sqrt (normSq0S (I := I) g₂ x (r + k) (iterCov (I := I) g₂ r T k x)) := by
  classical
  obtain ⟨basis, _hON, hinv⟩ := exists_g_onbasis (I := I) g₂ x
  have hΛ'nn : (0 : ℝ) ≤ Λ' := le_trans (Real.sqrt_nonneg _) (hjet x hx)
  have hLnn : (0 : ℝ) ≤ Λ := le_trans zero_le_one hEq.1
  have hqnn : (0 : ℝ) ≤ (3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ') := by positivity
  have hSnn : ∀ M : ℕ, 0 ≤ ∑ k ∈ Finset.range (M + 1),
      Real.sqrt (normSq0S (I := I) g₂ x (r + k) (iterCov (I := I) g₂ r T k x)) :=
    fun M => Finset.sum_nonneg (fun k _ => Real.sqrt_nonneg _)
  induction N with
  | zero =>
      simp only [Dtower, one_mul]
      rw [Finset.sum_range_one]
      exact le_of_eq rfl
  | succ N ih =>
      have ihN := ih (fun m hm => hAcc m (Nat.lt_succ_of_lt hm))
      have hidF : iterCov (I := I) g₁ r T (N + 1)
          = (covStep (I := I) g₂ (r + N) (iterCov (I := I) g₂ r T N)
              + covStep (I := I) g₂ (r + N) (telescAccum (I := I) g₁ g₂ r T N))
            + diffStep (I := I) g₁ g₂ (r + N) (iterCov (I := I) g₁ r T N) := by
        calc iterCov (I := I) g₁ r T (N + 1)
            = covStep (I := I) g₁ (r + N) (iterCov (I := I) g₁ r T N) :=
              iterCov_succ (I := I) g₁ r T N
          _ = covStep (I := I) g₂ (r + N) (iterCov (I := I) g₁ r T N)
              + diffStep (I := I) g₁ g₂ (r + N) (iterCov (I := I) g₁ r T N) := by
                rw [diffStep]; abel
          _ = _ := by rw [iterCov_telescoping (I := I) g₁ g₂ r T N, covStep_add]
      have hidx : iterCov (I := I) g₁ r T (N + 1) x
          = (covStep (I := I) g₂ (r + N) (iterCov (I := I) g₂ r T N) x
              + covStep (I := I) g₂ (r + N) (telescAccum (I := I) g₁ g₂ r T N) x)
            + diffStep (I := I) g₁ g₂ (r + N) (iterCov (I := I) g₁ r T N) x := by
        rw [hidF]; simp only [ContMDiffSection.coe_add, Pi.add_apply]
      rw [Finset.sum_range_succ, iterCov_succ (I := I) g₂ r T N]
      set a := covStep (I := I) g₂ (r + N) (iterCov (I := I) g₂ r T N) x with ha
      set b := covStep (I := I) g₂ (r + N) (telescAccum (I := I) g₁ g₂ r T N) x with hb
      set c := diffStep (I := I) g₁ g₂ (r + N) (iterCov (I := I) g₁ r T N) x with hc
      clear_value a b c
      set SN := ∑ k ∈ Finset.range (N + 1),
        Real.sqrt (normSq0S (I := I) g₂ x (r + k) (iterCov (I := I) g₂ r T k x)) with hSNdef
      set DN := Dtower (Module.finrank ℝ E) ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) r Racc N
        with hDNdef
      set cstep := ((r + N : ℕ) : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (r + N + 1)) *
        ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) with hcstep
      have hDsucc : Dtower (Module.finrank ℝ E) ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ'))
            r Racc (N + 1) = 1 + Racc N + cstep * DN := by
        rw [hcstep, hDNdef]; rfl
      rw [hDsucc, show Real.sqrt (normSq0S (I := I) g₂ x (r + (N + 1)) a)
        = Real.sqrt (normSq0S (I := I) g₂ x (r + N + 1) a) from rfl]
      have htri :
          Real.sqrt (normSq0S (I := I) g₂ x (r + (N + 1)) (iterCov (I := I) g₁ r T (N + 1) x)) ≤
            Real.sqrt (normSq0S (I := I) g₂ x (r + N + 1) a)
              + Real.sqrt (normSq0S (I := I) g₂ x (r + N + 1) b)
              + Real.sqrt (normSq0S (I := I) g₂ x (r + N + 1) c) := by
        rw [hidx]
        refine le_trans (DerivativeNorm.sqrt_normSq0S_add_le (I := I) g₂ (a + b) c basis hinv) ?_
        exact add_le_add (DerivativeNorm.sqrt_normSq0S_add_le (I := I) g₂ a b basis hinv) (le_refl _)
      have hboundB :
          Real.sqrt (normSq0S (I := I) g₂ x (r + N + 1) b) ≤
            Racc N * (SN + Real.sqrt (normSq0S (I := I) g₂ x (r + N + 1) a)) := by
        have h := hAcc N (Nat.lt_succ_self N)
        rw [Finset.sum_range_succ, iterCov_succ (I := I) g₂ r T N, ← hSNdef, ← ha, ← hb] at h
        exact h
      have hboundC :=
        diffStep_jet_one_le (I := I) g₁ g₂ (r + N) (iterCov (I := I) g₁ r T N) hEq hjet hx
      rw [← hc, ← hcstep] at hboundC
      have hcstep_nn : 0 ≤ cstep := by rw [hcstep]; positivity
      have hC2 : Real.sqrt (normSq0S (I := I) g₂ x (r + N + 1) c) ≤ cstep * (DN * SN) :=
        le_trans hboundC (mul_le_mul_of_nonneg_left ihN hcstep_nn)
      have hDN_nn : 0 ≤ DN := by
        rw [hDNdef]; exact Dtower_nonneg (Module.finrank ℝ E) hqnn r hRnn N
      have hSN_nn : 0 ≤ SN := by rw [hSNdef]; exact hSnn N
      have hRN_nn : 0 ≤ Racc N := hRnn N
      have hAterm_nn : 0 ≤ Real.sqrt (normSq0S (I := I) g₂ x (r + N + 1) a) := Real.sqrt_nonneg _
      have hbc :
          Real.sqrt (normSq0S (I := I) g₂ x (r + N + 1) b) +
              Real.sqrt (normSq0S (I := I) g₂ x (r + N + 1) c) ≤
            Racc N * (SN + Real.sqrt (normSq0S (I := I) g₂ x (r + N + 1) a)) +
              cstep * (DN * SN) :=
        add_le_add hboundB hC2
      have hmain :
          Real.sqrt (normSq0S (I := I) g₂ x (r + N + 1) a) +
              (Racc N * (SN + Real.sqrt (normSq0S (I := I) g₂ x (r + N + 1) a)) +
                cstep * (DN * SN)) ≤
            (1 + Racc N + cstep * DN) *
              (SN + Real.sqrt (normSq0S (I := I) g₂ x (r + N + 1) a)) := by
        have hdiff :
            (1 + Racc N + cstep * DN) *
                (SN + Real.sqrt (normSq0S (I := I) g₂ x (r + N + 1) a)) -
              (Real.sqrt (normSq0S (I := I) g₂ x (r + N + 1) a) +
                (Racc N * (SN + Real.sqrt (normSq0S (I := I) g₂ x (r + N + 1) a)) +
                  cstep * (DN * SN)))
              = SN + cstep * DN * Real.sqrt (normSq0S (I := I) g₂ x (r + N + 1) a) := by
          ring
        rw [← sub_nonneg, hdiff]
        exact add_nonneg hSN_nn
          (mul_nonneg (mul_nonneg hcstep_nn hDN_nn) hAterm_nn)
      calc
        Real.sqrt (normSq0S (I := I) g₂ x (r + N + 1) (iterCov (I := I) g₁ r T (N + 1) x))
            ≤ Real.sqrt (normSq0S (I := I) g₂ x (r + N + 1) a)
                + Real.sqrt (normSq0S (I := I) g₂ x (r + N + 1) b)
                + Real.sqrt (normSq0S (I := I) g₂ x (r + N + 1) c) := htri
        _ = Real.sqrt (normSq0S (I := I) g₂ x (r + N + 1) a)
            + (Real.sqrt (normSq0S (I := I) g₂ x (r + N + 1) b)
              + Real.sqrt (normSq0S (I := I) g₂ x (r + N + 1) c)) := by rw [add_assoc]
        _ ≤ Real.sqrt (normSq0S (I := I) g₂ x (r + N + 1) a)
            + (Racc N * (SN + Real.sqrt (normSq0S (I := I) g₂ x (r + N + 1) a)) +
              cstep * (DN * SN)) := add_le_add_right hbc _
        _ ≤ (1 + Racc N + cstep * DN) *
            (SN + Real.sqrt (normSq0S (I := I) g₂ x (r + N + 1) a)) := hmain

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem telescoping_covariant_derivative_difference_accumulation_one (g₁ g₂ : SmoothRiemannianMetric I M) (r : ℕ)
    (T : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) r) :
    telescAccum (I := I) g₁ g₂ r T 1 = diffStep (I := I) g₁ g₂ r T := by
  have hunfold : telescAccum (I := I) g₁ g₂ r T 1
      = covStep (I := I) g₁ r (telescAccum (I := I) g₁ g₂ r T 0)
        + diffStep (I := I) g₁ g₂ r T := rfl
  rw [hunfold, show telescAccum (I := I) g₁ g₂ r T 0 = 0 from rfl, covariant_derivative_step_zero, zero_add]

omit [NeZero (Module.finrank ℝ E)] in
theorem sqrt_normSq_iterCov_two_le_of_metricUniformEquivalent
    [I.Boundaryless] [CompactSpace M]
    {K : Set M} (g₁ g₂ : SmoothRiemannianMetric I M) (r : ℕ)
    (T : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) r)
    (x : M) {Λ Λ' Λ'' : ℝ}
    (hEq : MetricUniformEquivalentOn (I := I) K g₁ g₂ Λ)
    (hjet : MetricCovDerivOrderBoundOn (I := I) K 1 g₂ g₁ Λ')
    (hJet1 : MetricCovDerivOrderBoundOn (I := I) K 1 g₁ g₂ Λ')
    (hJet2 : MetricCovDerivOrderBoundOn (I := I) K 2 g₁ g₂ Λ'')
    (hx : x ∈ K) :
    Real.sqrt (normSq0S (I := I) g₂ x (r + 2) (iterCov (I := I) g₁ r T 2 x)) ≤
      Dtower (Module.finrank ℝ E) ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) r
          (fun m => if m = 1 then
            (r : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (r + 2)) *
              (3 / 2 * Λ ^ 4 * (Λ'' + Λ * Λ' ^ 2) + (3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ'))
          else 0) 2 *
        ∑ k ∈ Finset.range 3,
          Real.sqrt (normSq0S (I := I) g₂ x (r + k) (iterCov (I := I) g₂ r T k x)) := by
  let _ := (inferInstance : (I.Boundaryless))
  let _ := (inferInstance : (BoundarylessManifold I M))
  let _ := (inferInstance : (CompactSpace M))
  have hLnn : (0 : ℝ) ≤ Λ := le_trans zero_le_one hEq.1
  have hL'nn : (0 : ℝ) ≤ Λ' := le_trans (Real.sqrt_nonneg _) (hjet x hx)
  have hL''nn : (0 : ℝ) ≤ Λ'' := le_trans (Real.sqrt_nonneg _) (hJet2 x hx)
  have hCA_nn : (0 : ℝ) ≤ (r : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (r + 2)) *
      (3 / 2 * Λ ^ 4 * (Λ'' + Λ * Λ' ^ 2) + (3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) := by positivity
  refine sqrt_normSq_iterCov_le_of_metricUniformEquivalent (I := I) g₁ g₂ r T x
    (fun m => if m = 1 then
      (r : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (r + 2)) *
        (3 / 2 * Λ ^ 4 * (Λ'' + Λ * Λ' ^ 2) + (3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ'))
      else 0) (fun m => by split <;> [exact hCA_nn; exact le_refl 0])
    hEq hjet hx 2 ?_
  intro m hm
  interval_cases m
  · simp only [ite_eq_right (by norm_num : (0 : ℕ) ≠ 1), zero_mul]
    rw [show telescAccum (I := I) g₁ g₂ r T 0 = 0 from rfl, covariant_derivative_step_zero]
    simp only [ContMDiffSection.coe_zero, Pi.zero_apply, sqrt_covariant_tensor_norm_sq_zero, le_refl]
  · simp only [reduceIte]
    rw [telescoping_covariant_derivative_difference_accumulation_one (I := I) g₁ g₂ r T]
    refine le_trans (DifferentialGeometry.Geometry.Metric.sqrt_normSq_covStep_diffStep_le_of_metric_jets (I := I) g₁ g₂ r T x
      (metricUniformEquivalentOn_symm (I := I) hEq) hJet1 hjet hJet2 hx) ?_
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    refine mul_le_mul_of_nonneg_left ?_ hCA_nn
    have hA : Real.sqrt (normSq0S (I := I) g₂ x r (T x))
        = Real.sqrt (normSq0S (I := I) g₂ x (r + 0) (iterCov (I := I) g₂ r T 0 x)) := rfl
    have hB : Real.sqrt (normSq0S (I := I) g₂ x (r + 1) (covStep (I := I) g₂ r T x))
        = Real.sqrt (normSq0S (I := I) g₂ x (r + 1) (iterCov (I := I) g₂ r T 1 x)) := rfl
    rw [hA, hB]
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)

end DiffStepNorm

theorem chartGram_quad_le_of_equiv
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ)
    (x₀ x : M) (v : Fin (Module.finrank ℝ E) → ℝ) :
    v ⬝ᵥ (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₀ x₀ x) *ᵥ v ≤
      Λ * (v ⬝ᵥ (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) gBase x₀ x) *ᵥ v) := by
  have hg₀ : v ⬝ᵥ (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₀ x₀ x) *ᵥ v =
      g₀.inner x (∑ i, v i • DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ i x)
        (∑ j, v j • DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ j x) := by
    rw [← DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_dotProduct_mulVec (I := I) g₀ x₀ x v, star_trivial]
  have hgB : v ⬝ᵥ (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) gBase x₀ x) *ᵥ v =
      gBase.inner x (∑ i, v i • DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ i x)
        (∑ j, v j • DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ j x) := by
    rw [← DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_dotProduct_mulVec (I := I) gBase x₀ x v, star_trivial]
  rw [hg₀, hgB]
  exact (hEq.2 x (Set.mem_univ x)
    (∑ i, v i • DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ i x)).2

theorem chartDensity_cross_le
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ)
    (x₀ : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    Analysis.Integration.Measure.Chart.chartDensity (I := I) g₀ x₀ x ≤
      Real.sqrt (Λ ^ Module.finrank ℝ E) * Analysis.Integration.Measure.Chart.chartDensity (I := I) gBase x₀ x := by
  have hΛpos : 0 < Λ := lt_of_lt_of_le zero_lt_one hEq.1
  have hA : (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₀ x₀ x).PosSemidef :=
    (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_posDef (I := I) g₀ x₀ hx).posSemidef
  have hB : (Λ • DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) gBase x₀ x).PosDef :=
    (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_posDef (I := I) gBase x₀ hx).smul hΛpos
  have hAB : ∀ v : Fin (Module.finrank ℝ E) → ℝ,
      v ⬝ᵥ (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₀ x₀ x) *ᵥ v ≤
        v ⬝ᵥ (Λ • DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) gBase x₀ x) *ᵥ v := by
    intro v
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact chartGram_quad_le_of_equiv (I := I) gBase g₀ hEq x₀ x v
  have hdet : (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₀ x₀ x).det ≤
      Λ ^ Module.finrank ℝ E * (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) gBase x₀ x).det := by
    have h := det_le_of_posSemidef_le hA hB hAB
    rwa [Matrix.det_smul, Fintype.card_fin] at h
  change Real.sqrt ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₀ x₀ x).det) ≤
    Real.sqrt (Λ ^ Module.finrank ℝ E) *
      Real.sqrt ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) gBase x₀ x).det)
  rw [← Real.sqrt_mul (pow_nonneg hΛpos.le _)]
  exact Real.sqrt_le_sqrt hdet

section VolumeMeasure

open MeasureTheory
open scoped ENNReal

variable [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem volumeMeasure_cross_le
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ) :
    riemannianVolumeMeasure (I := I) (M := M) g₀ ≤
        ENNReal.ofReal (Real.sqrt (Λ ^ Module.finrank ℝ E)) •
          riemannianVolumeMeasure (I := I) (M := M) gBase ∧
      riemannianVolumeMeasure (I := I) (M := M) gBase ≤
        ENNReal.ofReal (Real.sqrt (Λ ^ Module.finrank ℝ E)) •
          riemannianVolumeMeasure (I := I) (M := M) g₀ := by
  classical
  have vsum : ∀ (g : SmoothRiemannianMetric I M) (F : M → ℝ≥0∞), Measurable F →
      ∫⁻ x, F x ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        ∑ α ∈ Analysis.Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M), ∫⁻ x,
          ENNReal.ofReal ((chartAtlasPOU I M α : M → ℝ) x) * F x
            ∂(Analysis.Integration.Measure.Chart.chartLocalMeasure (I := I) g α) := by
    intro g F hF
    rw [riemannianVolumeMeasure_def,
      riemannianMeasure_lintegral_eq (I := I) g (chartAtlasPOU I M) hF]
    refine tsum_eq_sum (fun α hα => ?_)
    have hz : ∀ x : M, (chartAtlasPOU I M α : M → ℝ) x = 0 :=
      fun x => Analysis.Integration.Measure.Family.chartAtlasPOU_weight_zero_of_notMem (I := I) (M := M) hα x
    simp only [hz, ENNReal.ofReal_zero, zero_mul, lintegral_zero]
  have hbase : ∀ (α : M), ∀ x ∈ tsupport (fun y : M => (chartAtlasPOU I M α : M → ℝ) y),
      x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    intro α x hx
    rw [trivializationAt_baseSet_eq_chartAt_source]
    exact (chartAtlasPOU_isSubordinate I M) α hx
  have lintComp : ∀ (q h : SmoothRiemannianMetric I M),
      (∀ (α : M), ∀ x ∈ tsupport (fun y : M => (chartAtlasPOU I M α : M → ℝ) y),
        Analysis.Integration.Measure.Chart.chartDensity (I := I) h α x ≤
          Real.sqrt (Λ ^ Module.finrank ℝ E) * Analysis.Integration.Measure.Chart.chartDensity (I := I) q α x) →
      ∀ (F : M → ℝ≥0∞), Measurable F →
        ∫⁻ x, F x ∂(riemannianVolumeMeasure (I := I) (M := M) h) ≤
          ENNReal.ofReal (Real.sqrt (Λ ^ Module.finrank ℝ E)) *
            ∫⁻ x, F x ∂(riemannianVolumeMeasure (I := I) (M := M) q) := by
    intro q h hdens F hF
    rw [vsum h F hF, vsum q F hF, Finset.mul_sum]
    refine Finset.sum_le_sum (fun α _ => ?_)
    exact chart_lintegral_le (I := I) (M := M) q h α
      (Real.sqrt (Λ ^ Module.finrank ℝ E)) (Real.sqrt_nonneg _) (hdens α) hF
  have hdens_fwd : ∀ (α : M), ∀ x ∈ tsupport (fun y : M => (chartAtlasPOU I M α : M → ℝ) y),
      Analysis.Integration.Measure.Chart.chartDensity (I := I) g₀ α x ≤
        Real.sqrt (Λ ^ Module.finrank ℝ E) * Analysis.Integration.Measure.Chart.chartDensity (I := I) gBase α x :=
    fun α _ hx => chartDensity_cross_le (I := I) gBase g₀ hEq α (hbase α _ hx)
  have hdens_rev : ∀ (α : M), ∀ x ∈ tsupport (fun y : M => (chartAtlasPOU I M α : M → ℝ) y),
      Analysis.Integration.Measure.Chart.chartDensity (I := I) gBase α x ≤
        Real.sqrt (Λ ^ Module.finrank ℝ E) * Analysis.Integration.Measure.Chart.chartDensity (I := I) g₀ α x :=
    fun α _ hx =>
      chartDensity_cross_le (I := I) g₀ gBase
        (metricUniformEquivalentOn_symm (I := I) hEq) α (hbase α _ hx)
  refine ⟨?_, ?_⟩
  · rw [Measure.le_iff]
    intro s hs
    have h := lintComp gBase g₀ hdens_fwd (Set.indicator s (1 : M → ℝ≥0∞))
      (measurable_const.indicator hs)
    rw [lintegral_indicator_one hs, lintegral_indicator_one hs] at h
    rwa [smul_apply, smul_eq_mul]
  · rw [Measure.le_iff]
    intro s hs
    have h := lintComp g₀ gBase hdens_rev (Set.indicator s (1 : M → ℝ≥0∞))
      (measurable_const.indicator hs)
    rw [lintegral_indicator_one hs, lintegral_indicator_one hs] at h
    rwa [smul_apply, smul_eq_mul]

end VolumeMeasure


end DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative

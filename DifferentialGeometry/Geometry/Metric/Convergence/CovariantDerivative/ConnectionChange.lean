module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import DifferentialGeometry.Geometry.Connection.Convergence.DifferenceDerivativeBound
public import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.LaplacianDifference
public import DifferentialGeometry.Analysis.Matrix.LoewnerDeterminant
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.GradientFormula
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold Topology ContDiff BigOperators Matrix MatrixOrder
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds

namespace DifferentialGeometry
namespace Geometry.Metric.Convergence.CovariantDerivative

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

theorem covsumCross_fibSq
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ)
    (x : M) (s : ℕ) (A : TensorField.Tensor0SSpace s I x) :
    Λ ^ (-(s : ℤ)) * normSq0S (I := I) gBase x s A ≤ normSq0S (I := I) g₀ x s A ∧
      normSq0S (I := I) g₀ x s A ≤ Λ ^ (s : ℤ) * normSq0S (I := I) gBase x s A :=
  TensorInner.Tensor0S.Coordinates.normSq0S_le_of_metric_equiv (I := I) gBase g₀ x s hEq.1
    (fun v => hEq.2 x (Set.mem_univ x) v) A

theorem covsumCross_fibNorm
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ)
    (x : M) (s : ℕ) (A : TensorField.Tensor0SSpace s I x) :
    Real.sqrt (normSq0S (I := I) g₀ x s A) ≤
      Real.sqrt (Λ ^ s) * Real.sqrt (normSq0S (I := I) gBase x s A) :=
  TensorInner.Tensor0S.Coordinates.sqrt_normSq0S_le_of_metric_equiv (I := I) gBase g₀ x s hEq.1
    (fun v => hEq.2 x (Set.mem_univ x) v) A

theorem covsumCross_fibSum
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ)
    (x : M) (s n : ℕ) (A : (j : ℕ) → TensorField.Tensor0SSpace (s + j) I x) :
    ∑ j ∈ Finset.range (n + 1), Real.sqrt (normSq0S (I := I) g₀ x (s + j) (A j)) ≤
      Real.sqrt (Λ ^ (s + n)) *
        ∑ j ∈ Finset.range (n + 1),
          Real.sqrt (normSq0S (I := I) gBase x (s + j) (A j)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun j hj => ?_)
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hmono : Real.sqrt (Λ ^ (s + j)) ≤ Real.sqrt (Λ ^ (s + n)) :=
    Real.sqrt_le_sqrt (pow_le_pow_right₀ hEq.1 (by omega))
  calc Real.sqrt (normSq0S (I := I) g₀ x (s + j) (A j))
      ≤ Real.sqrt (Λ ^ (s + j)) *
          Real.sqrt (normSq0S (I := I) gBase x (s + j) (A j)) :=
        covsumCross_fibNorm gBase g₀ hEq x (s + j) (A j)
    _ ≤ Real.sqrt (Λ ^ (s + n)) *
          Real.sqrt (normSq0S (I := I) gBase x (s + j) (A j)) :=
        mul_le_mul_of_nonneg_right hmono (Real.sqrt_nonneg _)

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

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem iterCov_one_eq
    (g₁ g₂ : SmoothRiemannianMetric I M) (r : ℕ)
    (T : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) r) :
    iterCov (I := I) g₁ r T 1 =
      iterCov (I := I) g₂ r T 1 + diffStep (I := I) g₁ g₂ r T := by
  rw [iterCov_telescoping (I := I) g₁ g₂ r T 1]
  congr 1
  change telescAccum (I := I) g₁ g₂ r T 1 = diffStep (I := I) g₁ g₂ r T
  simp only [telescAccum]
  rw [covariant_derivative_step_zero, zero_add]
  rfl

omit
  [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M] in
theorem diffStep_norm_le
    (g₁ g₂ : SmoothRiemannianMetric I M) (s : ℕ)
    (S : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (x : M) :
    Real.sqrt (normSq0S (I := I) g₂ x (s + 1) (diffStep (I := I) g₁ g₂ s S x)) ≤
      (s : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (s + 1)) *
        Real.sqrt (normSqRS (I := I) (g := g₂) (x := x) 1 2
          (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I)
            (leviCivitaConnection (I := I) g₁)
            (leviCivitaConnection (I := I) g₂) x)) *
        Real.sqrt (normSq0S (I := I) g₂ x s (S x)) := by
  classical
  have : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  have : IsManifold I (1 + 1) M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞)
      (by decide : ((1 : WithTop ℕ∞) + 1) ≤ ∞)
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M -> Type _) I :=
    TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := 1)
  let D := (TensorInner.Fiber.tangentMetricData (I := I) g₂ x).metric
  let : InnerProductSpace.Core Real (TangentSpace I x) := D.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real (TangentSpace I x) _ _ _ D.toCore
  let : InnerProductSpace Real (TangentSpace I x) :=
    @InnerProductSpace.ofCore Real (TangentSpace I x) _ _ _ D.toCore.toCore
  let ob := stdOrthonormalBasis Real (TangentSpace I x)
  let basis := ob.toBasis
  have hON : ∀ i j, g₂.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0 := by
    intro i j
    have hinner : Inner.inner Real (ob i) (ob j) = D.inner (ob i) (ob j) :=
      MetricFiberData.toCore_inner D (ob i) (ob j)
    change g₂.inner x (ob.toBasis i) (ob.toBasis j) = if i = j then (1 : Real) else 0
    rw [← TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner
      (TensorInner.Fiber.tangentMetricData (I := I) g₂ x) (ob.toBasis i) (ob.toBasis j)]
    change D.inner (ob i) (ob j) = if i = j then (1 : Real) else 0
    rw [← hinner]
    exact ob.inner_eq_ite i j
  have hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g₂ x basis
      (TensorInner.Tensor0S.Coordinates.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    intro i j
    constructor <;> simp [TensorInner.Tensor0S.Coordinates.identityInvMetric, TensorInner.Tensor0S.Coordinates.diagonalInvMetric, hON]
  have hbnorm : ∀ i, Real.sqrt (g₂.inner x (basis i) (basis i)) = 1 := by
    intro i; rw [hON i i]; simp
  set NA := Real.sqrt (normSqRS (I := I) (g := g₂) (x := x) 1 2
    (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I)
      (leviCivitaConnection (I := I) g₁)
      (leviCivitaConnection (I := I) g₂) x)) with hNA
  set NS := Real.sqrt (normSq0S (I := I) g₂ x s (S x)) with hNS
  have hNSnn : 0 ≤ NS := Real.sqrt_nonneg _
  set B : ℝ := (s : ℝ) * NA * NS with hB
  have hBnn : 0 ≤ B := by rw [hB]; positivity
  have hcomp : ∀ φ : Fin (s + 1) → Fin (Module.finrank Real (TangentSpace I x)),
      |TensorField.Coordinates.component0S (I := I) basis (diffStep (I := I) g₁ g₂ s S x) φ| ≤ B := by
    intro φ
    rw [TensorField.Coordinates.component0S_apply]
    have hcons : (fun a : Fin (s + 1) => basis (φ a)) =
        Fin.cons (basis (φ 0)) (fun a : Fin s => basis (φ a.succ)) := by
      funext a
      refine Fin.cases ?_ ?_ a
      · rfl
      · intro i; rfl
    rw [hcons, diffStep_eval, abs_neg]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ a : Fin s,
        |(S x) (Function.update (fun a' : Fin s => basis (φ a'.succ)) a
            (((CovariantDerivative.difference
                (leviCivitaConnection (I := I) g₁)
                (leviCivitaConnection (I := I) g₂) x)
              (basis (φ a.succ))) (basis (φ 0))))| ≤ NA * NS := by
      intro a
      have hins_le :
          Real.sqrt (g₂.inner x
            (((CovariantDerivative.difference
                (leviCivitaConnection (I := I) g₁)
                (leviCivitaConnection (I := I) g₂) x)
              (basis (φ a.succ))) (basis (φ 0)))
            (((CovariantDerivative.difference
                (leviCivitaConnection (I := I) g₁)
                (leviCivitaConnection (I := I) g₂) x)
              (basis (φ a.succ))) (basis (φ 0)))) ≤ NA := by
        have h := connectionDifferenceVec_norm_le (I := I) g₂
          (leviCivitaConnection (I := I) g₁)
          (leviCivitaConnection (I := I) g₂)
          (basis (φ 0)) (basis (φ a.succ))
        rw [hbnorm (φ 0), hbnorm (φ a.succ), mul_one, mul_one, ← hNA] at h
        exact h
      have hcs := TensorInner.Tensor0S.Coordinates.abs_apply_le_sqrt_normSq0S (I := I) g₂ x s basis hON (S x)
        (Function.update (fun a' : Fin s => basis (φ a'.succ)) a
          (((CovariantDerivative.difference
              (leviCivitaConnection (I := I) g₁)
              (leviCivitaConnection (I := I) g₂) x)
            (basis (φ a.succ))) (basis (φ 0))))
      have hprod :
          (∏ b : Fin s, Real.sqrt (g₂.inner x
              ((Function.update (fun a' : Fin s => basis (φ a'.succ)) a
                (((CovariantDerivative.difference
                    (leviCivitaConnection (I := I) g₁)
                    (leviCivitaConnection (I := I) g₂) x)
                  (basis (φ a.succ))) (basis (φ 0)))) b)
              ((Function.update (fun a' : Fin s => basis (φ a'.succ)) a
                (((CovariantDerivative.difference
                    (leviCivitaConnection (I := I) g₁)
                    (leviCivitaConnection (I := I) g₂) x)
                  (basis (φ a.succ))) (basis (φ 0)))) b)))
            = Real.sqrt (g₂.inner x
              (((CovariantDerivative.difference
                  (leviCivitaConnection (I := I) g₁)
                  (leviCivitaConnection (I := I) g₂) x)
                (basis (φ a.succ))) (basis (φ 0)))
              (((CovariantDerivative.difference
                  (leviCivitaConnection (I := I) g₁)
                  (leviCivitaConnection (I := I) g₂) x)
                (basis (φ a.succ))) (basis (φ 0)))) := by
        rw [Finset.prod_eq_single a
          (fun b _ hb => by rw [Function.update_of_ne hb]; exact hbnorm (φ b.succ))
          (fun ha => absurd (Finset.mem_univ a) ha), Function.update_self]
      rw [hprod, ← hNS] at hcs
      calc
        |(S x) (Function.update (fun a' : Fin s => basis (φ a'.succ)) a
            (((CovariantDerivative.difference
                (leviCivitaConnection (I := I) g₁)
                (leviCivitaConnection (I := I) g₂) x)
              (basis (φ a.succ))) (basis (φ 0))))|
            ≤ NS * Real.sqrt (g₂.inner x
              (((CovariantDerivative.difference
                  (leviCivitaConnection (I := I) g₁)
                  (leviCivitaConnection (I := I) g₂) x)
                (basis (φ a.succ))) (basis (φ 0)))
              (((CovariantDerivative.difference
                  (leviCivitaConnection (I := I) g₁)
                  (leviCivitaConnection (I := I) g₂) x)
                (basis (φ a.succ))) (basis (φ 0)))) := hcs
        _ ≤ NS * NA := mul_le_mul_of_nonneg_left hins_le hNSnn
        _ = NA * NS := by ring
    calc (∑ a : Fin s,
            |(S x) (Function.update (fun a' : Fin s => basis (φ a'.succ)) a
                (((CovariantDerivative.difference
                    (leviCivitaConnection (I := I) g₁)
                    (leviCivitaConnection (I := I) g₂) x)
                  (basis (φ a.succ))) (basis (φ 0))))|)
          ≤ ∑ _a : Fin s, NA * NS := Finset.sum_le_sum (fun a _ => hterm a)
      _ = B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hB]
          simp [nsmul_eq_mul]; ring
  have hcard : normSq0S (I := I) g₂ x (s + 1) (diffStep (I := I) g₁ g₂ s S x) ≤
      (Fintype.card (Fin (s + 1) → Fin (Module.finrank Real (TangentSpace I x))) : ℝ) * B ^ 2 :=
    TensorInner.Tensor0S.Coordinates.normSq0S_le_card_of_component_bound (I := I) g₂ x (s + 1) basis hinv
      (diffStep (I := I) g₁ g₂ s S x) B hBnn hcomp
  have hcard_eq :
      (Fintype.card (Fin (s + 1) → Fin (Module.finrank Real (TangentSpace I x))) : ℝ)
        = (Module.finrank ℝ E : ℝ) ^ (s + 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rfl
  calc Real.sqrt (normSq0S (I := I) g₂ x (s + 1) (diffStep (I := I) g₁ g₂ s S x))
        ≤ Real.sqrt
            ((Fintype.card (Fin (s + 1) → Fin (Module.finrank Real (TangentSpace I x))) : ℝ)
              * B ^ 2) := Real.sqrt_le_sqrt hcard
    _ = Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (s + 1)) * B := by
        rw [hcard_eq, Real.sqrt_mul (by positivity), Real.sqrt_sq hBnn]
    _ = (s : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (s + 1)) * NA * NS := by
        rw [hB]; ring

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem diff_swap
    (cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M)
    (w u : TangentSpace I x) :
    ((CovariantDerivative.difference cov cov' x) w) u
      = -(((CovariantDerivative.difference cov' cov x) w) u) := by
  obtain ⟨σ, hσ⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x w
  have hd1 := IsCovariantDerivativeOn.difference_apply
    (hcov := cov.isCovariantDerivativeOnUniv) (hcov' := cov'.isCovariantDerivativeOnUniv)
    (σ := fun p => (σ p : TangentSpace I p)) (x := x) (hx := trivial)
    (σ.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
  have hd2 := IsCovariantDerivativeOn.difference_apply
    (hcov := cov'.isCovariantDerivativeOnUniv) (hcov' := cov.isCovariantDerivativeOnUniv)
    (σ := fun p => (σ p : TangentSpace I p)) (x := x) (hx := trivial)
    (σ.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
  have h1 : ((CovariantDerivative.difference cov cov' x) w) u
      = (cov (fun p => σ p) x) u - (cov' (fun p => σ p) x) u := by
    have h := congrArg (fun L : TangentSpace I x →L[Real] TangentSpace I x => L u) hd1
    rw [← hσ]
    simpa only [CovariantDerivative.difference, sub_apply] using h
  have h2 : ((CovariantDerivative.difference cov' cov x) w) u
      = (cov' (fun p => σ p) x) u - (cov (fun p => σ p) x) u := by
    have h := congrArg (fun L : TangentSpace I x →L[Real] TangentSpace I x => L u) hd2
    rw [← hσ]
    simpa only [CovariantDerivative.difference, sub_apply] using h
  rw [h1, h2]; abel

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem connectionDifferenceTensor_normSqRS_swap
    (g₀ : SmoothRiemannianMetric I M)
    (cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M) :
    normSqRS (I := I) (g := g₀) (x := x) 1 2 (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) cov cov' x)
      = normSqRS (I := I) (g := g₀) (x := x) 1 2 (TensorNabla.Tensor0S.connectionDifferenceTensorAt
        (I := I) cov' cov x) := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g₀ x
  have hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g₀ x basis
      (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    intro i j
    constructor <;> simp [TensorInner.Tensor0S.Coordinates.identityInvMetric, TensorInner.Tensor0S.Coordinates.diagonalInvMetric, hON]
  rw [TensorInner.TensorRS.normSqRS_identity_eq_componentL2SqRS (I := I) g₀ x 1 2 basis hinv
      (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) cov cov' x),
    TensorInner.TensorRS.normSqRS_identity_eq_componentL2SqRS (I := I) g₀ x 1 2 basis hinv
      (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) cov' cov x)]
  unfold TensorInner.TensorRS.componentL2SqRS
  refine Finset.sum_congr rfl (fun up _ => Finset.sum_congr rfl (fun low _ => ?_))
  have hup : up = (fun _ : Fin 1 => up 0) := by funext i; fin_cases i; rfl
  have hlow : low = (fun q : Fin 2 => if q = 0 then low 0 else low 1) := by
    funext q; fin_cases q <;> rfl
  have hc1 :
      TensorField.Coordinates.componentRSField (I := I) basis (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) cov cov' x) up low
        = basis.coord (up 0)
          ((CovariantDerivative.difference cov cov' x (basis (low 1))) (basis (low 0))) := by
    rw [TensorField.Coordinates.componentRSField_congr_slots basis
      (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) cov cov' x) hup hlow]
    exact TensorNabla.Tensor0S.componentRS_connectionDifferenceTensorAt (I := I) basis cov cov' (low 0) (low 1) (up 0)
  have hc2 :
      TensorField.Coordinates.componentRSField (I := I) basis (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) cov' cov x) up low
        = basis.coord (up 0)
          ((CovariantDerivative.difference cov' cov x (basis (low 1))) (basis (low 0))) := by
    rw [TensorField.Coordinates.componentRSField_congr_slots basis
      (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) cov' cov x) hup hlow]
    exact TensorNabla.Tensor0S.componentRS_connectionDifferenceTensorAt (I := I) basis cov' cov (low 0) (low 1) (up 0)
  rw [hc1, hc2, diff_swap cov cov' x (basis (low 1)) (basis (low 0)), map_neg]
  ring

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem metricCovDeriv_self_one_zero (g : SmoothRiemannianMetric I M) (x : M) :
    metricCovDeriv (I := I) g g 1 x = 0 := by
  classical
  have : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by change IsManifold I ∞ M; infer_instance
  refine ContinuousMultilinearMap.ext (fun w => ?_)
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (w 0)
  have hw : w = Fin.cons (X x) (Fin.tail w) := by
    rw [hX]; exact (Fin.cons_self_tail w).symm
  have hbase : metricCovDeriv (I := I) g g 0 = MetricCompatibility.Tensor.metricTensorField (I := I) g := rfl
  conv_lhs => rw [hw]
  erw [metricCovDeriv_one_apply_section (I := I) g g X x (Fin.tail w), hbase,
    MetricCompatibility.Tensor.nabla_metric_zero (I := I) (leviCivitaConnection (I := I) g) g
      (leviCivitaConnection_isMetricCompatible (I := I) g) X x]
  rfl

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem metricDeriv_eq_covDeriv_norm (g₁ g₂ : SmoothRiemannianMetric I M) (x : M) :
    metricDerivNorm (I := I) 1 g₂ g₁ g₁ x = metricCovDerivNorm (I := I) 1 g₂ g₁ x := by
  unfold metricDerivNorm metricCovDerivNorm metricDiffCovDerivAt
  have h0 : metricCovDeriv (I := I) g₂ g₁ 1 x - metricCovDeriv (I := I) g₁ g₁ 1 x
      = metricCovDeriv (I := I) g₂ g₁ 1 x := by
    rw [metricCovDeriv_self_one_zero (I := I) g₁ x]; abel
  rw [h0]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem diffStep_jet_one_le
    {K : Set M} (g₁ g₂ : SmoothRiemannianMetric I M) (s : ℕ)
    (S : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    {Λ Λ' : Real}
    (hEq : MetricUniformEquivalentOn (I := I) K g₁ g₂ Λ)
    (hjet : MetricCovDerivOrderBoundOn (I := I) K 1 g₂ g₁ Λ')
    {x : M} (hx : x ∈ K) :
    Real.sqrt (normSq0S (I := I) g₂ x (s + 1) (diffStep (I := I) g₁ g₂ s S x)) ≤
      (s : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (s + 1)) *
        ((3 / 2 : Real) * (Real.sqrt (Λ ^ 3) * Λ')) *
        Real.sqrt (normSq0S (I := I) g₂ x s (S x)) := by
  have : IsManifold I 2 M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  have : IsManifold I (1 + 1) M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide : ((1 : WithTop ℕ∞) + 1) ≤ ∞)
  have : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by change IsManifold I ∞ M; infer_instance
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := 1)
  have hconn :
      Real.sqrt (normSqRS (I := I) (g := g₂) (x := x) 1 2
          (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I)
            (leviCivitaConnection (I := I) g₁)
            (leviCivitaConnection (I := I) g₂) x)) ≤
        (3 / 2 : Real) * (Real.sqrt (Λ ^ 3) * Λ') := by
    rw [connectionDifferenceTensor_normSqRS_swap g₂ (leviCivitaConnection (I := I) g₁)
      (leviCivitaConnection (I := I) g₂) x]
    calc
      Real.sqrt (normSqRS (I := I) (g := g₂) (x := x) 1 2
            (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I)
              (leviCivitaConnection (I := I) g₂)
              (leviCivitaConnection (I := I) g₁) x))
          ≤ (3 / 2 : Real) * (Real.sqrt (Λ ^ 3) * metricDerivNorm (I := I) 1 g₂ g₁ g₁ x) :=
            Curvature.lcDiff_norm_le (I := I) g₁ g₂ hEq hx
      _ = (3 / 2 : Real) * (Real.sqrt (Λ ^ 3) * metricCovDerivNorm (I := I) 1 g₂ g₁ x) := by
            rw [metricDeriv_eq_covDeriv_norm]
      _ ≤ (3 / 2 : Real) * (Real.sqrt (Λ ^ 3) * Λ') :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hjet x hx) (Real.sqrt_nonneg _)) (by norm_num)
  refine le_trans (diffStep_norm_le (I := I) g₁ g₂ s S x) ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_left hconn (by positivity)

omit
  [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M] in
theorem covStepDiff_norm_le
    (g₁ g₂ : SmoothRiemannianMetric I M) (s : ℕ)
    (S : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (x : M) {CA : ℝ} (hCA : 0 ≤ CA)
    (hA1 : ∀ (v w u : TangentSpace I x),
      Real.sqrt (g₂.inner x
          (covDerivConnectionDifference (I := I) g₂ g₁
            (smoothExtensionTangent (I := I) x v)
            (smoothExtensionTangent (I := I) x w)
            (smoothExtensionTangent (I := I) x u) x)
          (covDerivConnectionDifference (I := I) g₂ g₁
            (smoothExtensionTangent (I := I) x v)
            (smoothExtensionTangent (I := I) x w)
            (smoothExtensionTangent (I := I) x u) x)) ≤
        CA * Real.sqrt (g₂.inner x v v) * Real.sqrt (g₂.inner x w w) *
          Real.sqrt (g₂.inner x u u)) :
    Real.sqrt (normSq0S (I := I) g₂ x (s + 2)
        (covStep (I := I) g₂ (s + 1) (diffStep (I := I) g₁ g₂ s S) x)) ≤
      (s : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (s + 2)) *
        (CA * Real.sqrt (normSq0S (I := I) g₂ x s (S x)) +
          Real.sqrt (normSqRS (I := I) (g := g₂) (x := x) 1 2
            (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I)
              (leviCivitaConnection (I := I) g₁)
              (leviCivitaConnection (I := I) g₂) x)) *
            Real.sqrt (normSq0S (I := I) g₂ x (s + 1)
              (covStep (I := I) g₂ s S x))) := by
  classical
  have : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  have : IsManifold I (1 + 1) M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞)
      (by decide : ((1 : WithTop ℕ∞) + 1) ≤ ∞)
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M -> Type _) I :=
    TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := 1)
  have hbasis : ∃ basis :
      Module.Basis (Fin (Module.finrank Real (TangentSpace I x))) Real (TangentSpace I x),
      (∀ i j, g₂.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0) ∧
        TensorInner.Cotangent.MetricInverseInBasis (I := I) g₂ x basis
          (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    let D := (TensorInner.Fiber.tangentMetricData (I := I) g₂ x).metric
    let : InnerProductSpace.Core Real (TangentSpace I x) := D.toCore
    let : NormedAddCommGroup (TangentSpace I x) :=
      @InnerProductSpace.Core.toNormedAddCommGroup Real (TangentSpace I x) _ _ _ D.toCore
    let : InnerProductSpace Real (TangentSpace I x) :=
      @InnerProductSpace.ofCore Real (TangentSpace I x) _ _ _ D.toCore.toCore
    let ob := stdOrthonormalBasis Real (TangentSpace I x)
    let basis := ob.toBasis
    have hON : ∀ i j, g₂.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0 := by
      intro i j
      have hinner : Inner.inner Real (ob i) (ob j) = D.inner (ob i) (ob j) :=
        MetricFiberData.toCore_inner D (ob i) (ob j)
      change g₂.inner x (ob.toBasis i) (ob.toBasis j) = if i = j then (1 : Real) else 0
      rw [← TensorInner.Fiber.MetricData.TangentMetricData.realizes_inner
        (TensorInner.Fiber.tangentMetricData (I := I) g₂ x) (ob.toBasis i) (ob.toBasis j)]
      change D.inner (ob i) (ob j) = if i = j then (1 : Real) else 0
      rw [← hinner]
      exact ob.inner_eq_ite i j
    have hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g₂ x basis
        (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
      intro i j
      constructor <;> simp [TensorInner.Tensor0S.Coordinates.identityInvMetric, TensorInner.Tensor0S.Coordinates.diagonalInvMetric, hON, -Finset.univ_eq_empty]
    exact ⟨basis, hON, hinv⟩
  obtain ⟨basis, hON, hinv⟩ := hbasis
  have hbnorm : ∀ i, Real.sqrt (g₂.inner x (basis i) (basis i)) = 1 := by
    intro i; rw [hON i i]; simp
  set NA := Real.sqrt (normSqRS (I := I) (g := g₂) (x := x) 1 2
    (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I)
      (leviCivitaConnection (I := I) g₁)
      (leviCivitaConnection (I := I) g₂) x)) with hNA
  set NS := Real.sqrt (normSq0S (I := I) g₂ x s (S x)) with hNS
  set NcovS := Real.sqrt (normSq0S (I := I) g₂ x (s + 1) (covStep (I := I) g₂ s S x)) with hNcovS
  have hNAnn : 0 ≤ NA := Real.sqrt_nonneg _
  have hNSnn : 0 ≤ NS := Real.sqrt_nonneg _
  have hNcovS_nn : 0 ≤ NcovS := Real.sqrt_nonneg _
  set B : ℝ := (s : ℝ) * CA * NS + (s : ℝ) * NA * NcovS with hB
  have hBnn : 0 ≤ B := by
    rw [hB]
    exact add_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg s) hCA) hNSnn)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg s) hNAnn) hNcovS_nn)
  clear_value NA NS NcovS B
  have hcomp : ∀ φ : Fin (s + 2) → Fin (Module.finrank Real (TangentSpace I x)),
      |TensorField.Coordinates.component0S (I := I) basis
        (covStep (I := I) g₂ (s + 1) (diffStep (I := I) g₁ g₂ s S) x) φ| ≤ B := by
    intro φ
    rw [TensorField.Coordinates.component0S_apply]
    let Wsec : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
      ContMDiffSection.mk (smoothExtensionTangent (I := I) x (basis (φ 0)))
        (smoothExtensionTangent_contMDiff (I := I) x (basis (φ 0)))
    let Vsec : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
      ContMDiffSection.mk (smoothExtensionTangent (I := I) x (basis (φ (Fin.succ 0))))
        (smoothExtensionTangent_contMDiff (I := I) x (basis (φ (Fin.succ 0))))
    let Zsec : Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
      fun a => ContMDiffSection.mk (smoothExtensionTangent (I := I) x (basis (φ a.succ.succ)))
        (smoothExtensionTangent_contMDiff (I := I) x (basis (φ a.succ.succ)))
    have hWval : Wsec x = basis (φ 0) := smoothExtensionTangent_eq (I := I) x (basis (φ 0))
    have hVval : Vsec x = basis (φ (Fin.succ 0)) :=
      smoothExtensionTangent_eq (I := I) x (basis (φ (Fin.succ 0)))
    have hZval : ∀ a : Fin s, Zsec a x = basis (φ a.succ.succ) :=
      fun a => smoothExtensionTangent_eq (I := I) x (basis (φ a.succ.succ))
    have hA1sec : ∀ a : Fin s,
        Real.sqrt (g₂.inner x
          (covDerivConnectionDifference (I := I) g₂ g₁ (fun y : M => Wsec y)
            (fun y : M => Vsec y) (fun y : M => Zsec a y) x)
          (covDerivConnectionDifference (I := I) g₂ g₁ (fun y : M => Wsec y)
            (fun y : M => Vsec y) (fun y : M => Zsec a y) x)) ≤ CA := by
      intro a
      have h := hA1 (basis (φ 0)) (basis (φ (Fin.succ 0))) (basis (φ a.succ.succ))
      simp only [hbnorm, mul_one] at h
      exact h
    clear_value Wsec Vsec Zsec
    have htuple : (fun j : Fin (s + 2) => basis (φ j)) =
        Fin.cons (Wsec x) (Fin.cons (Vsec x) (fun a : Fin s => Zsec a x)) := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · exact hWval.symm
      · refine Fin.cases ?_ (fun k => ?_) i
        · exact hVval.symm
        · exact (hZval k).symm
    rw [htuple, diffStep_leibniz_eval (I := I) g₁ g₂ s S Wsec Vsec Zsec x]
    have hX : ∀ a : Fin s,
        |(S x) (Function.update (fun b : Fin s => Zsec b x) a
            (covDerivConnectionDifference (I := I) g₂ g₁ (fun y : M => Wsec y) (fun y : M => Vsec y)
              (fun y : M => Zsec a y) x))| ≤ NS * CA := by
      intro a
      have hcs := TensorInner.Tensor0S.Coordinates.abs_apply_le_sqrt_normSq0S (I := I) g₂ x s basis hON (S x)
        (Function.update (fun b : Fin s => Zsec b x) a
          (covDerivConnectionDifference (I := I) g₂ g₁ (fun y : M => Wsec y) (fun y : M => Vsec y)
            (fun y : M => Zsec a y) x))
      have hprodX :
          (∏ b : Fin s, Real.sqrt (g₂.inner x
              ((Function.update (fun b' : Fin s => Zsec b' x) a
                  (covDerivConnectionDifference (I := I) g₂ g₁ (fun y : M => Wsec y) (fun y : M => Vsec y)
                    (fun y : M => Zsec a y) x)) b)
              ((Function.update (fun b' : Fin s => Zsec b' x) a
                  (covDerivConnectionDifference (I := I) g₂ g₁ (fun y : M => Wsec y) (fun y : M => Vsec y)
                    (fun y : M => Zsec a y) x)) b)))
            = Real.sqrt (g₂.inner x
                (covDerivConnectionDifference (I := I) g₂ g₁ (fun y : M => Wsec y) (fun y : M => Vsec y)
                  (fun y : M => Zsec a y) x)
                (covDerivConnectionDifference (I := I) g₂ g₁ (fun y : M => Wsec y) (fun y : M => Vsec y)
                  (fun y : M => Zsec a y) x)) := by
        rw [Finset.prod_eq_single a
          (fun b _ hb => by rw [Function.update_of_ne hb, hZval b]; exact hbnorm (φ b.succ.succ))
          (fun ha => absurd (Finset.mem_univ a) ha), Function.update_self]
      rw [hprodX, ← hNS] at hcs
      refine le_trans hcs (mul_le_mul_of_nonneg_left ?_ hNSnn)
      exact hA1sec a
    have hY : ∀ a : Fin s,
        |(covStep (I := I) g₂ s S x)
            (Fin.cons (Wsec x) (Function.update (fun b : Fin s => Zsec b x) a
              ((CovariantDerivative.difference
                  (leviCivitaConnection (I := I) g₁)
                  (leviCivitaConnection (I := I) g₂) x (Zsec a x)) (Vsec x))))|
          ≤ NcovS * NA := by
      intro a
      set tup : Fin (s + 1) → TangentSpace I x :=
        Fin.cons (Wsec x) (Function.update (fun b : Fin s => Zsec b x) a
          ((CovariantDerivative.difference
              (leviCivitaConnection (I := I) g₁)
              (leviCivitaConnection (I := I) g₂) x (Zsec a x)) (Vsec x))) with htup
      have hcs := TensorInner.Tensor0S.Coordinates.abs_apply_le_sqrt_normSq0S (I := I) g₂ x (s + 1) basis hON
        (covStep (I := I) g₂ s S x) tup
      have hprodY :
          (∏ b : Fin (s + 1), Real.sqrt (g₂.inner x (tup b) (tup b)))
            = Real.sqrt (g₂.inner x
                ((CovariantDerivative.difference
                    (leviCivitaConnection (I := I) g₁)
                    (leviCivitaConnection (I := I) g₂) x (Zsec a x)) (Vsec x))
                ((CovariantDerivative.difference
                    (leviCivitaConnection (I := I) g₁)
                    (leviCivitaConnection (I := I) g₂) x (Zsec a x)) (Vsec x))) := by
        rw [htup, Fin.prod_univ_succ, Fin.cons_zero, hWval, hbnorm (φ 0), one_mul]
        simp only [Fin.cons_succ]
        rw [Finset.prod_eq_single a
          (fun b _ hb => by rw [Function.update_of_ne hb, hZval b]; exact hbnorm (φ b.succ.succ))
          (fun ha => absurd (Finset.mem_univ a) ha), Function.update_self]
      rw [hprodY, ← hNcovS] at hcs
      refine le_trans hcs (mul_le_mul_of_nonneg_left ?_ hNcovS_nn)
      have h := connectionDifferenceVec_norm_le (I := I) g₂
        (leviCivitaConnection (I := I) g₁)
        (leviCivitaConnection (I := I) g₂)
        (basis (φ (Fin.succ 0))) (basis (φ a.succ.succ))
      simpa only [hZval, hVval, hbnorm, mul_one, ← hNA] using h
    rw [sub_eq_add_neg]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_neg, abs_neg]
    refine le_trans (add_le_add (Finset.abs_sum_le_sum_abs _ _)
      (Finset.abs_sum_le_sum_abs _ _)) ?_
    refine le_trans (add_le_add (Finset.sum_le_sum (fun a _ => hX a))
      (Finset.sum_le_sum (fun a _ => hY a))) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hB]; apply le_of_eq; ring
  have hcard : normSq0S (I := I) g₂ x (s + 2)
      (covStep (I := I) g₂ (s + 1) (diffStep (I := I) g₁ g₂ s S) x) ≤
      (Fintype.card (Fin (s + 2) → Fin (Module.finrank Real (TangentSpace I x))) : ℝ) * B ^ 2 :=
    TensorInner.Tensor0S.Coordinates.normSq0S_le_card_of_component_bound (I := I) g₂ x (s + 2) basis hinv
      (covStep (I := I) g₂ (s + 1) (diffStep (I := I) g₁ g₂ s S) x) B hBnn hcomp
  have hcard_eq :
      (Fintype.card (Fin (s + 2) → Fin (Module.finrank Real (TangentSpace I x))) : ℝ)
        = (Module.finrank ℝ E : ℝ) ^ (s + 2) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rfl
  calc Real.sqrt (normSq0S (I := I) g₂ x (s + 2)
          (covStep (I := I) g₂ (s + 1) (diffStep (I := I) g₁ g₂ s S) x))
        ≤ Real.sqrt
            ((Fintype.card (Fin (s + 2) → Fin (Module.finrank Real (TangentSpace I x))) : ℝ)
              * B ^ 2) := Real.sqrt_le_sqrt hcard
    _ = Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (s + 2)) * B := by
        rw [hcard_eq, Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg _) _), Real.sqrt_sq hBnn]
    _ = (s : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (s + 2)) * (CA * NS + NA * NcovS) := by
        rw [hB]; ring
    _ = _ := by rw [hNS, hNA, hNcovS]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem covStepDiff_jet_le
    {K : Set M} (g₁ g₂ : SmoothRiemannianMetric I M) (s : ℕ)
    (S : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (x : M) {CA Λ Λ' : ℝ} (hCA : 0 ≤ CA)
    (hA1 : ∀ (v w u : TangentSpace I x),
      Real.sqrt (g₂.inner x
          (covDerivConnectionDifference (I := I) g₂ g₁
            (smoothExtensionTangent (I := I) x v)
            (smoothExtensionTangent (I := I) x w)
            (smoothExtensionTangent (I := I) x u) x)
          (covDerivConnectionDifference (I := I) g₂ g₁
            (smoothExtensionTangent (I := I) x v)
            (smoothExtensionTangent (I := I) x w)
            (smoothExtensionTangent (I := I) x u) x)) ≤
        CA * Real.sqrt (g₂.inner x v v) * Real.sqrt (g₂.inner x w w) *
          Real.sqrt (g₂.inner x u u))
    (hEq : MetricUniformEquivalentOn (I := I) K g₁ g₂ Λ)
    (hjet : MetricCovDerivOrderBoundOn (I := I) K 1 g₂ g₁ Λ')
    (hx : x ∈ K) :
    Real.sqrt (normSq0S (I := I) g₂ x (s + 2)
        (covStep (I := I) g₂ (s + 1) (diffStep (I := I) g₁ g₂ s S) x)) ≤
      (s : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (s + 2)) *
        (CA + (3 / 2 : Real) * (Real.sqrt (Λ ^ 3) * Λ')) *
        (Real.sqrt (normSq0S (I := I) g₂ x s (S x)) +
          Real.sqrt (normSq0S (I := I) g₂ x (s + 1) (covStep (I := I) g₂ s S x))) := by
  have : IsManifold I 2 M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  have : IsManifold I (1 + 1) M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide : ((1 : WithTop ℕ∞) + 1) ≤ ∞)
  have : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by change IsManifold I ∞ M; infer_instance
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := 1)
  have hconn :
      Real.sqrt (normSqRS (I := I) (g := g₂) (x := x) 1 2
          (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I)
            (leviCivitaConnection (I := I) g₁)
            (leviCivitaConnection (I := I) g₂) x)) ≤
        (3 / 2 : Real) * (Real.sqrt (Λ ^ 3) * Λ') := by
    rw [connectionDifferenceTensor_normSqRS_swap g₂ (leviCivitaConnection (I := I) g₁)
      (leviCivitaConnection (I := I) g₂) x]
    calc
      Real.sqrt (normSqRS (I := I) (g := g₂) (x := x) 1 2
            (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I)
              (leviCivitaConnection (I := I) g₂)
              (leviCivitaConnection (I := I) g₁) x))
          ≤ (3 / 2 : Real) * (Real.sqrt (Λ ^ 3) * metricDerivNorm (I := I) 1 g₂ g₁ g₁ x) :=
            Curvature.lcDiff_norm_le (I := I) g₁ g₂ hEq hx
      _ = (3 / 2 : Real) * (Real.sqrt (Λ ^ 3) * metricCovDerivNorm (I := I) 1 g₂ g₁ x) := by
            rw [metricDeriv_eq_covDeriv_norm]
      _ ≤ (3 / 2 : Real) * (Real.sqrt (Λ ^ 3) * Λ') :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hjet x hx) (Real.sqrt_nonneg _)) (by norm_num)
  have hmcnn : (0 : ℝ) ≤ metricCovDerivNorm (I := I) 1 g₂ g₁ x := Real.sqrt_nonneg _
  have hΛ'nn : 0 ≤ Λ' := le_trans hmcnn (hjet x hx)
  refine le_trans (covStepDiff_norm_le (I := I) g₁ g₂ s S x hCA hA1) ?_
  set NS := Real.sqrt (normSq0S (I := I) g₂ x s (S x)) with hNS
  set NcovS := Real.sqrt (normSq0S (I := I) g₂ x (s + 1) (covStep (I := I) g₂ s S x)) with hNcovS
  set NA := Real.sqrt (normSqRS (I := I) (g := g₂) (x := x) 1 2
    (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I)
      (leviCivitaConnection (I := I) g₁)
      (leviCivitaConnection (I := I) g₂) x)) with hNAdef
  have hNSnn : 0 ≤ NS := Real.sqrt_nonneg _
  have hNcovS_nn : 0 ≤ NcovS := Real.sqrt_nonneg _
  have hDnn : 0 ≤ (3 / 2 : Real) * (Real.sqrt (Λ ^ 3) * Λ') := by positivity
  have hstep : CA * NS + NA * NcovS ≤
      (CA + (3 / 2 : Real) * (Real.sqrt (Λ ^ 3) * Λ')) * (NS + NcovS) := by
    have h1 : NA * NcovS ≤ (3 / 2 : Real) * (Real.sqrt (Λ ^ 3) * Λ') * NcovS :=
      mul_le_mul_of_nonneg_right hconn hNcovS_nn
    nlinarith [h1, mul_nonneg hCA hNcovS_nn, mul_nonneg hDnn hNSnn]
  calc (s : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (s + 2)) * (CA * NS + NA * NcovS)
        ≤ (s : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (s + 2)) *
            ((CA + (3 / 2 : Real) * (Real.sqrt (Λ ^ 3) * Λ')) * (NS + NcovS)) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = (s : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (s + 2)) *
          (CA + (3 / 2 : Real) * (Real.sqrt (Λ ^ 3) * Λ')) * (NS + NcovS) := by ring

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem covStepDiff_of_jets
    {K : Set M} (g₁ g₂ : SmoothRiemannianMetric I M) (s : ℕ)
    (S : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (x : M) {Λ Λ' Λ'' : ℝ}
    (hEq : MetricUniformEquivalentOn (I := I) K g₂ g₁ Λ)
    (hJet1 : MetricCovDerivOrderBoundOn (I := I) K 1 g₁ g₂ Λ')
    (hJet2 : MetricCovDerivOrderBoundOn (I := I) K 2 g₁ g₂ Λ'')
    (hJet1' : MetricCovDerivOrderBoundOn (I := I) K 1 g₂ g₁ Λ')
    (hx : x ∈ K) :
    Real.sqrt (normSq0S (I := I) g₂ x (s + 2)
        (covStep (I := I) g₂ (s + 1) (diffStep (I := I) g₁ g₂ s S) x)) ≤
      (s : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (s + 2)) *
        (3 / 2 * Λ ^ 4 * (Λ'' + Λ * Λ' ^ 2) +
          (3 / 2 : Real) * (Real.sqrt (Λ ^ 3) * Λ')) *
        (Real.sqrt (normSq0S (I := I) g₂ x s (S x)) +
          Real.sqrt (normSq0S (I := I) g₂ x (s + 1) (covStep (I := I) g₂ s S x))) := by
  have hJ2nn : (0 : ℝ) ≤ metricCovDerivNorm (I := I) 2 g₁ g₂ x := Real.sqrt_nonneg _
  have hJ1nn : (0 : ℝ) ≤ metricCovDerivNorm (I := I) 1 g₁ g₂ x := Real.sqrt_nonneg _
  have hL''nn : (0 : ℝ) ≤ Λ'' := le_trans hJ2nn (hJet2 x hx)
  have hL'nn : (0 : ℝ) ≤ Λ' := le_trans hJ1nn (hJet1 x hx)
  have hLnn : (0 : ℝ) ≤ Λ := le_trans zero_le_one hEq.1
  have hCA : (0 : ℝ) ≤ 3 / 2 * Λ ^ 4 * (Λ'' + Λ * Λ' ^ 2) := by positivity
  exact covStepDiff_jet_le (I := I) g₁ g₂ s S x hCA
    (fun v w u => DifferentialGeometry.Geometry.Connection.Convergence.covDerivConnectionDifference_gJet_le
      (I := I) hEq hJet1 hJet2 hx v w u)
    (metricUniformEquivalentOn_symm (I := I) hEq) hJet1' hx

end DiffStepNorm
end Geometry.Metric.Convergence.CovariantDerivative

namespace Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

omit [I.Boundaryless] in
theorem sqrt_normSq_covStep_diffStep_le_of_metric_jets
    {K : Set M} (g₁ g₂ : SmoothRiemannianMetric I M) (r : ℕ)
    (S : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) r)
    (x : M) {Λ Λ' Λ'' : ℝ}
    (hEq : MetricUniformEquivalentOn (I := I) K g₂ g₁ Λ)
    (hJet1 : MetricCovDerivOrderBoundOn (I := I) K 1 g₁ g₂ Λ')
    (hJet1' : MetricCovDerivOrderBoundOn (I := I) K 1 g₂ g₁ Λ')
    (hJet2 : MetricCovDerivOrderBoundOn (I := I) K 2 g₁ g₂ Λ'')
    (hx : x ∈ K) :
    Real.sqrt (normSq0S (I := I) g₂ x (r + 2)
        (Convergence.CovariantDerivative.covStep (I := I) g₂ (r + 1) (Convergence.CovariantDerivative.diffStep (I := I) g₁ g₂ r S) x)) ≤
      (r : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (r + 2)) *
        (3 / 2 * Λ ^ 4 * (Λ'' + Λ * Λ' ^ 2) +
          (3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ')) *
        (Real.sqrt (normSq0S (I := I) g₂ x r (S x)) +
          Real.sqrt (normSq0S (I := I) g₂ x (r + 1)
            (Convergence.CovariantDerivative.covStep (I := I) g₂ r S x))) :=
  DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covStepDiff_of_jets (I := I) g₁ g₂ r S x hEq hJet1 hJet2 hJet1' hx

end Geometry.Metric

end DifferentialGeometry

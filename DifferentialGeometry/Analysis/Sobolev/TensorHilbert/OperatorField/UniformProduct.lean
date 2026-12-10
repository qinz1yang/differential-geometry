module

public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.Application
public import DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.UniformRS
public import DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.GridProductBound
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Principal.OperatorFieldApplicationSobolevEstimates
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.Coefficient.PerOrderEnvelopes
public import DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.H1L6
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.OperatorField.LpProduct
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.OperatorField.OperatorFieldCompositionSobolevBounds
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

public section

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Spectral.Tensor.Variational
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem operatorFieldApply_tame
    (g : SmoothRiemannianMetric I M) (b c n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g b c) (A : ℝ),
        0 ≤ A →
        (∀ i, i ≤ n → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g b (c + i) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g b c i Φ).toSection x) ≤ A ^ 2) →
        ∀ W : SmoothCcTensor g 0 b,
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g c (n : ℝ)
              (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g b c Φ W)‖ ≤
            C * A * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g b (n : ℝ) W‖ := by
  classical
  obtain ⟨C0, hC0, hC0bound⟩ :=
    DifferentialGeometry.Analysis.Spectral.app_hs_const
      (I := I) (M := M) g b c n
  let C : ℝ := C0 * Real.sqrt ((n + 1 : ℕ) : ℝ)
  have hC : 0 ≤ C :=
    mul_nonneg hC0 (Real.sqrt_nonneg _)
  refine ⟨C, hC, ?_⟩
  intro Φ A hA hPhi W
  let B : ℕ → ℝ := fun _ => A ^ 2
  have hB_nn : ∀ i, i ≤ n → 0 ≤ B i := fun _ _ => sq_nonneg A
  have hB : ∀ i, i ≤ n → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g b (c + i) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g b c i Φ).toSection x) ≤ B i := by
    intro i hi x
    exact hPhi i hi x
  have hbound := hC0bound Φ B hB_nn hB W
  have hsum :
      (∑ i ∈ Finset.range (n + 1), B i) =
        ((n + 1 : ℕ) : ℝ) * A ^ 2 := by
    simp only [B, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsqrt :
      Real.sqrt (((n + 1 : ℕ) : ℝ) * A ^ 2) =
        Real.sqrt ((n + 1 : ℕ) : ℝ) * A := by
    rw [Real.sqrt_mul (Nat.cast_nonneg (n + 1)), Real.sqrt_sq hA]
  calc
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g c (n : ℝ)
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g b c Φ W)‖ ≤
        C0 * Real.sqrt (∑ i ∈ Finset.range (n + 1), B i) *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g b (n : ℝ) W‖ := hbound
    _ = C * A * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g b (n : ℝ) W‖ := by
      rw [hsum, hsqrt]
      dsimp only [C]
      ring


private lemma grid_two_mul_le
    {Cg C CS CT A B JS JT : ℝ}
    (hC : 0 ≤ C) (hcap : Cg ≤ C)
    (hJS0 : 0 ≤ JS) (hJT0 : 0 ≤ JT)
    (hJS : JS ≤ A ^ 2) (hJT : JT ≤ B ^ 2) :
    Cg * ((CT * B) ^ 2 * JS + (CS * A) ^ 2 * JT) ≤
      C * (CT ^ 2 + CS ^ 2) * A ^ 2 * B ^ 2 := by
  have hinner0 : 0 ≤ (CT * B) ^ 2 * JS + (CS * A) ^ 2 * JT :=
    add_nonneg (mul_nonneg (sq_nonneg _) hJS0) (mul_nonneg (sq_nonneg _) hJT0)
  calc
    Cg * ((CT * B) ^ 2 * JS + (CS * A) ^ 2 * JT)
        ≤ C * ((CT * B) ^ 2 * JS + (CS * A) ^ 2 * JT) :=
      mul_le_mul_of_nonneg_right hcap hinner0
    _ ≤ C * ((CT * B) ^ 2 * A ^ 2 + (CS * A) ^ 2 * B ^ 2) :=
      mul_le_mul_of_nonneg_left
        (add_le_add
          (mul_le_mul_of_nonneg_left hJS (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hJT (sq_nonneg _))) hC
    _ = C * (CT ^ 2 + CS ^ 2) * A ^ 2 * B ^ 2 := by ring

theorem operatorFieldApplication_grad_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (s c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g gBase Λ →
        ∀ (Φ : SmoothCcTensor g (s + 2) c)
          (V : SmoothCcTensor g 0 (s + 1)) (A B : ℝ),
          0 ≤ A → 0 ≤ B →
          (∑ j ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (s + 2) c j Φ‖ ^ 2) ≤ A ^ 2 →
          (∑ j ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 (s + 1) j V‖ ^ 2) ≤ B ^ 2 →
          ‖DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s + 2) (c + 1)
              (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g (s + 2) c Φ)
              (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g 0 (s + 1) V)‖ ≤
            C * A * B := by
  obtain ⟨CS, hCS, hMorS⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.morreyRS_uniform
      (I := I) (M := M) hDim gBase hΛ (s + 2) c
  obtain ⟨CT, hCT, hMorT⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.morreyRS_uniform
      (I := I) (M := M) hDim gBase hΛ 0 (s + 1)
  let Cg : ℝ := gridRSClassC (E := E) (I := I) (M := M) gBase Λ 2 *
    (CT ^ 2 + CS ^ 2)
  have hCg : 0 ≤ Cg :=
    mul_nonneg (gridRSClassC_nonneg (E := E) (I := I) (M := M) gBase Λ 2)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hgrid : ∀ g : SmoothRiemannianMetric I M,
      MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
      MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g gBase Λ →
      MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g gBase Λ →
      ∀ (Φ : SmoothCcTensor g (s + 2) c)
        (V : SmoothCcTensor g 0 (s + 1)) (A B : ℝ),
        0 ≤ A → 0 ≤ B →
        (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (s + 2) c j Φ‖ ^ 2) ≤ A ^ 2 →
        (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 (s + 1) j V‖ ^ 2) ≤ B ^ 2 →
        MeasureTheory.Integrable
            (fun x => ∑ i ∈ Finset.range 3,
              riemannianFiberNormSq (I := I) (M := M) g (s + 2) (c + i) x
                  ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (s + 2) c i Φ).toSection x) *
                ∑ l ∈ Finset.range (3 - i),
                  riemannianFiberNormSq (I := I) (M := M) g 0 ((s + 1) + l) x
                    ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 (s + 1) l V).toSection x))
            (riemannianVolumeMeasure (I := I) (M := M) g) ∧
          (∫ x, (∑ i ∈ Finset.range 3,
              riemannianFiberNormSq (I := I) (M := M) g (s + 2) (c + i) x
                  ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (s + 2) c i Φ).toSection x) *
                ∑ l ∈ Finset.range (3 - i),
                  riemannianFiberNormSq (I := I) (M := M) g 0 ((s + 1) + l) x
                    ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 (s + 1) l V).toSection x))
              ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
            Cg * A ^ 2 * B ^ 2 := by
    intro g hEq hjet1 hjet2 Φ V A B hA hB hΦjet hVjet
    have hSpoint : ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g (s + 2) c x (Φ.toSection x) ≤
          (CS * A) ^ 2 := by
      intro x
      calc
        riemannianFiberNormSq (I := I) (M := M) g (s + 2) c x (Φ.toSection x)
            ≤ CS ^ 2 * ∑ j ∈ Finset.range 3,
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (s + 2) c j Φ‖ ^ 2 :=
          hMorS g hEq hjet1 hjet2 Φ x
        _ ≤ CS ^ 2 * A ^ 2 := mul_le_mul_of_nonneg_left hΦjet (sq_nonneg _)
        _ = (CS * A) ^ 2 := by ring
    have hVpoint : ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x (V.toSection x) ≤
          (CT * B) ^ 2 := by
      intro x
      calc
        riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x (V.toSection x)
            ≤ CT ^ 2 * ∑ j ∈ Finset.range 3,
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 (s + 1) j V‖ ^ 2 :=
          hMorT g hEq hjet1 hjet2 V x
        _ ≤ CT ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_left hVjet (sq_nonneg _)
        _ = (CT * B) ^ 2 := by ring
    obtain ⟨hgridInt, hgridBd⟩ :=
      (grid_rs_bound (I := I) (M := M) g (s + 2) 0 c (s + 1) 2).2
        Φ V (CS * A) (CT * B) (mul_nonneg hCS hA) (mul_nonneg hCT hB)
          hSpoint hVpoint
    refine ⟨hgridInt, le_trans hgridBd ?_⟩
    apply grid_two_mul_le
    · exact gridRSClassC_nonneg (E := E) (I := I) (M := M) gBase Λ 2
    · exact grid_rs_const_le (I := I) (M := M) gBase g hEq 2
    · exact Finset.sum_nonneg (fun j _ => sq_nonneg
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (s + 2) c j Φ‖)
    · exact Finset.sum_nonneg (fun j _ => sq_nonneg
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 (s + 1) j V‖)
    · exact hΦjet
    · exact hVjet
  refine ⟨Real.sqrt Cg, Real.sqrt_nonneg _, ?_⟩
  intro g hEq hjet1 hjet2 Φ V A B hA hB hΦjet hVjet
  obtain ⟨hgridInt, hgridBd⟩ :=
    hgrid g hEq hjet1 hjet2 Φ V A B hA hB hΦjet hVjet
  exact operatorFieldApplication_grad_of_grid (I := I) (M := M) g s c Cg hCg
    Φ V A B hA hB hgridInt hgridBd

private lemma triGrid4_le
    (a b : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    {i : ℕ} (hi : i < 4) :
    (∑ n ∈ Finset.range (i + 1), a n *
        ∑ l ∈ Finset.range (i + 1 - n), b l) ≤
      ∑ n ∈ Finset.range 4, a n *
        ∑ l ∈ Finset.range (4 - n), b l := by
  have hi4 : i + 1 ≤ 4 := by omega
  calc
    (∑ n ∈ Finset.range (i + 1), a n *
        ∑ l ∈ Finset.range (i + 1 - n), b l) ≤
        ∑ n ∈ Finset.range (i + 1), a n *
          ∑ l ∈ Finset.range (4 - n), b l := by
      apply Finset.sum_le_sum
      intro n hn
      apply mul_le_mul_of_nonneg_left _ (ha n)
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega))
      intro l _ _
      exact hb l
    _ ≤ ∑ n ∈ Finset.range 4, a n *
          ∑ l ∈ Finset.range (4 - n), b l := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi4)
      intro n _ _
      exact mul_nonneg (ha n) (Finset.sum_nonneg fun l _ => hb l)

theorem operatorFieldComposition_h3_sup_uniform_bound
    (gBase : SmoothRiemannianMetric I M) (Λ : ℝ) (p r c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        ∀ (Φ : SmoothCcTensor g r c) (W : SmoothCcTensor g p r)
          (A B : ℝ), 0 ≤ A → 0 ≤ B →
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g r c x
              (Φ.toSection x) ≤ A ^ 2) →
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g p r x
              (W.toSection x) ≤ B ^ 2) →
          (∑ j ∈ Finset.range 4,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p c j
              (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W)‖ ^ 2) ≤
            C * (B ^ 2 * ∑ j ∈ Finset.range 4,
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r c j Φ‖ ^ 2 +
              A ^ 2 * ∑ j ∈ Finset.range 4,
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p r j W‖ ^ 2) := by
  classical
  let D : ℝ := ∑ i ∈ Finset.range 4, operatorFieldApplicationGdiag (E := E) i
  let Cg : ℝ := gridRSClassC (E := E) (I := I) (M := M) gBase Λ 3
  let C : ℝ := D * Cg
  have hD : 0 ≤ D := by
    dsimp only [D]
    exact Finset.sum_nonneg (fun i _ => operatorFieldApplicationGdiag_nonneg (E := E) i)
  have hCg : 0 ≤ Cg := by
    simpa only [Cg] using
      gridRSClassC_nonneg (E := E) (I := I) (M := M) gBase Λ 3
  have hC : 0 ≤ C := mul_nonneg hD hCg
  refine ⟨C, hC, ?_⟩
  intro g hEq Φ W A B hA hB hΦpt hWpt
  let grid : M → ℝ := fun x =>
    ∑ n ∈ Finset.range 4,
      riemannianFiberNormSq (I := I) (M := M) g r (c + n) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r c n Φ).toSection x) *
        ∑ l ∈ Finset.range (4 - n),
          riemannianFiberNormSq (I := I) (M := M) g p (r + l) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p r l W).toSection x)
  obtain ⟨hgridInt, hgridBd⟩ :=
    (grid_rs_bound (I := I) (M := M) g r p c r 3).2
      Φ W A B hA hB hΦpt hWpt
  have hgridInt' : Integrable grid
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    simpa only [grid] using hgridInt
  let SΦ : ℝ := ∑ j ∈ Finset.range 4,
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r c j Φ‖ ^ 2
  let SW : ℝ := ∑ j ∈ Finset.range 4,
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p r j W‖ ^ 2
  have hinner : 0 ≤ B ^ 2 * SΦ + A ^ 2 * SW := by
    exact add_nonneg
      (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _))
  have hgridBd' :
      (∫ x, grid x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
        Cg * (B ^ 2 * SΦ + A ^ 2 * SW) := by
    calc
      _ ≤ gridRsConst (I := I) (M := M) g 3 *
          (B ^ 2 * SΦ + A ^ 2 * SW) := by
        simpa only [grid, SΦ, SW] using hgridBd
      _ ≤ Cg * (B ^ 2 * SΦ + A ^ 2 * SW) :=
        mul_le_mul_of_nonneg_right
          (by simpa only [Cg] using
            grid_rs_const_le (I := I) (M := M) gBase g hEq 3)
          hinner
  have hterm : ∀ i ∈ Finset.range 4,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p c i
          (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W)‖ ^ 2 ≤
        operatorFieldApplicationGdiag (E := E) i *
          ∫ x, grid x ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    intro i hi
    have hpoint : ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g p (c + i) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p c i
              (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W)).toSection x) ≤
          operatorFieldApplicationGdiag (E := E) i * grid x := by
      intro x
      refine (riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
        (I := I) (M := M) g i p r c Φ W x).trans ?_
      apply mul_le_mul_of_nonneg_left _ (operatorFieldApplicationGdiag_nonneg (E := E) i)
      simpa only [grid] using
        (triGrid4_le
          (fun n => riemannianFiberNormSq (I := I) (M := M) g r (c + n) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r c n Φ).toSection x))
          (fun l => riemannianFiberNormSq (I := I) (M := M) g p (r + l) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p r l W).toSection x))
          (fun n => riemannianFiberNormSq_nonneg
            (I := I) (M := M) g r (c + n) x _)
          (fun l => riemannianFiberNormSq_nonneg
            (I := I) (M := M) g p (r + l) x _)
          (Finset.mem_range.mp hi))
    have hkey := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
      (I := I) (M := M) g p (c + i)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p c i
        (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W))
      (fun x => operatorFieldApplicationGdiag (E := E) i * grid x)
      (hgridInt'.const_mul (operatorFieldApplicationGdiag (E := E) i)) hpoint
    calc
      _ ≤ ∫ x, operatorFieldApplicationGdiag (E := E) i * grid x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := hkey
      _ = operatorFieldApplicationGdiag (E := E) i *
          ∫ x, grid x ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
        rw [MeasureTheory.integral_const_mul]
  calc
    (∑ i ∈ Finset.range 4,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p c i
          (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W)‖ ^ 2) ≤
        ∑ i ∈ Finset.range 4, operatorFieldApplicationGdiag (E := E) i *
          ∫ x, grid x ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
      Finset.sum_le_sum hterm
    _ = D * ∫ x, grid x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
      dsimp only [D]
      rw [Finset.sum_mul]
    _ ≤ D * (Cg * (B ^ 2 * SΦ + A ^ 2 * SW)) :=
      mul_le_mul_of_nonneg_left hgridBd' hD
    _ = C * (B ^ 2 * SΦ + A ^ 2 * SW) := by
      dsimp only [C]
      ring
    _ = C * (B ^ 2 * ∑ j ∈ Finset.range 4,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r c j Φ‖ ^ 2 +
        A ^ 2 * ∑ j ∈ Finset.range 4,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p r j W‖ ^ 2) := rfl

theorem operatorFieldComposition_h1_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (p r c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g gBase Λ →
        ∀ (Φ : SmoothCcTensor g r c) (W : SmoothCcTensor g p r) (A B : ℝ),
          0 ≤ A → 0 ≤ B →
          (∑ j ∈ Finset.range 2,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r c j Φ‖ ^ 2) ≤ A ^ 2 →
          (∑ j ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p r j W‖ ^ 2) ≤ B ^ 2 →
          ‖(⟨DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W⟩ :
              SmoothCcTensorH1 g p c)‖ ≤ C * A * B := by
  classical
  obtain ⟨Cpt, hCpt, hpt⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.morreyRS_uniform
      (I := I) (M := M) hDim gBase hΛ p r
  obtain ⟨CΦ, hCΦ, hΦ6⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.h1Lp6RS_uniform
      (I := I) (M := M) hDim gBase hΛ r c
  obtain ⟨CG6, hCG6, hG6⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.h1Lp6RS_uniform
      (I := I) (M := M) hDim gBase hΛ p (r + 1)
  obtain ⟨CV, hCV, h63⟩ :=
    DifferentialGeometry.Analysis.Spectral.fiber_lp_three_le_uniform_constant_mul_lp_six
      (I := I) (M := M) gBase Λ
  let CG3 : ℝ := CV * CG6
  let C : ℝ :=
    Cpt + (Cpt + Real.sqrt (Module.finrank ℝ E) * CΦ * CG3)
  have hCG3 : 0 ≤ CG3 := by
    dsimp [CG3]
    exact mul_nonneg hCV hCG6
  refine ⟨C, by
    dsimp [C]
    positivity, ?_⟩
  intro g hEq hjet1 hjet2 Φ W A B hA hB hΦjet hWjet
  have hΦ6' : ∀ S : SmoothCcTensorH1 g r c,
      lpNorm (Integration.L2.Tensor.FiberNormProduct.fiberLpFun g r c S.toCcTensor) 6
          (riemannianVolumeMeasure (I := I) (M := M) g) ≤ CΦ * ‖S‖ := by
    intro S
    change lpNorm (fun x => Real.sqrt
        (riemannianFiberNormSq (I := I) (M := M) g r c x
          (S.toCcTensor.toSection x))) 6
      (riemannianVolumeMeasure (I := I) (M := M) g) ≤ CΦ * ‖S‖
    exact hΦ6 g hEq hjet1 S
  have hG3 : ∀ S : SmoothCcTensorH1 g p (r + 1),
      lpNorm (Integration.L2.Tensor.FiberNormProduct.fiberLpFun g p (r + 1) S.toCcTensor) 3
          (riemannianVolumeMeasure (I := I) (M := M) g) ≤ CG3 * ‖S‖ := by
    intro S
    calc
      _ ≤ CV * lpNorm (Integration.L2.Tensor.FiberNormProduct.fiberLpFun g p (r + 1) S.toCcTensor) 6
          (riemannianVolumeMeasure (I := I) (M := M) g) :=
        h63 g hEq p (r + 1) S.toCcTensor
      _ ≤ CV * (CG6 * ‖S‖) := by
        apply mul_le_mul_of_nonneg_left _ hCV
        change lpNorm (fun x => Real.sqrt
            (riemannianFiberNormSq (I := I) (M := M) g p (r + 1) x
              (S.toCcTensor.toSection x))) 6
          (riemannianVolumeMeasure (I := I) (M := M) g) ≤ CG6 * ‖S‖
        exact hG6 g hEq hjet1 S
      _ = CG3 * ‖S‖ := by
        dsimp [CG3]
        ring
  have hlocal := operator_field_composition_h1_bound_of_embedding_bounds (I := I) (M := M) g p r c
    Cpt CΦ CG3 hCpt hCΦ hCG3 (hpt g hEq hjet1 hjet2) hΦ6' hG3
    Φ W A B hA hB hΦjet hWjet
  simpa only [C] using hlocal

theorem operatorFieldComposition_h2_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (p r c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g gBase Λ →
        ∀ (Φ : SmoothCcTensor g r c) (W : SmoothCcTensor g p r) (A B : ℝ),
          0 ≤ A → 0 ≤ B →
          (∑ j ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r c j Φ‖ ^ 2) ≤ A ^ 2 →
          (∑ j ∈ Finset.range 2,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p r j W‖ ^ 2) ≤ B ^ 2 →
          ‖(⟨DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W⟩ :
              SmoothCcTensorH1 g p c)‖ ≤ C * A * B := by
  classical
  obtain ⟨Cpt, hCpt, hpt⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.morreyRS_uniform
      (I := I) (M := M) hDim gBase hΛ r c
  obtain ⟨CG, hCG, hG6⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.h1Lp6RS_uniform
      (I := I) (M := M) hDim gBase hΛ r (c + 1)
  obtain ⟨CW, hCW, hW6⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.h1Lp6RS_uniform
      (I := I) (M := M) hDim gBase hΛ p r
  obtain ⟨CV, hCV, h63⟩ :=
    DifferentialGeometry.Analysis.Spectral.fiber_lp_three_le_uniform_constant_mul_lp_six
      (I := I) (M := M) gBase Λ
  let CW3 : ℝ := CV * CW
  let C : ℝ :=
    Cpt + (CG * CW3 + Real.sqrt (Module.finrank ℝ E) * Cpt)
  have hCW3 : 0 ≤ CW3 := by
    dsimp only [CW3]
    exact mul_nonneg hCV hCW
  refine ⟨C, by
    dsimp only [C]
    positivity, ?_⟩
  intro g hEq hjet1 hjet2 Φ W A B hA hB hΦjet hWjet
  have hG6' : ∀ S : SmoothCcTensorH1 g r (c + 1),
      lpNorm (Integration.L2.Tensor.FiberNormProduct.fiberLpFun g r (c + 1) S.toCcTensor) 6
          (riemannianVolumeMeasure (I := I) (M := M) g) ≤ CG * ‖S‖ := by
    intro S
    change lpNorm (fun x => Real.sqrt
        (riemannianFiberNormSq (I := I) (M := M) g r (c + 1) x
          (S.toCcTensor.toSection x))) 6
      (riemannianVolumeMeasure (I := I) (M := M) g) ≤ CG * ‖S‖
    exact hG6 g hEq hjet1 S
  have hW3 : ∀ S : SmoothCcTensorH1 g p r,
      lpNorm (Integration.L2.Tensor.FiberNormProduct.fiberLpFun g p r S.toCcTensor) 3
          (riemannianVolumeMeasure (I := I) (M := M) g) ≤ CW3 * ‖S‖ := by
    intro S
    calc
      _ ≤ CV * lpNorm (Integration.L2.Tensor.FiberNormProduct.fiberLpFun g p r S.toCcTensor) 6
          (riemannianVolumeMeasure (I := I) (M := M) g) :=
        h63 g hEq p r S.toCcTensor
      _ ≤ CV * (CW * ‖S‖) := by
        apply mul_le_mul_of_nonneg_left _ hCV
        change lpNorm (fun x => Real.sqrt
            (riemannianFiberNormSq (I := I) (M := M) g p r x
              (S.toCcTensor.toSection x))) 6
          (riemannianVolumeMeasure (I := I) (M := M) g) ≤ CW * ‖S‖
        exact hW6 g hEq hjet1 S
      _ = CW3 * ‖S‖ := by
        dsimp only [CW3]
        ring
  have hlocal := operator_field_composition_h2_bound_of_embedding_bounds (I := I) (M := M) g p r c
    Cpt CG CW3 hCpt hCG hCW3 (hpt g hEq hjet1 hjet2) hG6' hW3
    Φ W A B hA hB hΦjet hWjet
  simpa only [C] using hlocal

private lemma triGrid_le
    (a b : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    {i : ℕ} (hi : i < 3) :
    (∑ n ∈ Finset.range (i + 1), a n *
        ∑ l ∈ Finset.range (i + 1 - n), b l) ≤
      ∑ n ∈ Finset.range 3, a n *
        ∑ l ∈ Finset.range (3 - n), b l := by
  have hi3 : i + 1 ≤ 3 := by omega
  calc
    (∑ n ∈ Finset.range (i + 1), a n *
        ∑ l ∈ Finset.range (i + 1 - n), b l) ≤
        ∑ n ∈ Finset.range (i + 1), a n *
          ∑ l ∈ Finset.range (3 - n), b l := by
      apply Finset.sum_le_sum
      intro n hn
      apply mul_le_mul_of_nonneg_left _ (ha n)
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega)) (fun l _ _ => hb l)
    _ ≤ ∑ n ∈ Finset.range 3, a n *
        ∑ l ∈ Finset.range (3 - n), b l := by
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hi3) (fun n _ _ =>
          mul_nonneg (ha n) (Finset.sum_nonneg (fun l _ => hb l)))

theorem operatorFieldComposition_h2_h2_to_h2_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (p r c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g gBase Λ →
        ∀ (Φ : SmoothCcTensor g r c) (W : SmoothCcTensor g p r) (A B : ℝ),
          0 ≤ A → 0 ≤ B →
          (∑ j ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r c j Φ‖ ^ 2) ≤ A ^ 2 →
          (∑ j ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p r j W‖ ^ 2) ≤ B ^ 2 →
          (∑ j ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p c j
              (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W)‖ ^ 2) ≤
            (C * A * B) ^ 2 := by
  classical
  obtain ⟨Cg, hCg, hgrid⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.grid_rs_uniform
      (I := I) (M := M) hDim gBase hΛ r p c r
  let D : ℝ := ∑ i ∈ Finset.range 3, operatorFieldApplicationGdiag (E := E) i
  have hD : 0 ≤ D := by
    dsimp only [D]
    exact Finset.sum_nonneg (fun i _ => operatorFieldApplicationGdiag_nonneg (E := E) i)
  let K : ℝ := D * Cg
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg hD hCg
  let C : ℝ := Real.sqrt K
  refine ⟨C, Real.sqrt_nonneg _, ?_⟩
  intro g hEq hjet1 hjet2 Φ W A B hA hB hΦ hW
  let grid : M → ℝ := fun x =>
    ∑ n ∈ Finset.range 3,
      riemannianFiberNormSq (I := I) (M := M) g r (c + n) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r c n Φ).toSection x) *
        ∑ l ∈ Finset.range (3 - n),
          riemannianFiberNormSq (I := I) (M := M) g p (r + l) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p r l W).toSection x)
  obtain ⟨hgridInt, hgridBd⟩ :=
    hgrid g hEq hjet1 hjet2 Φ W A B hA hB hΦ hW
  have hgridInt' : Integrable grid
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    simpa only [grid] using hgridInt
  have hterm : ∀ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p c i
          (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W)‖ ^ 2 ≤
        operatorFieldApplicationGdiag (E := E) i *
          ∫ x, grid x ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    intro i hi
    have hpoint : ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g p (c + i) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p c i
              (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W)).toSection x) ≤
          operatorFieldApplicationGdiag (E := E) i * grid x := by
      intro x
      refine (riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
        (I := I) (M := M) g i p r c Φ W x).trans ?_
      apply mul_le_mul_of_nonneg_left _ (operatorFieldApplicationGdiag_nonneg (E := E) i)
      simpa only [grid] using
        (triGrid_le
          (fun n => riemannianFiberNormSq (I := I) (M := M) g r (c + n) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r c n Φ).toSection x))
          (fun l => riemannianFiberNormSq (I := I) (M := M) g p (r + l) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p r l W).toSection x))
          (fun n => riemannianFiberNormSq_nonneg
            (I := I) (M := M) g r (c + n) x _)
          (fun l => riemannianFiberNormSq_nonneg
            (I := I) (M := M) g p (r + l) x _)
          (Finset.mem_range.mp hi))
    have hkey := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
      (I := I) (M := M) g p (c + i)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p c i
        (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W))
      (fun x => operatorFieldApplicationGdiag (E := E) i * grid x)
      (hgridInt'.const_mul (operatorFieldApplicationGdiag (E := E) i)) hpoint
    calc
      _ ≤ ∫ x, operatorFieldApplicationGdiag (E := E) i * grid x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := hkey
      _ = operatorFieldApplicationGdiag (E := E) i *
          ∫ x, grid x ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
        rw [MeasureTheory.integral_const_mul]
  calc
    (∑ i ∈ Finset.range 3,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p c i
          (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W)‖ ^ 2) ≤
        ∑ i ∈ Finset.range 3, operatorFieldApplicationGdiag (E := E) i *
          ∫ x, grid x ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
      Finset.sum_le_sum hterm
    _ = D * ∫ x, grid x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
      dsimp only [D]
      rw [Finset.sum_mul]
    _ ≤ D * (Cg * A ^ 2 * B ^ 2) :=
      mul_le_mul_of_nonneg_left (by simpa only [grid] using hgridBd) hD
    _ = K * A ^ 2 * B ^ 2 := by
      dsimp only [K]
      ring
    _ = (C * A * B) ^ 2 := by
      rw [mul_pow, mul_pow, show C ^ 2 = K by
        simp only [C, Real.sq_sqrt hK]]

end DifferentialGeometry.Analysis.Sobolev

end

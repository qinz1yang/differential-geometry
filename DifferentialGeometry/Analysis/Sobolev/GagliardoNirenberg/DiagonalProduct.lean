module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.GagliardoNirenbergProduct
public import DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.SharpC0JetSum
public import DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.FiberNorm.TensorRS
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Nat
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Monoid.Canonical.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.Finset.BooleanAlgebra
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real

public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg)

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] in
theorem exists_integral_diagonalProductGrid_riemannianFiberNormSq_le
    (g : SmoothRiemannianMetric I M) (r s a : ℕ)
    (ha : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (X : SmoothCcTensor g r s),
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j X‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a + 1 →
          MeasureTheory.Integrable
              (fun x => ∑ n ∈ Finset.range (i + 1),
                ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
                  ∏ m : Fin n,
                    riemannianFiberNormSq (I := I) (M := M) g r (s + e m) x
                      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s (e m) X).toSection x))
              (riemannianVolumeMeasure (I := I) (M := M) g) ∧
            (∫ x, ∑ n ∈ Finset.range (i + 1),
                ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
                  ∏ m : Fin n,
                    riemannianFiberNormSq (I := I) (M := M) g r (s + e m) x
                      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s (e m) X).toSection x)
              ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
              K i * (1 + ∑ j ∈ Finset.range (i + 2),
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j X‖ ^ 2) := by
  classical
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hμfin : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  set μ : MeasureTheory.Measure M := riemannianVolumeMeasure (I := I) (M := M) g with hμ
  have hμfin' : IsFiniteMeasure μ := by rw [hμ]; infer_instance
  set w : ℕ := Module.finrank ℝ E / 2 + 2 with hw_def
  obtain ⟨Cemb, hCemb_nn, hCemb⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
      (I := I) (M := M) g r s
  set Lam : ℝ := Cemb * Real.sqrt (w : ℝ) * R with hLam_def
  have hLam_nn : 0 ≤ Lam := by rw [hLam_def]; positivity
  set Cgn : ℕ → ℝ := fun k =>
    if h : 1 ≤ k then
      (FiberNorm.exists_gagliardoNirenberg_iteratedCovGrad_lpFiberNorm_le_rs
        (I := I) (M := M) g r s k h).choose
    else 0 with hCgn_def
  have hCgn_nn : ∀ k, 0 ≤ Cgn k := by
    intro k
    simp only [hCgn_def]
    split_ifs with h
    · exact (FiberNorm.exists_gagliardoNirenberg_iteratedCovGrad_lpFiberNorm_le_rs
        (I := I) (M := M) g r s k h).choose_spec.1
    · exact le_refl 0
  set Gfun : ℕ → ℝ := fun k =>
    (k : ℝ) * (max Lam (max R (max (Cgn k) 1))) ^ (7 * k) with hGfun_def
  have hGfun_nn : ∀ k, 0 ≤ Gfun k := by
    intro k
    rw [hGfun_def]
    apply mul_nonneg (Nat.cast_nonneg k)
    apply pow_nonneg
    exact le_trans zero_le_one
      (le_trans (le_max_right (Cgn k) 1) (le_trans (le_max_right R _) (le_max_right Lam _)))
  set vol : ℝ := (μ Set.univ).toReal with hvol_def
  have hvol_nn : 0 ≤ vol := ENNReal.toReal_nonneg
  refine ⟨fun k => if k = 0 then vol else
      (∑ n ∈ Finset.range (k + 1), ((Finset.Nat.antidiagonalTuple n k).card : ℝ)) * Gfun k,
    ?_, ?_⟩
  · intro k
    by_cases hk : k = 0
    · simpa [hk] using hvol_nn
    · simp only [hk, ite_false]
      exact mul_nonneg (Finset.sum_nonneg (fun n _ => Nat.cast_nonneg _)) (hGfun_nn k)
  · intro X hball i hi
    set f : ℕ → M → ℝ := fun j x =>
      riemannianFiberNormSq (I := I) (M := M) g r (s + j) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j X).toSection x) with hf_def
    have hnn : ∀ j x, 0 ≤ f j x := fun j x =>
      riemannianFiberNormSq_nonneg (I := I) (M := M) g r (s + j) x _
    have hcont : ∀ j, Continuous (f j) := by
      intro j
      have hc := Integration.L2.SmoothSections.SmoothCcTensor.continuous_inner_self (I := I) (M := M)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j X)
      refine hc.congr (fun x => ?_)
      change DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r (s + j) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j X).toFun x)
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j X).toFun x) =
        riemannianFiberNormSq (I := I) (M := M) g r (s + j) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j X).toSection x)
      exact (riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r (s + j) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j X).toSection x)).symm
    have hint : ∀ j, MeasureTheory.Integrable (f j) μ := by
      intro j
      rw [hμ]
      exact Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g r (s + j)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j X)
    have hint_rpow : ∀ (j : ℕ) (p : ℝ), 0 ≤ p →
        MeasureTheory.Integrable (fun x => (f j x) ^ p) μ := by
      intro j p hp
      have hcp : Continuous (fun x => (f j x) ^ p) :=
        (hcont j).rpow_const (fun x => Or.inr hp)
      exact hcp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hw_le : w ≤ a + 2 := by
      rw [hw_def]
      have h1 : Module.finrank ℝ E / 2 ≤ Module.finrank ℝ E := Nat.div_le_self _ _
      have h2 : Module.finrank ℝ E ≤ a := by omega
      omega
    by_cases hi0 : i = 0
    · subst hi0
      have hgrid0 : (fun x => ∑ n ∈ Finset.range (0 + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n 0, ∏ m : Fin n, f (e m) x) =
            (fun _ : M => (1 : ℝ)) := by
        funext x
        simp only [Nat.zero_add, Finset.sum_range_one, Finset.Nat.antidiagonalTuple_zero_zero,
          Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty]
      refine ⟨?_, ?_⟩
      · rw [hgrid0]; exact MeasureTheory.integrable_const 1
      · rw [hgrid0, MeasureTheory.integral_const, smul_eq_mul, mul_one,
          MeasureTheory.measureReal_def, ← hvol_def]
        have hS_nn : 0 ≤ ∑ j ∈ Finset.range (0 + 2),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j X‖ ^ 2 :=
          Finset.sum_nonneg (fun j _ => sq_nonneg _)
        have h1S : (1 : ℝ) ≤ 1 + ∑ j ∈ Finset.range (0 + 2),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j X‖ ^ 2 := by linarith
        calc vol = vol * 1 := (mul_one _).symm
          _ ≤ vol * (1 + ∑ j ∈ Finset.range (0 + 2),
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j X‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h1S hvol_nn
    · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
      have hNi : ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i X‖ ≤ R := hball i (by omega)
      have hΛsup : ∀ x : M, f 0 x ≤ Lam ^ 2 := by
        intro x
        have hsum_le : (∑ j ∈ Finset.range w,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j X‖ ^ 2) ≤ (w : ℝ) * R ^ 2 := by
          calc (∑ j ∈ Finset.range w, ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j X‖ ^ 2)
              ≤ ∑ j ∈ Finset.range w, R ^ 2 := by
                apply Finset.sum_le_sum
                intro j hj
                have hjw : j < w := Finset.mem_range.mp hj
                have hjle : j ≤ a + 2 := by omega
                exact pow_le_pow_left₀ (norm_nonneg _) (hball j hjle) 2
            _ = (w : ℝ) * R ^ 2 := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hsingle : f 0 x ≤ Cemb ^ 2 * (∑ j ∈ Finset.range w,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j X‖ ^ 2) := by
          simpa only [hf_def, Nat.add_zero, DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero] using hCemb X x
        have hLam_sq : Lam ^ 2 = Cemb ^ 2 * (w : ℝ) * R ^ 2 := by
          rw [hLam_def, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg w)]
        calc f 0 x ≤ Cemb ^ 2 * (∑ j ∈ Finset.range w,
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j X‖ ^ 2) := hsingle
          _ ≤ Cemb ^ 2 * ((w : ℝ) * R ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
          _ = Lam ^ 2 := by rw [hLam_sq]; ring
      have hintFi : (∫ x, f i x ∂μ) ≤ R ^ 2 := by
        have heq : (∫ x, f i x ∂μ) = ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i X‖ ^ 2 := by
          rw [SmoothCcTensor.norm_def, hμ]
          exact (Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
            (I := I) (M := M) g r (s + i) (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i X)).symm
        rw [heq]
        exact pow_le_pow_left₀ (norm_nonneg _) hNi 2
      have hGNspec := (FiberNorm.exists_gagliardoNirenberg_iteratedCovGrad_lpFiberNorm_le_rs
        (I := I) (M := M) g r s i hi1).choose_spec.2
      have hGNP : ∀ j : ℕ, 0 < j → j < i →
          (∫ x, (f j x) ^ ((i : ℝ) / (j : ℝ)) ∂μ) ^ ((j : ℝ) / (i : ℝ)) ≤
            Cgn i * Lam ^ (2 * (1 - (j : ℝ) / (i : ℝ))) *
              R ^ (2 * (j : ℝ) / (i : ℝ)) := by
        intro j hj0 hji
        have hb := hGNspec X Lam hLam_nn hΛsup j hj0 hji
        have hchoose : (FiberNorm.exists_gagliardoNirenberg_iteratedCovGrad_lpFiberNorm_le_rs
            (I := I) (M := M) g r s i hi1).choose = Cgn i := by
          rw [hCgn_def]; simp only [dite_eq_left hi1]
        rw [hchoose] at hb
        refine le_trans hb ?_
        have hnorm : Integration.L2.Pairing.tensorL2Norm (I := I) (M := M) g r (s + i)
            (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i X).toFun =
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i X‖ :=
          (SmoothCcTensor.norm_def (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i X)).symm
        rw [hnorm]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hNi (by positivity))
          (mul_nonneg (hCgn_nn i) (Real.rpow_nonneg hLam_nn _))
      have hterm : ∀ n ∈ Finset.range (i + 1), ∀ e ∈ Finset.Nat.antidiagonalTuple n i,
          MeasureTheory.Integrable (fun x => ∏ m : Fin n, f (e m) x) μ ∧
            (∫ x, ∏ m : Fin n, f (e m) x ∂μ) ≤ Gfun i := by
        intro n hn e he
        have hn_le : n ≤ i := by have := Finset.mem_range.mp hn; omega
        have hsum_e : ∑ m, e m = i := Finset.Nat.mem_antidiagonalTuple.mp he
        have hint_prod : MeasureTheory.Integrable (fun x => ∏ m : Fin n, f (e m) x) μ := by
          have hcp : Continuous (fun x => ∏ m : Fin n, f (e m) x) :=
            continuous_finsetProd Finset.univ (fun m _ => hcont (e m))
          exact hcp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        refine ⟨hint_prod, ?_⟩
        have hres := DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.integral_prod_le_of_gagliardo_nirenberg
          (μ := μ) (f := f) (i := i) hi1 hLam_nn hR (hCgn_nn i) hnn hint hint_rpow hΛsup hintFi hGNP
          hn_le e hsum_e hint_prod
        simpa only [hGfun_def] using hres
      have hgrid_int : MeasureTheory.Integrable
          (fun x => ∑ n ∈ Finset.range (i + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n i, ∏ m : Fin n, f (e m) x) μ := by
        apply MeasureTheory.integrable_finsetSum
        intro n hn
        apply MeasureTheory.integrable_finsetSum
        intro e he
        exact (hterm n hn e he).1
      refine ⟨?_, ?_⟩
      · have hcongr : (fun x => ∑ n ∈ Finset.range (i + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g r (s + e m) x
                  ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s (e m) X).toSection x)) =
            (fun x => ∑ n ∈ Finset.range (i + 1),
              ∑ e ∈ Finset.Nat.antidiagonalTuple n i, ∏ m : Fin n, f (e m) x) := rfl
        rw [hcongr]
        exact hgrid_int
      · have hcongr : (fun x => ∑ n ∈ Finset.range (i + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g r (s + e m) x
                  ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s (e m) X).toSection x)) =
            (fun x => ∑ n ∈ Finset.range (i + 1),
              ∑ e ∈ Finset.Nat.antidiagonalTuple n i, ∏ m : Fin n, f (e m) x) := rfl
        rw [hcongr, MeasureTheory.integral_finsetSum _
          (fun n hn => MeasureTheory.integrable_finsetSum _
            (fun e he => (hterm n hn e he).1))]
        have hinner : ∀ n ∈ Finset.range (i + 1),
            (∫ x, ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
                ∏ m : Fin n, f (e m) x ∂μ) =
              ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
                ∫ x, ∏ m : Fin n, f (e m) x ∂μ := by
          intro n hn
          exact MeasureTheory.integral_finsetSum _
            (fun e he => (hterm n hn e he).1)
        rw [Finset.sum_congr rfl hinner]
        have hle : (∑ n ∈ Finset.range (i + 1),
              ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
                ∫ x, ∏ m : Fin n, f (e m) x ∂μ) ≤
            ∑ n ∈ Finset.range (i + 1),
              ∑ e ∈ Finset.Nat.antidiagonalTuple n i, Gfun i := by
          apply Finset.sum_le_sum
          intro n hn
          apply Finset.sum_le_sum
          intro e he
          exact (hterm n hn e he).2
        have hcard : (∑ n ∈ Finset.range (i + 1),
              ∑ e ∈ Finset.Nat.antidiagonalTuple n i, Gfun i) =
            (∑ n ∈ Finset.range (i + 1),
              ((Finset.Nat.antidiagonalTuple n i).card : ℝ)) * Gfun i := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro n _
          rw [Finset.sum_const, nsmul_eq_mul]
        rw [hcard] at hle
        have hS_nn : 0 ≤ ∑ j ∈ Finset.range (i + 2),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j X‖ ^ 2 :=
          Finset.sum_nonneg (fun j _ => sq_nonneg _)
        have h1S : (1 : ℝ) ≤ 1 + ∑ j ∈ Finset.range (i + 2),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j X‖ ^ 2 := by linarith
        have hKi : (if i = 0 then vol else
            (∑ n ∈ Finset.range (i + 1), ((Finset.Nat.antidiagonalTuple n i).card : ℝ)) *
              Gfun i) =
            (∑ n ∈ Finset.range (i + 1),
              ((Finset.Nat.antidiagonalTuple n i).card : ℝ)) * Gfun i := by
          rw [ite_eq_right hi0]
        dsimp only
        rw [hKi]
        have hK_nn : 0 ≤ (∑ n ∈ Finset.range (i + 1),
            ((Finset.Nat.antidiagonalTuple n i).card : ℝ)) * Gfun i :=
          mul_nonneg (Finset.sum_nonneg (fun n _ => Nat.cast_nonneg _)) (hGfun_nn i)
        calc (∑ n ∈ Finset.range (i + 1),
              ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
                ∫ x, ∏ m : Fin n, f (e m) x ∂μ)
            ≤ (∑ n ∈ Finset.range (i + 1),
                ((Finset.Nat.antidiagonalTuple n i).card : ℝ)) * Gfun i := hle
          _ = (∑ n ∈ Finset.range (i + 1),
                ((Finset.Nat.antidiagonalTuple n i).card : ℝ)) * Gfun i * 1 := by ring
          _ ≤ (∑ n ∈ Finset.range (i + 1),
                ((Finset.Nat.antidiagonalTuple n i).card : ℝ)) * Gfun i *
                (1 + ∑ j ∈ Finset.range (i + 2),
                  ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j X‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h1S hK_nn




end DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg

module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.HigherOrderTame
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.JetIntegral

public section


open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_nonneg)

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Perturbation (gFibreOpBound metricCauchySchwarzBound)
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev (ccTensorBilinSymm ccTensorBilinSymm_contMDiff ccTensorBilinSymm_apply ccTensorBilinSymm_symm)
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction (smoothCcTensorBilinForm ccTensorBilin_apply ccTensorModel)
open DifferentialGeometry.Geometry.TensorField.Mixed (ccTensorMultilinear)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]


private lemma integral_finset_sum_card_le
    {α ι : Type*} {κ : ι → Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (s : Finset ι) (t : (i : ι) → Finset (κ i))
    (f : (i : ι) → κ i → α → ℝ) (B : ℝ)
    (hf : ∀ i ∈ s, ∀ j ∈ t i, MeasureTheory.Integrable (f i j) μ)
    (hB : ∀ i ∈ s, ∀ j ∈ t i, (∫ x, f i j x ∂μ) ≤ B) :
    MeasureTheory.Integrable (fun x => ∑ i ∈ s, ∑ j ∈ t i, f i j x) μ ∧
      (∫ x, ∑ i ∈ s, ∑ j ∈ t i, f i j x ∂μ) ≤
        (∑ i ∈ s, ((t i).card : ℝ)) * B := by
  classical
  have hinner : ∀ i ∈ s, MeasureTheory.Integrable (fun x => ∑ j ∈ t i, f i j x) μ :=
    fun i hi => MeasureTheory.integrable_finsetSum _ (hf i hi)
  refine ⟨MeasureTheory.integrable_finsetSum _ hinner, ?_⟩
  rw [MeasureTheory.integral_finsetSum _ hinner, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [MeasureTheory.integral_finsetSum _ (hf i hi)]
  calc (∑ j ∈ t i, ∫ x, f i j x ∂μ) ≤ ∑ j ∈ t i, B :=
      Finset.sum_le_sum (hB i hi)
    _ = ((t i).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]

omit [BoundarylessManifold I M] in
theorem antidiagonalTupleGrid_integral_ballUniform_tameWindow
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (P : SmoothCcTensor g₀ 0 2),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ),
          MeasureTheory.Integrable
              (fun x => ∑ n ∈ Finset.range (i + 1),
                ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
                  ∏ m : Fin n,
                    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))
              (riemannianVolumeMeasure (I := I) (M := M) g₀) ∧
            (∫ x, ∑ n ∈ Finset.range (i + 1),
                  ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
                    ∏ m : Fin n,
                      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
                ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
              K i * (1 + ∑ j ∈ Finset.range (i + 1),
                ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g₀
  obtain ⟨Cemb, hCemb_nn, hCemb⟩ :=
    DifferentialGeometry.Analysis.Spectral.deTurckSmoothRemainderDiff_supercritical_pointwise_jet_le_fixedWindow
      (I := I) (M := M) g₀ a ha_super
  set Lam : ℝ := Cemb * Real.sqrt ((a + 1 + 1 : ℕ) : ℝ) * R with hLam
  have hLam_nn : 0 ≤ Lam := by
    rw [hLam]
    exact mul_nonneg (mul_nonneg hCemb_nn (Real.sqrt_nonneg _)) hR
  set Cgn : ℕ → ℝ := fun k =>
    if h : 1 ≤ k then
      (DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.FiberNorm.exists_gagliardoNirenberg_iteratedCovGrad_lpFiberNorm_le_rs
        (I := I) (M := M) g₀ 0 2 k h).choose
    else 0 with hCgn
  have hCgn_nn : ∀ k, 0 ≤ Cgn k := by
    intro k
    simp only [hCgn]
    split_ifs with h
    · exact (DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.FiberNorm.exists_gagliardoNirenberg_iteratedCovGrad_lpFiberNorm_le_rs
        (I := I) (M := M) g₀ 0 2 k h).choose_spec.1
    · exact le_refl 0
  set Gfun : ℕ → ℝ := fun k => (k : ℝ) * (max Lam (max (Cgn k) 1)) ^ (7 * k) with hGfun
  have hGfun_nn : ∀ k, 0 ≤ Gfun k := by
    intro k
    rw [hGfun]
    apply mul_nonneg (Nat.cast_nonneg k)
    apply pow_nonneg
    exact le_trans zero_le_one
      (le_trans (le_max_right (Cgn k) 1) (le_max_right Lam _))
  set vol : ℝ := ((riemannianVolumeMeasure (I := I) (M := M) g₀) Set.univ).toReal with hvol
  have hvol_nn : 0 ≤ vol := ENNReal.toReal_nonneg
  have hK_nn : ∀ k, 0 ≤ (∑ n ∈ Finset.range (k + 1),
      ((Finset.Nat.antidiagonalTuple n k).card : ℝ)) * Gfun k + vol := by
    intro k
    exact add_nonneg
      (mul_nonneg (Finset.sum_nonneg (fun n _ => Nat.cast_nonneg _)) (hGfun_nn k)) hvol_nn
  refine ⟨fun k => (∑ n ∈ Finset.range (k + 1),
      ((Finset.Nat.antidiagonalTuple n k).card : ℝ)) * Gfun k + vol, hK_nn, ?_⟩
  intro P hPball i
  have hwin_nn : 0 ≤ ∑ j ∈ Finset.range (i + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hone_le : (1 : ℝ) ≤ 1 + ∑ j ∈ Finset.range (i + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := le_add_of_nonneg_right hwin_nn
  by_cases hi0 : i = 0
  · subst hi0
    have hgrid0 : (fun x => ∑ n ∈ Finset.range (0 + 1),
        ∑ e ∈ Finset.Nat.antidiagonalTuple n 0, ∏ m : Fin n,
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) = (fun _ : M => (1 : ℝ)) := by
      funext x
      simp only [Nat.zero_add, Finset.sum_range_one, Finset.Nat.antidiagonalTuple_zero_zero,
        Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty]
    refine ⟨?_, ?_⟩
    · rw [hgrid0]; exact MeasureTheory.integrable_const 1
    · rw [hgrid0, MeasureTheory.integral_const, smul_eq_mul, mul_one,
        MeasureTheory.measureReal_def, ← hvol]
      calc vol ≤ ((∑ n ∈ Finset.range (0 + 1),
              ((Finset.Nat.antidiagonalTuple n 0).card : ℝ)) * Gfun 0 + vol) * 1 := by
            rw [mul_one]
            exact le_add_of_nonneg_left
              (mul_nonneg (Finset.sum_nonneg (fun n _ => Nat.cast_nonneg _)) (hGfun_nn 0))
        _ ≤ ((∑ n ∈ Finset.range (0 + 1),
              ((Finset.Nat.antidiagonalTuple n 0).card : ℝ)) * Gfun 0 + vol) *
            (1 + ∑ j ∈ Finset.range (0 + 1),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hone_le (hK_nn 0)
  · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
    have hΛsup : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x (P.toSection x) ≤
        Lam ^ 2 := by
      intro x
      have hsum_le : ∑ j ∈ Finset.range (a + 1 + 1),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 ≤ ((a + 1 + 1 : ℕ) : ℝ) * R ^ 2 := by
        calc ∑ j ∈ Finset.range (a + 1 + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2
            ≤ ∑ j ∈ Finset.range (a + 1 + 1), R ^ 2 := by
              apply Finset.sum_le_sum
              intro j hj
              have hjle : j ≤ a + 2 := Nat.le_of_lt (Finset.mem_range.mp hj)
              exact pow_le_pow_left₀ (norm_nonneg _) (hPball j hjle) 2
          _ = ((a + 1 + 1 : ℕ) : ℝ) * R ^ 2 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hsingle : riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x (P.toSection x) ≤
          ∑ m ∈ Finset.range 3, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + m) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m P).toSection x) := by
        have h0mem : (0 : ℕ) ∈ Finset.range 3 := by norm_num
        have hsl := Finset.single_le_sum
          (f := fun m => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + m) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m P).toSection x))
          (fun m _ => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + m) x _) h0mem
        simpa only [Nat.add_zero, CovariantGradient.iteratedCovGrad_zero] using hsl
      have hLam2 : Lam ^ 2 = Cemb ^ 2 * ((a + 1 + 1 : ℕ) : ℝ) * R ^ 2 := by
        rw [hLam, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hchain : ∑ m ∈ Finset.range 3, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + m) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m P).toSection x) ≤ Lam ^ 2 := by
        refine le_trans (hCemb P x) ?_
        rw [hLam2]
        calc Cemb ^ 2 * ∑ j ∈ Finset.range (a + 1 + 1),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2
            ≤ Cemb ^ 2 * (((a + 1 + 1 : ℕ) : ℝ) * R ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = Cemb ^ 2 * ((a + 1 + 1 : ℕ) : ℝ) * R ^ 2 := (mul_assoc _ _ _).symm
      exact le_trans hsingle hchain
    have hGNspec := (DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.FiberNorm.exists_gagliardoNirenberg_iteratedCovGrad_lpFiberNorm_le_rs
      (I := I) (M := M) g₀ 0 2 i hi1).choose_spec.2
    have hGNP : ∀ j : ℕ, 0 < j → j < i →
        (∫ x, (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) ^ ((i : ℝ) / (j : ℝ))
            ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ^ ((j : ℝ) / (i : ℝ)) ≤
          Cgn i * Lam ^ (2 * (1 - (j : ℝ) / (i : ℝ))) *
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i P‖ ^ (2 * (j : ℝ) / (i : ℝ)) := by
      intro j hj0 hji
      have hb := hGNspec P Lam hLam_nn hΛsup j hj0 hji
      have hchoose : (DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.FiberNorm.exists_gagliardoNirenberg_iteratedCovGrad_lpFiberNorm_le_rs
          (I := I) (M := M) g₀ 0 2 i hi1).choose = Cgn i := by
        rw [hCgn]; simp only [dite_eq_left hi1]
      rw [hchoose] at hb
      have hnorm : Integration.L2.Pairing.tensorL2Norm (I := I) g₀ 0 (2 + i)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i P).toFun = ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i P‖ :=
        (SmoothCcTensor.norm_def (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i P)).symm
      rw [hnorm] at hb
      exact hb
    have hPT : ∀ n ∈ Finset.range (i + 1), ∀ e ∈ Finset.Nat.antidiagonalTuple n i,
        MeasureTheory.Integrable (fun x => ∏ m : Fin n,
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))
          (riemannianVolumeMeasure (I := I) (M := M) g₀) ∧
        (∫ x, ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
            ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
          Gfun i * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i P‖ ^ 2 := by
      intro n hn e he
      have hn_le : n ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      have hsum_e : ∑ m, e m = i := Finset.Nat.mem_antidiagonalTuple.mp he
      have hres := grid_prod_int_le (I := I) (M := M) g₀ P
        (norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i P)) i hi1 hLam_nn hΛsup
        (le_refl _) (hCgn_nn i) hGNP n hn_le e hsum_e
      refine ⟨hres.1, ?_⟩
      refine le_trans hres.2 (le_of_eq ?_)
      simp only [hGfun]
    have hgrid := @integral_finset_sum_card_le M ℕ (fun n => Fin n → ℕ) (borel M)
      (riemannianVolumeMeasure (I := I) (M := M) g₀) (Finset.range (i + 1))
      (fun n => Finset.Nat.antidiagonalTuple n i)
      (fun n e x => ∏ m : Fin n,
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))
      (Gfun i * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i P‖ ^ 2)
      (fun n hn e he => (hPT n hn e he).1)
      (fun n hn e he => (hPT n hn e he).2)
    refine ⟨hgrid.1, le_trans hgrid.2 ?_⟩
    have htop_le : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i P‖ ^ 2 ≤
        1 + ∑ j ∈ Finset.range (i + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
      have hmem : i ∈ Finset.range (i + 1) := Finset.mem_range.mpr (Nat.lt_succ_self i)
      exact le_trans (Finset.single_le_sum
        (f := fun j => ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)
        (fun j _ => sq_nonneg _) hmem) (le_add_of_nonneg_left zero_le_one)
    have hcard_nn : 0 ≤ ∑ n ∈ Finset.range (i + 1),
        ((Finset.Nat.antidiagonalTuple n i).card : ℝ) :=
      Finset.sum_nonneg (fun n _ => Nat.cast_nonneg _)
    calc (∑ n ∈ Finset.range (i + 1), ((Finset.Nat.antidiagonalTuple n i).card : ℝ)) *
            (Gfun i * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i P‖ ^ 2)
        = ((∑ n ∈ Finset.range (i + 1), ((Finset.Nat.antidiagonalTuple n i).card : ℝ)) *
            Gfun i) * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i P‖ ^ 2 := (mul_assoc _ _ _).symm
      _ ≤ ((∑ n ∈ Finset.range (i + 1), ((Finset.Nat.antidiagonalTuple n i).card : ℝ)) *
            Gfun i) * (1 + ∑ j ∈ Finset.range (i + 1),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) :=
          mul_le_mul_of_nonneg_left htop_le (mul_nonneg hcard_nn (hGfun_nn i))
      _ ≤ ((∑ n ∈ Finset.range (i + 1), ((Finset.Nat.antidiagonalTuple n i).card : ℝ)) *
            Gfun i + vol) * (1 + ∑ j ∈ Finset.range (i + 1),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hvol_nn)
            (le_trans zero_le_one hone_le)

end Spectral
end Analysis
end DifferentialGeometry

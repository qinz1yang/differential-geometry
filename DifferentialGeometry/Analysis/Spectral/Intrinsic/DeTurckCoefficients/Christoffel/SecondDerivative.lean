module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Christoffel.Perturbation
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Tactic
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.InverseGram.Perturbation
public import DifferentialGeometry.Analysis.Calculus.ProductPerturbation
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Connection.ChristoffelSecondDerivative

public section
section

open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Christoffel

open scoped ContDiff Manifold _root_.Topology BigOperators
open DifferentialGeometry.Analysis.Integration.Measure.Family

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma abs_mul3_le {a b c A B C : ℝ}
    (hA_nn : 0 ≤ A) (hB_nn : 0 ≤ B)
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) :
    |a * b * c| ≤ A * B * C := by
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hA_nn) hc
    (abs_nonneg _) (mul_nonneg hA_nn hB_nn)

private lemma abs_mul5_le {a b c d e A B C D F : ℝ}
    (hA_nn : 0 ≤ A) (hB_nn : 0 ≤ B) (hC_nn : 0 ≤ C) (hD_nn : 0 ≤ D)
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) (hd : |d| ≤ D)
    (he : |e| ≤ F) :
    |a * b * c * d * e| ≤ A * B * C * D * F := by
  rw [abs_mul, abs_mul, abs_mul, abs_mul]
  have hab := mul_le_mul ha hb (abs_nonneg _) hA_nn
  have habc := mul_le_mul hab hc (abs_nonneg _) (mul_nonneg hA_nn hB_nn)
  have habcd := mul_le_mul habc hd (abs_nonneg _)
    (mul_nonneg (mul_nonneg hA_nn hB_nn) hC_nn)
  exact mul_le_mul habcd he (abs_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg hA_nn hB_nn) hC_nn) hD_nn)

private lemma abs_sum_le_card {J : Type*} [Fintype J]
    (f : J → ℝ) {C : ℝ} (h : ∀ j, |f j| ≤ C) :
    |∑ j, f j| ≤ (Fintype.card J : ℝ) * C := by
  classical
  calc
    |∑ j, f j| ≤ ∑ j, |f j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : J, C := Finset.sum_le_sum fun j _ => h j
    _ = (Fintype.card J : ℝ) * C := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma abs_sum2_le {J : Type*} [Fintype J]
    (f : J → J → ℝ) {C : ℝ} (h : ∀ i j, |f i j| ≤ C) :
    |∑ i, ∑ j, f i j| ≤ (Fintype.card J : ℝ) ^ 2 * C := by
  have hraw := abs_sum_le_card (fun i => ∑ j, f i j)
    (fun i => abs_sum_le_card (f i) (h i))
  calc
    _ ≤ (Fintype.card J : ℝ) * ((Fintype.card J : ℝ) * C) := hraw
    _ = (Fintype.card J : ℝ) ^ 2 * C := by ring

private lemma abs_sum4_le {J : Type*} [Fintype J]
    (f : J → J → J → J → ℝ) {C : ℝ}
    (h : ∀ i j k l, |f i j k l| ≤ C) :
    |∑ i, ∑ j, ∑ k, ∑ l, f i j k l| ≤ (Fintype.card J : ℝ) ^ 4 * C := by
  have hraw := abs_sum_le_card (fun i => ∑ j, ∑ k, ∑ l, f i j k l)
    (fun i => abs_sum_le_card (fun j => ∑ k, ∑ l, f i j k l)
      (fun j => abs_sum_le_card (fun k => ∑ l, f i j k l)
        (fun k => abs_sum_le_card (f i j k) (h i j k))))
  calc
    _ ≤ (Fintype.card J : ℝ) * ((Fintype.card J : ℝ) *
        ((Fintype.card J : ℝ) * ((Fintype.card J : ℝ) * C))) := hraw
    _ = (Fintype.card J : ℝ) ^ 4 * C := by ring

private lemma abs_prod5_lip
    {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ M_b Q C J : ℝ}
    (hM : 0 ≤ M_b) (hQ : 0 ≤ Q) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (ha₂ : |a₂| ≤ M_b)
    (hb₁ : |b₁| ≤ M_b) (hb₂ : |b₂| ≤ M_b)
    (hc₁ : |c₁| ≤ M_b) (hc₂ : |c₂| ≤ M_b)
    (hd₁ : |d₁| ≤ Q) (hd₂ : |d₂| ≤ Q)
    (he₁ : |e₁| ≤ Q)
    (ha : |a₁ - a₂| ≤ C * J) (hb : |b₁ - b₂| ≤ C * J)
    (hc : |c₁ - c₂| ≤ C * J) (hd : |d₁ - d₂| ≤ J)
    (he : |e₁ - e₂| ≤ J) :
    |a₁ * b₁ * c₁ * d₁ * e₁ - a₂ * b₂ * c₂ * d₂ * e₂| ≤
      (3 * C * M_b ^ 2 * Q ^ 2 + 2 * M_b ^ 3 * Q) * J := by
  have h := DifferentialGeometry.Analysis.Calculus.abs_prod_sub_prod_le
    (a := ![a₁, b₁, c₁, d₁, e₁]) (b := ![a₂, b₂, c₂, d₂, e₂])
    (A := ![M_b, M_b, M_b, Q, |e₂| + 1]) (B := ![|a₁| + 1, M_b, M_b, Q, Q])
    (C := ![C, C, C, 1, 1]) (J := J)
    (by
      intro i
      fin_cases i
      · simpa using hM
      · simpa using hM
      · simpa using hM
      · simpa using hQ
      · have : (0 : ℝ) ≤ |e₂| + 1 := by linarith [abs_nonneg e₂]
        simpa using this)
    (by
      intro i
      fin_cases i
      · have : (0 : ℝ) ≤ |a₁| + 1 := by linarith [abs_nonneg a₁]
        simpa using this
      · simpa using hM
      · simpa using hM
      · simpa using hQ
      · simpa using hQ)
    (by
      intro i
      fin_cases i
      · simpa using hC
      · simpa using hC
      · simpa using hC
      · norm_num
      · norm_num)
    hJ
    (by
      intro i
      fin_cases i
      · simp
      · simpa using hb₁
      · simpa using hc₁
      · simpa using hd₁
      · simpa using he₁)
    (by
      intro i
      fin_cases i
      · simpa using ha₂
      · simpa using hb₂
      · simpa using hc₂
      · simpa using hd₂
      · simp)
    (by
      intro i
      fin_cases i
      · simpa using ha
      · simpa using hb
      · simpa using hc
      · simpa using hd
      · simpa using he)
  calc
    |a₁ * b₁ * c₁ * d₁ * e₁ - a₂ * b₂ * c₂ * d₂ * e₂|
        = |∏ i : Fin 5, ![a₁, b₁, c₁, d₁, e₁] i - ∏ i : Fin 5, ![a₂, b₂, c₂, d₂, e₂] i| := by
            simp [Fin.prod_univ_five]
    _ ≤ (∑ i : Fin 5, ![C, C, C, 1, 1] i *
          (∏ j ∈ Finset.univ.filter (· < i), ![M_b, M_b, M_b, Q, |e₂| + 1] j) *
          (∏ j ∈ Finset.univ.filter (i < ·), ![|a₁| + 1, M_b, M_b, Q, Q] j)) * J := h
    _ = (3 * C * M_b ^ 2 * Q ^ 2 + 2 * M_b ^ 3 * Q) * J := by
      have hsum : (∑ i : Fin 5, ![C, C, C, 1, 1] i *
          (∏ j ∈ Finset.univ.filter (· < i), ![M_b, M_b, M_b, Q, |e₂| + 1] j) *
          (∏ j ∈ Finset.univ.filter (i < ·), ![|a₁| + 1, M_b, M_b, Q, Q] j)) =
          3 * C * M_b ^ 2 * Q ^ 2 + 2 * M_b ^ 3 * Q := by
        repeat rw [Fin.sum_univ_succ]
        simp only [Fin.prod_univ_five, Finset.prod_filter]
        norm_num
        ring
      rw [hsum]

private lemma abs_prod3_lip
    {a₁ a₂ b₁ b₂ c₁ c₂ M_b Q C J : ℝ}
    (hM : 0 ≤ M_b) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (ha₂ : |a₂| ≤ M_b)
    (hb₁ : |b₁| ≤ M_b) (hb₂ : |b₂| ≤ M_b)
    (hc₁ : |c₁| ≤ Q)
    (ha : |a₁ - a₂| ≤ C * J) (hb : |b₁ - b₂| ≤ C * J)
    (hc : |c₁ - c₂| ≤ J) :
    |a₁ * b₁ * c₁ - a₂ * b₂ * c₂| ≤
      (2 * C * M_b * Q + M_b ^ 2) * J := by
  have h := DifferentialGeometry.Analysis.Calculus.abs_prod_sub_prod_le
    (a := ![a₁, b₁, c₁]) (b := ![a₂, b₂, c₂])
    (A := ![M_b, M_b, |c₂| + 1]) (B := ![|a₁| + 1, M_b, Q])
    (C := ![C, C, 1]) (J := J)
    (by
      intro i
      fin_cases i
      · simpa using hM
      · simpa using hM
      · have : (0 : ℝ) ≤ |c₂| + 1 := by positivity
        simpa using this)
    (by
      intro i
      fin_cases i
      · have : (0 : ℝ) ≤ |a₁| + 1 := by linarith [abs_nonneg a₁]
        simpa using this
      · simpa using hM
      · simpa using (le_trans (abs_nonneg _) hc₁))
    (by
      intro i
      fin_cases i
      · simpa using hC
      · simpa using hC
      · norm_num)
    hJ
    (by
      intro i
      fin_cases i
      · simp
      · simpa using hb₁
      · simpa using hc₁)
    (by
      intro i
      fin_cases i
      · simpa using ha₂
      · simpa using hb₂
      · simp)
    (by
      intro i
      fin_cases i
      · simpa using ha
      · simpa using hb
      · simpa using hc)
  calc
    |a₁ * b₁ * c₁ - a₂ * b₂ * c₂|
        = |∏ i : Fin 3, ![a₁, b₁, c₁] i - ∏ i : Fin 3, ![a₂, b₂, c₂] i| := by
            simp [Fin.prod_univ_three]
    _ ≤ (∑ i : Fin 3, ![C, C, 1] i *
          (∏ j ∈ Finset.univ.filter (· < i), ![M_b, M_b, |c₂| + 1] j) *
          (∏ j ∈ Finset.univ.filter (i < ·), ![|a₁| + 1, M_b, Q] j)) * J := h
    _ = (2 * C * M_b * Q + M_b ^ 2) * J := by
      have hsum : (∑ i : Fin 3, ![C, C, 1] i *
          (∏ j ∈ Finset.univ.filter (· < i), ![M_b, M_b, |c₂| + 1] j) *
          (∏ j ∈ Finset.univ.filter (i < ·), ![|a₁| + 1, M_b, Q] j)) =
          2 * C * M_b * Q + M_b ^ 2 := by
        rw [Fin.sum_univ_three]
        simp only [Fin.prod_univ_three, Finset.prod_filter]
        norm_num
        ring
      rw [hsum]

omit [NeZero (Module.finrank ℝ E)] in
theorem invGramD2_abs_le
    (g : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    {M_b Q₁ Q₂ : ℝ} (hMb_nn : 0 ≤ M_b)
    (hQ₁_nn : 0 ≤ Q₁)
    (hMb : ∀ a c, |chartInvGramOnE (I := I) g α a c y| ≤ M_b)
    (hQ₁ : ∀ m a c, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α a c) y| ≤ Q₁)
    (hQ₂ : ∀ d m a c, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α a c)) y| ≤ Q₂)
    (d m p q : Fin (Module.finrank ℝ E)) :
    |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α p q)) y| ≤
        2 * (Module.finrank ℝ E : ℝ) ^ 4 * (M_b ^ 3 * Q₁ ^ 2) +
          (Module.finrank ℝ E : ℝ) ^ 2 * (M_b ^ 2 * Q₂) := by
  classical
  let A : ℝ := ∑ a, ∑ c, ∑ r, ∑ s,
    chartInvGramOnE (I := I) g α p r y * chartInvGramOnE (I := I) g α a s y *
      chartInvGramOnE (I := I) g α c q y *
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α r s) y *
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α a c) y
  let B : ℝ := ∑ a, ∑ c, ∑ r, ∑ s,
    chartInvGramOnE (I := I) g α p a y * chartInvGramOnE (I := I) g α c r y *
      chartInvGramOnE (I := I) g α q s y *
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α r s) y *
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α a c) y
  let C : ℝ := ∑ a, ∑ c,
    chartInvGramOnE (I := I) g α p a y * chartInvGramOnE (I := I) g α c q y *
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α a c)) y
  have hA : |A| ≤ (Module.finrank ℝ E : ℝ) ^ 4 * (M_b ^ 3 * Q₁ ^ 2) := by
    dsimp only [A]
    simpa only [Fintype.card_fin] using
      (abs_sum4_le (J := Fin (Module.finrank ℝ E))
        (C := M_b ^ 3 * Q₁ ^ 2)
        (fun a c r s => chartInvGramOnE (I := I) g α p r y *
          chartInvGramOnE (I := I) g α a s y * chartInvGramOnE (I := I) g α c q y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α r s) y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α a c) y) (by
            intro a c r s
            calc
              _ ≤ M_b * M_b * M_b * Q₁ * Q₁ :=
                abs_mul5_le hMb_nn hMb_nn hMb_nn hQ₁_nn
                  (hMb p r) (hMb a s) (hMb c q) (hQ₁ d r s) (hQ₁ m a c)
              _ = M_b ^ 3 * Q₁ ^ 2 := by ring))
  have hB : |B| ≤ (Module.finrank ℝ E : ℝ) ^ 4 * (M_b ^ 3 * Q₁ ^ 2) := by
    dsimp only [B]
    simpa only [Fintype.card_fin] using
      (abs_sum4_le (J := Fin (Module.finrank ℝ E))
        (C := M_b ^ 3 * Q₁ ^ 2)
        (fun a c r s => chartInvGramOnE (I := I) g α p a y *
          chartInvGramOnE (I := I) g α c r y * chartInvGramOnE (I := I) g α q s y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α r s) y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α a c) y) (by
            intro a c r s
            calc
              _ ≤ M_b * M_b * M_b * Q₁ * Q₁ :=
                abs_mul5_le hMb_nn hMb_nn hMb_nn hQ₁_nn
                  (hMb p a) (hMb c r) (hMb q s) (hQ₁ d r s) (hQ₁ m a c)
              _ = M_b ^ 3 * Q₁ ^ 2 := by ring))
  have hC : |C| ≤ (Module.finrank ℝ E : ℝ) ^ 2 * (M_b ^ 2 * Q₂) := by
    dsimp only [C]
    simpa only [Fintype.card_fin] using
      (abs_sum2_le (J := Fin (Module.finrank ℝ E)) (C := M_b ^ 2 * Q₂)
        (fun a c => chartInvGramOnE (I := I) g α p a y *
          chartInvGramOnE (I := I) g α c q y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α a c)) y) (by
              intro a c
              calc
                _ ≤ M_b * M_b * Q₂ :=
                  abs_mul3_le hMb_nn hMb_nn (hMb p a) (hMb c q) (hQ₂ d m a c)
                _ = M_b ^ 2 * Q₂ := by ring))
  rw [partialDeriv2_chartInvGramOnE_eq (I := I) g α y d m p q hy]
  change |A + B - C| ≤ _
  calc
    |A + B - C| ≤ (|A| + |B|) + |C| := by
      exact (abs_sub (A + B) C).trans (add_le_add (abs_add_le A B) le_rfl)
    _ ≤ ((Module.finrank ℝ E : ℝ) ^ 4 * (M_b ^ 3 * Q₁ ^ 2) +
          (Module.finrank ℝ E : ℝ) ^ 4 * (M_b ^ 3 * Q₁ ^ 2)) +
        (Module.finrank ℝ E : ℝ) ^ 2 * (M_b ^ 2 * Q₂) :=
      add_le_add (add_le_add hA hB) hC
    _ = 2 * (Module.finrank ℝ E : ℝ) ^ 4 * (M_b ^ 3 * Q₁ ^ 2) +
          (Module.finrank ℝ E : ℝ) ^ 2 * (M_b ^ 2 * Q₂) := by ring

omit [NeZero (Module.finrank ℝ E)] in
theorem invGramD2_sub_le
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    {Cinv M_b Q₁ Q₂ : ℝ} (hCinv_nn : 0 ≤ Cinv) (hMb_nn : 0 ≤ M_b)
    (hQ₁_nn : 0 ≤ Q₁)
    (hMb1 : ∀ a c, |chartInvGramOnE (I := I) g₁ α a c y| ≤ M_b)
    (hMb2 : ∀ a c, |chartInvGramOnE (I := I) g₂ α a c y| ≤ M_b)
    (hQ₁1 : ∀ m a c, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α a c) y| ≤ Q₁)
    (hQ₁2 : ∀ m a c, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α a c) y| ≤ Q₁)
    (hQ₂1 : ∀ d m a c, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α a c)) y| ≤ Q₂)
    (hCinv : ∀ a c, |chartInvGramOnE (I := I) g₁ α a c y -
      chartInvGramOnE (I := I) g₂ α a c y| ≤
        Cinv * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramDiffSum (I := I) (M := M) g₁ g₂ α ((extChartAt I α).symm y))
    (d m p q : Fin (Module.finrank ℝ E)) :
    |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₁ α p q)) y -
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α p q)) y| ≤
      (2 * (Module.finrank ℝ E : ℝ) ^ 4 *
          (3 * Cinv * M_b ^ 2 * Q₁ ^ 2 + 2 * M_b ^ 3 * Q₁) +
        (Module.finrank ℝ E : ℝ) ^ 2 *
          (2 * Cinv * M_b * Q₂ + M_b ^ 2)) *
        DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y := by
  classical
  set J : ℝ := DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y with hJ_def
  have hJ_nn : 0 ≤ J := DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet2DiffSum_nonneg _ _ _ _
  have hgd_le : DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramDiffSum (I := I) (M := M) g₁ g₂ α
        ((extChartAt I α).symm y) ≤ J :=
    (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramDiffSum_le_chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y).trans
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet1DiffSum_le_chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y)
  have hinv : ∀ a c, |chartInvGramOnE (I := I) g₁ α a c y -
      chartInvGramOnE (I := I) g₂ α a c y| ≤ Cinv * J := by
    intro a c
    exact (hCinv a c).trans (mul_le_mul_of_nonneg_left hgd_le hCinv_nn)
  have hD1 : ∀ e a c, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α a c) y -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α a c) y| ≤ J := by
    intro e a c
    exact (DifferentialGeometry.Geometry.Metric.Coordinates.partialDeriv_chartGramOnE_sub_abs_le_chartGramPartialDiffSum
      (I := I) (M := M) g₁ g₂ α y e a c).trans
        ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramPartialDiffSum_le_chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y).trans
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet1DiffSum_le_chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y))
  have hD2 : ∀ e f a c, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) f (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α a c)) y -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) f (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α a c)) y| ≤ J := by
    intro e f a c
    exact (DifferentialGeometry.Geometry.Metric.Coordinates.partialDeriv2_chartGramOnE_sub_abs_le_chartGramPartial2DiffSum
      (I := I) (M := M) g₁ g₂ α y e f a c).trans
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramPartial2DiffSum_le_chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y)
  let A₁ : ℝ := ∑ a, ∑ c, ∑ r, ∑ s,
    chartInvGramOnE (I := I) g₁ α p r y * chartInvGramOnE (I := I) g₁ α a s y *
      chartInvGramOnE (I := I) g₁ α c q y *
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α r s) y *
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α a c) y
  let A₂ : ℝ := ∑ a, ∑ c, ∑ r, ∑ s,
    chartInvGramOnE (I := I) g₂ α p r y * chartInvGramOnE (I := I) g₂ α a s y *
      chartInvGramOnE (I := I) g₂ α c q y *
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α r s) y *
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α a c) y
  let B₁ : ℝ := ∑ a, ∑ c, ∑ r, ∑ s,
    chartInvGramOnE (I := I) g₁ α p a y * chartInvGramOnE (I := I) g₁ α c r y *
      chartInvGramOnE (I := I) g₁ α q s y *
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α r s) y *
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α a c) y
  let B₂ : ℝ := ∑ a, ∑ c, ∑ r, ∑ s,
    chartInvGramOnE (I := I) g₂ α p a y * chartInvGramOnE (I := I) g₂ α c r y *
      chartInvGramOnE (I := I) g₂ α q s y *
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α r s) y *
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α a c) y
  let C₁ : ℝ := ∑ a, ∑ c,
    chartInvGramOnE (I := I) g₁ α p a y * chartInvGramOnE (I := I) g₁ α c q y *
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α a c)) y
  let C₂ : ℝ := ∑ a, ∑ c,
    chartInvGramOnE (I := I) g₂ α p a y * chartInvGramOnE (I := I) g₂ α c q y *
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α a c)) y
  let K₅ : ℝ := 3 * Cinv * M_b ^ 2 * Q₁ ^ 2 + 2 * M_b ^ 3 * Q₁
  let K₃ : ℝ := 2 * Cinv * M_b * Q₂ + M_b ^ 2
  have hA : |A₁ - A₂| ≤ (Module.finrank ℝ E : ℝ) ^ 4 * (K₅ * J) := by
    dsimp only [A₁, A₂]
    simp_rw [← Finset.sum_sub_distrib]
    simpa only [Fintype.card_fin, K₅] using
      (abs_sum4_le (J := Fin (Module.finrank ℝ E)) (C := K₅ * J)
        (fun a c r s =>
          chartInvGramOnE (I := I) g₁ α p r y * chartInvGramOnE (I := I) g₁ α a s y *
              chartInvGramOnE (I := I) g₁ α c q y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α r s) y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α a c) y -
            chartInvGramOnE (I := I) g₂ α p r y * chartInvGramOnE (I := I) g₂ α a s y *
              chartInvGramOnE (I := I) g₂ α c q y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α r s) y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α a c) y)
        (fun a c r s => abs_prod5_lip hMb_nn hQ₁_nn hCinv_nn hJ_nn
          (hMb2 p r) (hMb1 a s) (hMb2 a s) (hMb1 c q) (hMb2 c q)
          (hQ₁1 d r s) (hQ₁2 d r s) (hQ₁1 m a c)
          (hinv p r) (hinv a s) (hinv c q) (hD1 d r s) (hD1 m a c)))
  have hB : |B₁ - B₂| ≤ (Module.finrank ℝ E : ℝ) ^ 4 * (K₅ * J) := by
    dsimp only [B₁, B₂]
    simp_rw [← Finset.sum_sub_distrib]
    simpa only [Fintype.card_fin, K₅] using
      (abs_sum4_le (J := Fin (Module.finrank ℝ E)) (C := K₅ * J)
        (fun a c r s =>
          chartInvGramOnE (I := I) g₁ α p a y * chartInvGramOnE (I := I) g₁ α c r y *
              chartInvGramOnE (I := I) g₁ α q s y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α r s) y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α a c) y -
            chartInvGramOnE (I := I) g₂ α p a y * chartInvGramOnE (I := I) g₂ α c r y *
              chartInvGramOnE (I := I) g₂ α q s y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α r s) y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α a c) y)
        (fun a c r s => abs_prod5_lip hMb_nn hQ₁_nn hCinv_nn hJ_nn
          (hMb2 p a) (hMb1 c r) (hMb2 c r) (hMb1 q s) (hMb2 q s)
          (hQ₁1 d r s) (hQ₁2 d r s) (hQ₁1 m a c)
          (hinv p a) (hinv c r) (hinv q s) (hD1 d r s) (hD1 m a c)))
  have hC : |C₁ - C₂| ≤ (Module.finrank ℝ E : ℝ) ^ 2 * (K₃ * J) := by
    dsimp only [C₁, C₂]
    simp_rw [← Finset.sum_sub_distrib]
    simpa only [Fintype.card_fin, K₃] using
      (abs_sum2_le (J := Fin (Module.finrank ℝ E)) (C := K₃ * J)
        (fun a c =>
          chartInvGramOnE (I := I) g₁ α p a y * chartInvGramOnE (I := I) g₁ α c q y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α a c)) y -
            chartInvGramOnE (I := I) g₂ α p a y * chartInvGramOnE (I := I) g₂ α c q y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α a c)) y)
        (fun a c => abs_prod3_lip hMb_nn hCinv_nn hJ_nn
          (hMb2 p a) (hMb1 c q) (hMb2 c q)
          (hQ₂1 d m a c) (hinv p a) (hinv c q) (hD2 d m a c)))
  rw [partialDeriv2_chartInvGramOnE_eq (I := I) g₁ α y d m p q hy,
    partialDeriv2_chartInvGramOnE_eq (I := I) g₂ α y d m p q hy]
  change |(A₁ + B₁ - C₁) - (A₂ + B₂ - C₂)| ≤ _
  rw [show (A₁ + B₁ - C₁) - (A₂ + B₂ - C₂) =
      (A₁ - A₂) + (B₁ - B₂) - (C₁ - C₂) by ring]
  calc
    |(A₁ - A₂) + (B₁ - B₂) - (C₁ - C₂)| ≤
        (|A₁ - A₂| + |B₁ - B₂|) + |C₁ - C₂| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ ((Module.finrank ℝ E : ℝ) ^ 4 * (K₅ * J) +
          (Module.finrank ℝ E : ℝ) ^ 4 * (K₅ * J)) +
        (Module.finrank ℝ E : ℝ) ^ 2 * (K₃ * J) :=
      add_le_add (add_le_add hA hB) hC
    _ = (2 * (Module.finrank ℝ E : ℝ) ^ 4 *
          (3 * Cinv * M_b ^ 2 * Q₁ ^ 2 + 2 * M_b ^ 3 * Q₁) +
        (Module.finrank ℝ E : ℝ) ^ 2 *
          (2 * Cinv * M_b * Q₂ + M_b ^ 2)) * J := by
      dsimp [K₅, K₃]
      ring

omit [NeZero (Module.finrank ℝ E)] in
theorem invGramD2_pou_bnd
    [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    {ι : Type*} (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hequiv : ∀ k : ι, ∀ b : M, ∀ v : TangentSpace I b,
      Λ⁻¹ * gBase.inner b v v ≤ (gSeq k).inner b v v ∧
        (gSeq k).inner b v v ≤ Λ * gBase.inner b v v)
    (Q₁ Q₂ : ℝ) (hQ₁_nn : 0 ≤ Q₁) (hQ₂_nn : 0 ≤ Q₂)
    (hQ₁ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gSeq k) α a c)
              (extChartAt I α b)| ≤ Q₁)
    (hQ₂ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ d m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
              (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gSeq k) α a c)) (extChartAt I α b)| ≤ Q₂) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ k : ι, ∀ b ∈ tsupport
          ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ d m p q : Fin (Module.finrank ℝ E),
            |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
                (chartInvGramOnE (I := I) (gSeq k) α p q)) (extChartAt I α b)| ≤ C := by
  classical
  obtain ⟨M_b, hM_b, hMb⟩ :=
    DifferentialGeometry.Analysis.Calculus.Manifold.chartInvGram_pou_bnd
      (I := I) (M := M) gBase gSeq Λ hΛ hequiv
  let C : ℝ := 2 * (Module.finrank ℝ E : ℝ) ^ 4 * (M_b ^ 3 * Q₁ ^ 2) +
    (Module.finrank ℝ E : ℝ) ^ 2 * (M_b ^ 2 * Q₂)
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC_nn, ?_⟩
  intro α hα k b hb d m p q
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.InnerBounds.pouTsupport_subset_baseSet
      (I := I) (M := M) α hb
  have hb_source : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I),
      ← trivializationAt_baseSet_eq_chartAt_source (I := I)]
    exact hb_base
  have hy : extChartAt I α b ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α
      ((extChartAt I α).map_source hb_source)
  have hleft : (extChartAt I α).symm (extChartAt I α b) = b :=
    (extChartAt I α).left_inv hb_source
  have hMbOnE : ∀ a c,
      |chartInvGramOnE (I := I) (gSeq k) α a c (extChartAt I α b)| ≤ M_b := by
    intro a c
    rw [chartInvGramOnE_def, hleft]
    exact hMb α hα k b hb a c
  exact invGramD2_abs_le (I := I) (M := M) (gSeq k) α hy hM_b.le hQ₁_nn
    hMbOnE (hQ₁ α hα k b hb) (hQ₂ α hα k b hb) d m p q

omit [NeZero (Module.finrank ℝ E)] in
theorem invGramD2_pou_lip
    [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    {ι : Type*} (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hequiv : ∀ k : ι, ∀ b : M, ∀ v : TangentSpace I b,
      Λ⁻¹ * gBase.inner b v v ≤ (gSeq k).inner b v v ∧
        (gSeq k).inner b v v ≤ Λ * gBase.inner b v v)
    (Q₁ Q₂ : ℝ) (hQ₁_nn : 0 ≤ Q₁) (hQ₂_nn : 0 ≤ Q₂)
    (hQ₁ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gSeq k) α a c)
              (extChartAt I α b)| ≤ Q₁)
    (hQ₂ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ d m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
              (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gSeq k) α a c)) (extChartAt I α b)| ≤ Q₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ k₁ k₂ : ι, ∀ b ∈ tsupport
          ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ d m p q : Fin (Module.finrank ℝ E),
            |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
                  (chartInvGramOnE (I := I) (gSeq k₁) α p q)) (extChartAt I α b) -
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
                  (chartInvGramOnE (I := I) (gSeq k₂) α p q)) (extChartAt I α b)| ≤
              C * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M)
                (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
  classical
  obtain ⟨M_b, hM_b, hMb⟩ :=
    DifferentialGeometry.Analysis.Calculus.Manifold.chartInvGram_pou_bnd
      (I := I) (M := M) gBase gSeq Λ hΛ hequiv
  obtain ⟨Cinv, hCinv, hInvLip⟩ :=
    InverseGram.chartInvGram_pou_lip (I := I) (M := M) gBase gSeq Λ hΛ hequiv
  let C₀ : ℝ :=
    2 * (Module.finrank ℝ E : ℝ) ^ 4 *
        (3 * Cinv * M_b ^ 2 * Q₁ ^ 2 + 2 * M_b ^ 3 * Q₁) +
      (Module.finrank ℝ E : ℝ) ^ 2 * (2 * Cinv * M_b * Q₂ + M_b ^ 2)
  let C : ℝ := C₀ + 1
  have hC_pos : 0 < C := by
    dsimp [C, C₀]
    positivity
  refine ⟨C, hC_pos, ?_⟩
  intro α hα k₁ k₂ b hb d m p q
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.InnerBounds.pouTsupport_subset_baseSet
      (I := I) (M := M) α hb
  have hb_source : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I),
      ← trivializationAt_baseSet_eq_chartAt_source (I := I)]
    exact hb_base
  have hy : extChartAt I α b ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α
      ((extChartAt I α).map_source hb_source)
  have hleft : (extChartAt I α).symm (extChartAt I α b) = b :=
    (extChartAt I α).left_inv hb_source
  have hMb₁ : ∀ a c,
      |chartInvGramOnE (I := I) (gSeq k₁) α a c (extChartAt I α b)| ≤ M_b := by
    intro a c
    rw [chartInvGramOnE_def, hleft]
    exact hMb α hα k₁ b hb a c
  have hMb₂ : ∀ a c,
      |chartInvGramOnE (I := I) (gSeq k₂) α a c (extChartAt I α b)| ≤ M_b := by
    intro a c
    rw [chartInvGramOnE_def, hleft]
    exact hMb α hα k₂ b hb a c
  have hInv : ∀ a c,
      |chartInvGramOnE (I := I) (gSeq k₁) α a c (extChartAt I α b) -
        chartInvGramOnE (I := I) (gSeq k₂) α a c (extChartAt I α b)| ≤
          Cinv * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramDiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α ((extChartAt I α).symm (extChartAt I α b)) := by
    intro a c
    rw [chartInvGramOnE_def, chartInvGramOnE_def, hleft]
    exact hInvLip α hα k₁ k₂ b hb a c
  have hpoint := invGramD2_sub_le
    (I := I) (M := M) (gSeq k₁) (gSeq k₂) α hy hCinv.le hM_b.le hQ₁_nn
      hMb₁ hMb₂ (hQ₁ α hα k₁ b hb) (hQ₁ α hα k₂ b hb)
      (hQ₂ α hα k₁ b hb) hInv d m p q
  exact hpoint.trans (mul_le_mul_of_nonneg_right (by dsimp [C, C₀]; linarith)
    (DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet2DiffSum_nonneg (I := I) (M := M)
      (gSeq k₁) (gSeq k₂) α (extChartAt I α b)))

end DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Christoffel
end

open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Christoffel

open scoped ContDiff Manifold _root_.Topology BigOperators
open DifferentialGeometry.Analysis.Integration.Measure.Family

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [NeZero (Module.finrank ℝ E)] in
private lemma invD_diffAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (m a b : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α a b)) y := by
  have h := partialDeriv_contDiffOn_of_isOpen isOpen_interior
    ((chartInvGramOnE_contDiffOn (I := I) g α a b).mono interior_subset) m
  exact (h.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
private lemma inv_diffAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (a b : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (chartInvGramOnE (I := I) g α a b) y := by
  have h := (chartInvGramOnE_contDiffOn (I := I) g α a b).mono interior_subset
  exact (h.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
lemma differentiableAt_partialDeriv_chartGramOnE
    (g : SmoothRiemannianMetric I M) (α : M)
    (m a b : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α a b)) y := by
  have h := partialDeriv_contDiffOn_of_isOpen isOpen_interior
    ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) g α a b).mono interior_subset) m
  exact (h.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
private lemma gramD2_diffAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (d m a b : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α a b))) y := by
  have h1 := partialDeriv_contDiffOn_of_isOpen isOpen_interior
    ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) g α a b).mono interior_subset) m
  have h2 := partialDeriv_contDiffOn_of_isOpen isOpen_interior h1 d
  exact (h2.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
private lemma bracketD_diffAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (m i j l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (chartChristoffelBracketDeriv (I := I) g α m i j l) y := by
  exact ((gramD2_diffAt (I := I) g α m i l j hy).add
    (gramD2_diffAt (I := I) g α m j l i hy)).sub
      (gramD2_diffAt (I := I) g α m l i j hy)

omit [NeZero (Module.finrank ℝ E)] in
theorem christD2_pou_bnd
    [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    {ι : Type*} (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hequiv : ∀ k : ι, ∀ b : M, ∀ v : TangentSpace I b,
      Λ⁻¹ * gBase.inner b v v ≤ (gSeq k).inner b v v ∧
        (gSeq k).inner b v v ≤ Λ * gBase.inner b v v)
    (Q₁ Q₂ Q₃ : ℝ) (hQ₁_nn : 0 ≤ Q₁) (hQ₂_nn : 0 ≤ Q₂) (hQ₃_nn : 0 ≤ Q₃)
    (hQ₁ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gSeq k) α a c)
              (extChartAt I α b)| ≤ Q₁)
    (hQ₂ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ d m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
              (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gSeq k) α a c)) (extChartAt I α b)| ≤ Q₂)
    (hQ₃ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ e d m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
                (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gSeq k) α a c))) (extChartAt I α b)| ≤ Q₃) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ k : ι, ∀ b ∈ tsupport
          ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ d m i j l : Fin (Module.finrank ℝ E),
            |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
                (ChartBridge.Christoffel.chartChristoffel (I := I) (gSeq k) α i j l)) (extChartAt I α b)| ≤ C := by
  classical
  obtain ⟨M_b, hM_b, hMb⟩ :=
    DifferentialGeometry.Analysis.Calculus.Manifold.chartInvGram_pou_bnd
      (I := I) (M := M) gBase gSeq Λ hΛ hequiv
  let D : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 * M_b ^ 2 * Q₁
  let T : ℝ := 2 * (Module.finrank ℝ E : ℝ) ^ 4 * (M_b ^ 3 * Q₁ ^ 2) +
    (Module.finrank ℝ E : ℝ) ^ 2 * (M_b ^ 2 * Q₂)
  let P : ℝ := 3 * Q₁
  let R : ℝ := 3 * Q₂
  let U : ℝ := 3 * Q₃
  let C : ℝ := (1 / 2 : ℝ) * (Module.finrank ℝ E : ℝ) *
    (T * P + 2 * D * R + M_b * U)
  have hD_nn : 0 ≤ D := by dsimp [D]; positivity
  have hT_nn : 0 ≤ T := by dsimp [T]; positivity
  have hC_nn : 0 ≤ C := by dsimp [C, T, D, P, R, U]; positivity
  refine ⟨C, hC_nn, ?_⟩
  intro α hα k b hb d m i j l
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.InnerBounds.pouTsupport_subset_baseSet
      (I := I) (M := M) α hb
  have hb_source : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I),
      ← trivializationAt_baseSet_eq_chartAt_source (I := I)]
    exact hb_base
  have hy : extChartAt I α b ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α
      ((extChartAt I α).map_source hb_source)
  have hleft : (extChartAt I α).symm (extChartAt I α b) = b :=
    (extChartAt I α).left_inv hb_source
  have hMbOnE : ∀ a c,
      |chartInvGramOnE (I := I) (gSeq k) α a c (extChartAt I α b)| ≤ M_b := by
    intro a c
    rw [chartInvGramOnE_def, hleft]
    exact hMb α hα k b hb a c
  have hDOnE : ∀ e a c,
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
        (chartInvGramOnE (I := I) (gSeq k) α a c) (extChartAt I α b)| ≤ D := by
    intro e a c
    exact DifferentialGeometry.Geometry.Metric.Coordinates.invGramD_abs_le (I := I) (M := M) (gSeq k) α hy hM_b.le hMbOnE
      (hQ₁ α hα k b hb) e a c
  have hTOnE : ∀ e r a c,
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) r
          (chartInvGramOnE (I := I) (gSeq k) α a c)) (extChartAt I α b)| ≤ T := by
    intro e r a c
    exact invGramD2_abs_le (I := I) (M := M) (gSeq k) α hy hM_b.le hQ₁_nn
      hMbOnE (hQ₁ α hα k b hb) (hQ₂ α hα k b hb) e r a c
  have hPOnE : ∀ r,
      |chartChristoffelBracket (I := I) (gSeq k) α i j r (extChartAt I α b)| ≤ P := by
    intro r
    exact ChartBridge.chartChristoffelBracket_abs_le (I := I) (M := M) (gSeq k) α (extChartAt I α b)
      (hQ₁ α hα k b hb) i j r
  have hROnE : ∀ e r,
      |chartChristoffelBracketDeriv (I := I) (gSeq k) α e i j r (extChartAt I α b)| ≤ R := by
    intro e r
    exact ChartBridge.chartChristoffelBracketDeriv_abs_le (I := I) (M := M) (gSeq k) α (extChartAt I α b)
      (hQ₂ α hα k b hb) e i j r
  have hUOnE : ∀ e r a,
      |chartChristoffelBracketSecondDeriv (I := I) (gSeq k) α e r i j a (extChartAt I α b)| ≤ U := by
    intro e r a
    exact DifferentialGeometry.Geometry.Connection.chartChristoffelBracketSecondDeriv_abs_le (I := I) (M := M) (gSeq k) α (extChartAt I α b)
      (hQ₃ α hα k b hb) e r i j a
  exact DifferentialGeometry.Geometry.Connection.chartChristoffel_second_derivative_abs_le (I := I) (M := M) (gSeq k) α hy d m i j l hM_b.le hD_nn hT_nn
    (fun a => hMbOnE l a) (fun e a => hDOnE e l a) (fun e r a => hTOnE e r l a)
    hPOnE hROnE hUOnE

omit [NeZero (Module.finrank ℝ E)] in
theorem christD2_pou_lip
    [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    {ι : Type*} (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hequiv : ∀ k : ι, ∀ b : M, ∀ v : TangentSpace I b,
      Λ⁻¹ * gBase.inner b v v ≤ (gSeq k).inner b v v ∧
        (gSeq k).inner b v v ≤ Λ * gBase.inner b v v)
    (Q₁ Q₂ Q₃ : ℝ) (hQ₁_nn : 0 ≤ Q₁) (hQ₂_nn : 0 ≤ Q₂) (hQ₃_nn : 0 ≤ Q₃)
    (hQ₁ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gSeq k) α a c)
              (extChartAt I α b)| ≤ Q₁)
    (hQ₂ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ d m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
              (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gSeq k) α a c)) (extChartAt I α b)| ≤ Q₂)
    (hQ₃ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ e d m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
                (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gSeq k) α a c))) (extChartAt I α b)| ≤ Q₃) :
    ∃ C : ℝ, 0 < C ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ k₁ k₂ : ι, ∀ b ∈ tsupport
          ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ d m i j l : Fin (Module.finrank ℝ E),
            |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
                  (ChartBridge.Christoffel.chartChristoffel (I := I) (gSeq k₁) α i j l)) (extChartAt I α b) -
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
                  (ChartBridge.Christoffel.chartChristoffel (I := I) (gSeq k₂) α i j l)) (extChartAt I α b)| ≤
              C * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet3DiffSum (I := I) (M := M)
                (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
  classical
  obtain ⟨M_b, hM_b, hMb⟩ :=
    DifferentialGeometry.Analysis.Calculus.Manifold.chartInvGram_pou_bnd
      (I := I) (M := M) gBase gSeq Λ hΛ hequiv
  obtain ⟨Cinv, hCinv, hInvLip⟩ :=
    InverseGram.chartInvGram_pou_lip (I := I) (M := M) gBase gSeq Λ hΛ hequiv
  obtain ⟨CD, hCD, hInvDLip⟩ :=
    invGramD_pou_lip (I := I) (M := M) gBase gSeq Λ hΛ hequiv Q₁ hQ₁_nn hQ₁
  obtain ⟨T, hT_nn, hT⟩ :=
    invGramD2_pou_bnd (I := I) (M := M) gBase gSeq Λ hΛ hequiv
      Q₁ Q₂ hQ₁_nn hQ₂_nn hQ₁ hQ₂
  obtain ⟨CT, hCT, hInvD2Lip⟩ :=
    invGramD2_pou_lip (I := I) (M := M) gBase gSeq Λ hΛ hequiv
      Q₁ Q₂ hQ₁_nn hQ₂_nn hQ₁ hQ₂
  let D : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 * M_b ^ 2 * Q₁
  let C₀ : ℝ := (1 / 2 : ℝ) * (Module.finrank ℝ E : ℝ) *
    ((CT * (3 * Q₁) + 3 * T) + 2 * (CD * (3 * Q₂) + 3 * D) +
      (Cinv * (3 * Q₃) + 3 * M_b))
  let C : ℝ := C₀ + 1
  have hD_nn : 0 ≤ D := by dsimp [D]; positivity
  have hC_pos : 0 < C := by
    dsimp [C, C₀, D]
    positivity
  refine ⟨C, hC_pos, ?_⟩
  intro α hα k₁ k₂ b hb d m i j l
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.InnerBounds.pouTsupport_subset_baseSet
      (I := I) (M := M) α hb
  have hb_source : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I),
      ← trivializationAt_baseSet_eq_chartAt_source (I := I)]
    exact hb_base
  have hy : extChartAt I α b ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α
      ((extChartAt I α).map_source hb_source)
  have hleft : (extChartAt I α).symm (extChartAt I α b) = b :=
    (extChartAt I α).left_inv hb_source
  have hMb₂ : ∀ a c,
      |chartInvGramOnE (I := I) (gSeq k₂) α a c (extChartAt I α b)| ≤ M_b := by
    intro a c
    rw [chartInvGramOnE_def, hleft]
    exact hMb α hα k₂ b hb a c
  have hD₂ : ∀ e a c,
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
        (chartInvGramOnE (I := I) (gSeq k₂) α a c) (extChartAt I α b)| ≤ D := by
    intro e a c
    exact DifferentialGeometry.Geometry.Metric.Coordinates.invGramD_abs_le (I := I) (M := M) (gSeq k₂) α hy hM_b.le hMb₂
      (hQ₁ α hα k₂ b hb) e a c
  have hT₂ : ∀ e r a c,
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) r
          (chartInvGramOnE (I := I) (gSeq k₂) α a c)) (extChartAt I α b)| ≤ T := by
    intro e r a c
    exact hT α hα k₂ b hb e r a c
  have hInv : ∀ a c,
      |chartInvGramOnE (I := I) (gSeq k₁) α a c (extChartAt I α b) -
        chartInvGramOnE (I := I) (gSeq k₂) α a c (extChartAt I α b)| ≤
          Cinv * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
    intro a c
    have hpt : |chartInvGramOnE (I := I) (gSeq k₁) α a c (extChartAt I α b) -
        chartInvGramOnE (I := I) (gSeq k₂) α a c (extChartAt I α b)| ≤
          Cinv * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramDiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α b := by
      rw [chartInvGramOnE_def, chartInvGramOnE_def, hleft]
      exact hInvLip α hα k₁ k₂ b hb a c
    have hle := (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramDiffSum_le_chartMetricJet1DiffSum (I := I) (M := M)
      (gSeq k₁) (gSeq k₂) α (extChartAt I α b)).trans
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet1DiffSum_le_chartMetricJet2DiffSum (I := I) (M := M)
          (gSeq k₁) (gSeq k₂) α (extChartAt I α b))
    rw [hleft] at hle
    exact hpt.trans (mul_le_mul_of_nonneg_left hle hCinv.le)
  have hInvD : ∀ e a c,
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
          (chartInvGramOnE (I := I) (gSeq k₁) α a c) (extChartAt I α b) -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
          (chartInvGramOnE (I := I) (gSeq k₂) α a c) (extChartAt I α b)| ≤
          CD * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
    intro e a c
    exact (hInvDLip α hα k₁ k₂ b hb e a c).trans
      (mul_le_mul_of_nonneg_left
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet1DiffSum_le_chartMetricJet2DiffSum (I := I) (M := M)
          (gSeq k₁) (gSeq k₂) α (extChartAt I α b)) hCD.le)
  have hpoint := DifferentialGeometry.Geometry.Connection.chartChristoffel_second_derivative_sub_abs_le
    (I := I) (M := M) (gSeq k₁) (gSeq k₂) α hy d m i j l
      hM_b.le hD_nn hT_nn hCinv.le hCD.le hCT.le hMb₂ hD₂ hT₂
      (hQ₁ α hα k₁ b hb) (hQ₂ α hα k₁ b hb) (hQ₃ α hα k₁ b hb)
      hInv hInvD (hInvD2Lip α hα k₁ k₂ b hb)
  exact hpoint.trans (mul_le_mul_of_nonneg_right (by dsimp [C, C₀]; linarith)
    (DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet3DiffSum_nonneg (I := I) (M := M)
      (gSeq k₁) (gSeq k₂) α (extChartAt I α b)))

end DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Christoffel

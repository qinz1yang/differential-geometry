module

public import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Iterated
public import DifferentialGeometry.Analysis.Calculus.ProductPerturbation
public import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Algebra
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.PartialDerivWithin
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Connection.ChristoffelBounds

public section

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection.ChartBridge
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Analysis.Calculus.PartialDerivative
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence

namespace DifferentialGeometry.Geometry.Connection

open scoped ContDiff Manifold _root_.Topology BigOperators

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartChristoffelBracketSecondDeriv_abs_le
    (g : SmoothRiemannianMetric I M) (α : M) (y : E) {Q : ℝ}
    (hQ : ∀ d m c a b, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) c (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α a b))) y| ≤ Q)
    (d m i j l : Fin (Module.finrank ℝ E)) :
    |chartChristoffelBracketSecondDeriv (I := I) g α d m i j l y| ≤ 3 * Q := by
  unfold chartChristoffelBracketSecondDeriv
  calc
    |_ + _ - _| ≤ |_| + |_| + |_| := by
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ Q + Q + Q := add_le_add
      (add_le_add (hQ d m i l j) (hQ d m j l i)) (hQ d m l i j)
    _ = 3 * Q := by ring

omit [NeZero (Module.finrank ℝ E)] in
theorem chartChristoffelBracketSecondDeriv_sub_abs_le
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E)
    (d m i j l : Fin (Module.finrank ℝ E)) :
    |chartChristoffelBracketSecondDeriv (I := I) g₁ α d m i j l y -
        chartChristoffelBracketSecondDeriv (I := I) g₂ α d m i j l y| ≤
      3 * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramPartial3DiffSum (I := I) (M := M) g₁ g₂ α y := by
  have h₁ := DifferentialGeometry.Geometry.Metric.Coordinates.partialDeriv3_chartGramOnE_sub_abs_le_chartGramPartial3DiffSum (I := I) (M := M) g₁ g₂ α y d m i l j
  have h₂ := DifferentialGeometry.Geometry.Metric.Coordinates.partialDeriv3_chartGramOnE_sub_abs_le_chartGramPartial3DiffSum (I := I) (M := M) g₁ g₂ α y d m j l i
  have h₃ := DifferentialGeometry.Geometry.Metric.Coordinates.partialDeriv3_chartGramOnE_sub_abs_le_chartGramPartial3DiffSum (I := I) (M := M) g₁ g₂ α y d m l i j
  set e₁ : ℝ := DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α l j))) y -
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α l j))) y with he₁
  set e₂ : ℝ := DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α l i))) y -
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α l i))) y with he₂
  set e₃ : ℝ := DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α i j))) y -
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α i j))) y with he₃
  have heq : chartChristoffelBracketSecondDeriv (I := I) g₁ α d m i j l y -
      chartChristoffelBracketSecondDeriv (I := I) g₂ α d m i j l y = e₁ + e₂ - e₃ := by
    simp only [he₁, he₂, he₃, chartChristoffelBracketSecondDeriv]
    ring
  rw [heq]
  calc
    |e₁ + e₂ - e₃| ≤ (|e₁| + |e₂|) + |e₃| := by
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramPartial3DiffSum (I := I) (M := M) g₁ g₂ α y +
          DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramPartial3DiffSum (I := I) (M := M) g₁ g₂ α y +
          DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramPartial3DiffSum (I := I) (M := M) g₁ g₂ α y :=
      add_le_add (add_le_add h₁ h₂) h₃
    _ = 3 * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramPartial3DiffSum (I := I) (M := M) g₁ g₂ α y := by ring

omit [NeZero (Module.finrank ℝ E)] in
omit [NeZero (Module.finrank ℝ E)] in
lemma partial_chartChristoffelBracketDeriv
    (g : SmoothRiemannianMetric I M) (α : M)
    (d m i j l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (chartChristoffelBracketDeriv (I := I) g α m i j l) y =
      chartChristoffelBracketSecondDeriv (I := I) g α d m i j l y := by
  have hGramD2 (d m a b : Fin (Module.finrank ℝ E)) (y : E)
      (hy : y ∈ interior (extChartAt I α).target) :
      DifferentiableAt ℝ
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α a b))) y := by
    have h1 := partialDeriv_contDiffOn_of_isOpen isOpen_interior
      ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) g α a b).mono interior_subset) m
    have h2 := partialDeriv_contDiffOn_of_isOpen isOpen_interior h1 d
    exact (h2.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)
  have h1 := hGramD2 m i l j y hy
  have h2 := hGramD2 m j l i y hy
  have h3 := hGramD2 m l i j y hy
  unfold chartChristoffelBracketDeriv chartChristoffelBracketSecondDeriv
  rw [partialDeriv_sub (i := d)
      (fun z => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j)) z +
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l i)) z)
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j)))
      (h1.add h2) h3,
    partialDeriv_add (i := d)
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j)))
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l i))) h1 h2]

omit [NeZero (Module.finrank ℝ E)] in
theorem partialDeriv2_chartChristoffel_eq
    (g : SmoothRiemannianMetric I M) (α : M)
    (d m i j k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (Christoffel.chartChristoffel (I := I) g α i j k)) y =
      (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α k l)) y *
            chartChristoffelBracket (I := I) g α i j l y +
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α k l) y *
            chartChristoffelBracketDeriv (I := I) g α d i j l y +
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α k l) y *
            chartChristoffelBracketDeriv (I := I) g α m i j l y +
          chartInvGramOnE (I := I) g α k l y *
            chartChristoffelBracketSecondDeriv (I := I) g α d m i j l y) := by
  classical
  let s : Set E := interior (extChartAt I α).target
  have hs_open : IsOpen s := isOpen_interior
  have hEqOn : Set.EqOn
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (Christoffel.chartChristoffel (I := I) g α i j k))
      (fun z => (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α k l) z *
            chartChristoffelBracket (I := I) g α i j l z +
          chartInvGramOnE (I := I) g α k l z *
            chartChristoffelBracketDeriv (I := I) g α m i j l z)) s := by
    intro z hz
    exact partialDeriv_chartChristoffel_eq (I := I) g α m i j k hz
  have hCongr := partialDerivWithin_congr_of_eqOn_of_mem
    (E := E) (i := d) hEqOn hy
  rw [partialDerivWithin_eq_partialDeriv_of_isOpen hs_open hy,
    partialDerivWithin_eq_partialDeriv_of_isOpen hs_open hy] at hCongr
  rw [hCongr]
  have hInvD (m k l : Fin (Module.finrank ℝ E)) (y : E)
      (hy : y ∈ interior (extChartAt I α).target) :
      DifferentiableAt ℝ
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α k l)) y := by
    have h := partialDeriv_contDiffOn_of_isOpen isOpen_interior
      ((chartInvGramOnE_contDiffOn (I := I) g α k l).mono interior_subset) m
    exact (h.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)
  have hInv (k l : Fin (Module.finrank ℝ E)) (y : E)
      (hy : y ∈ interior (extChartAt I α).target) :
      DifferentiableAt ℝ (chartInvGramOnE (I := I) g α k l) y := by
    have h := (chartInvGramOnE_contDiffOn (I := I) g α k l).mono interior_subset
    exact (h.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)
  have hGramD1 (m a b : Fin (Module.finrank ℝ E)) (y : E)
      (hy : y ∈ interior (extChartAt I α).target) :
      DifferentiableAt ℝ
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α a b)) y := by
    have h := partialDeriv_contDiffOn_of_isOpen isOpen_interior
      ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) g α a b).mono interior_subset) m
    exact (h.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)
  have hGramD2 (d m a b : Fin (Module.finrank ℝ E)) (y : E)
      (hy : y ∈ interior (extChartAt I α).target) :
      DifferentiableAt ℝ
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α a b))) y := by
    have h1 := partialDeriv_contDiffOn_of_isOpen isOpen_interior
      ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) g α a b).mono interior_subset) m
    have h2 := partialDeriv_contDiffOn_of_isOpen isOpen_interior h1 d
    exact (h2.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)
  have hBracket (i j l : Fin (Module.finrank ℝ E)) (y : E)
      (hy : y ∈ interior (extChartAt I α).target) :
      DifferentiableAt ℝ (chartChristoffelBracket (I := I) g α i j l) y := by
    exact ((hGramD1 i l j y hy).add (hGramD1 j l i y hy)).sub (hGramD1 l i j y hy)
  have hBracketD (m i j l : Fin (Module.finrank ℝ E)) (y : E)
      (hy : y ∈ interior (extChartAt I α).target) :
      DifferentiableAt ℝ (chartChristoffelBracketDeriv (I := I) g α m i j l) y := by
    exact ((hGramD2 m i l j y hy).add (hGramD2 m j l i y hy)).sub (hGramD2 m l i j y hy)
  have hSummand : ∀ l : Fin (Module.finrank ℝ E), DifferentiableAt ℝ
      (fun z => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α k l) z *
          chartChristoffelBracket (I := I) g α i j l z +
        chartInvGramOnE (I := I) g α k l z *
          chartChristoffelBracketDeriv (I := I) g α m i j l z) y := by
    intro l
    exact ((hInvD m k l y hy).mul
      (hBracket i j l y hy)).add
        ((hInv k l y hy).mul
          (hBracketD m i j l y hy))
  rw [partialDeriv_const_mul (i := d) (1 / 2 : ℝ) _
    (DifferentiableAt.fun_sum fun l _ => hSummand l)]
  congr 1
  rw [partialDeriv_sum (i := d) Finset.univ
    (fun l z => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α k l) z *
        chartChristoffelBracket (I := I) g α i j l z +
      chartInvGramOnE (I := I) g α k l z *
        chartChristoffelBracketDeriv (I := I) g α m i j l z)
    (fun l _ => hSummand l)]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hInvD := hInvD m k l y hy
  have hBracket := hBracket i j l y hy
  have hInv := hInv k l y hy
  have hBracketD := hBracketD m i j l y hy
  rw [partialDeriv_add (i := d)
      (fun z => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α k l) z *
        chartChristoffelBracket (I := I) g α i j l z)
      (fun z => chartInvGramOnE (I := I) g α k l z *
        chartChristoffelBracketDeriv (I := I) g α m i j l z)
      (hInvD.mul hBracket) (hInv.mul hBracketD),
    partialDeriv_mul (i := d)
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α k l))
      (chartChristoffelBracket (I := I) g α i j l) hInvD hBracket,
    partialDeriv_mul (i := d) (chartInvGramOnE (I := I) g α k l)
      (chartChristoffelBracketDeriv (I := I) g α m i j l) hInv hBracketD,
    partialDeriv_chartChristoffelBracket_eq (I := I) g α d i j l hy,
    partial_chartChristoffelBracketDeriv (I := I) g α d m i j l hy]
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem chartChristoffel_second_derivative_abs_le
    (g : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (d m i j k : Fin (Module.finrank ℝ E))
    {M_b D T P R U : ℝ} (hMb_nn : 0 ≤ M_b) (hD_nn : 0 ≤ D) (hT_nn : 0 ≤ T)
    (hMb : ∀ l, |chartInvGramOnE (I := I) g α k l y| ≤ M_b)
    (hD : ∀ e l, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
      (chartInvGramOnE (I := I) g α k l) y| ≤ D)
    (hT : ∀ e r l, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) r (chartInvGramOnE (I := I) g α k l)) y| ≤ T)
    (hP : ∀ l, |chartChristoffelBracket (I := I) g α i j l y| ≤ P)
    (hR : ∀ e l, |chartChristoffelBracketDeriv (I := I) g α e i j l y| ≤ R)
    (hU : ∀ e r l, |chartChristoffelBracketSecondDeriv (I := I) g α e r i j l y| ≤ U) :
    |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (Christoffel.chartChristoffel (I := I) g α i j k)) y| ≤
        (1 / 2 : ℝ) * (Module.finrank ℝ E : ℝ) *
          (T * P + 2 * D * R + M_b * U) := by
  classical
  rw [partialDeriv2_chartChristoffel_eq (I := I) g α d m i j k hy, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hsum :
      |∑ l : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α k l)) y *
            chartChristoffelBracket (I := I) g α i j l y +
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α k l) y *
            chartChristoffelBracketDeriv (I := I) g α d i j l y +
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α k l) y *
            chartChristoffelBracketDeriv (I := I) g α m i j l y +
          chartInvGramOnE (I := I) g α k l y *
            chartChristoffelBracketSecondDeriv (I := I) g α d m i j l y)| ≤
        ∑ _l : Fin (Module.finrank ℝ E), (T * P + 2 * D * R + M_b * U) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun l _ => ?_
    calc
      |_ + _ + _ + _| ≤ ((|_| + |_|) + |_|) + |_| := by
        exact (abs_add_le _ _).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      _ ≤ ((T * P + D * R) + D * R) + M_b * U := by
        exact add_le_add
          (add_le_add
            (add_le_add
              (by rw [abs_mul]; exact mul_le_mul (hT d m l) (hP l) (abs_nonneg _) hT_nn)
              (by rw [abs_mul]; exact mul_le_mul (hD m l) (hR d l) (abs_nonneg _) hD_nn))
            (by rw [abs_mul]; exact mul_le_mul (hD d l) (hR m l) (abs_nonneg _) hD_nn))
          (by rw [abs_mul]; exact mul_le_mul (hMb l) (hU d m l) (abs_nonneg _) hMb_nn)
      _ = T * P + 2 * D * R + M_b * U := by ring
  calc
    (1 / 2 : ℝ) * |∑ l : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α k l)) y *
            chartChristoffelBracket (I := I) g α i j l y +
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α k l) y *
            chartChristoffelBracketDeriv (I := I) g α d i j l y +
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α k l) y *
            chartChristoffelBracketDeriv (I := I) g α m i j l y +
          chartInvGramOnE (I := I) g α k l y *
            chartChristoffelBracketSecondDeriv (I := I) g α d m i j l y)|
      ≤ (1 / 2 : ℝ) * ∑ _l : Fin (Module.finrank ℝ E),
          (T * P + 2 * D * R + M_b * U) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = (1 / 2 : ℝ) * (Module.finrank ℝ E : ℝ) *
          (T * P + 2 * D * R + M_b * U) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

omit [NeZero (Module.finrank ℝ E)] in
theorem chartChristoffel_second_derivative_sub_abs_le
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (d m i j k : Fin (Module.finrank ℝ E))
    {M_b D T Q₁ Q₂ Q₃ Cinv CD CT : ℝ}
    (hMb_nn : 0 ≤ M_b) (hD_nn : 0 ≤ D) (hT_nn : 0 ≤ T)
    (hCinv_nn : 0 ≤ Cinv) (hCD_nn : 0 ≤ CD) (hCT_nn : 0 ≤ CT)
    (hMb₂ : ∀ a c, |chartInvGramOnE (I := I) g₂ α a c y| ≤ M_b)
    (hD₂ : ∀ e a c, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
      (chartInvGramOnE (I := I) g₂ α a c) y| ≤ D)
    (hT₂ : ∀ e r a c, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) r (chartInvGramOnE (I := I) g₂ α a c)) y| ≤ T)
    (hQ₁ : ∀ e a c, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α a c) y| ≤ Q₁)
    (hQ₂ : ∀ e r a c, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) r (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α a c)) y| ≤ Q₂)
    (hQ₃ : ∀ e r s a c, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) r
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) s (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α a c))) y| ≤ Q₃)
    (hInv : ∀ a c, |chartInvGramOnE (I := I) g₁ α a c y -
      chartInvGramOnE (I := I) g₂ α a c y| ≤
        Cinv * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y)
    (hInvD : ∀ e a c, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
        (chartInvGramOnE (I := I) g₁ α a c) y -
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e (chartInvGramOnE (I := I) g₂ α a c) y| ≤
        CD * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y)
    (hInvD2 : ∀ e r a c, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) r (chartInvGramOnE (I := I) g₁ α a c)) y -
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) r (chartInvGramOnE (I := I) g₂ α a c)) y| ≤
        CT * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y) :
    |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (Christoffel.chartChristoffel (I := I) g₁ α i j k)) y -
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (Christoffel.chartChristoffel (I := I) g₂ α i j k)) y| ≤
      (1 / 2 : ℝ) * (Module.finrank ℝ E : ℝ) *
        ((CT * (3 * Q₁) + 3 * T) + 2 * (CD * (3 * Q₂) + 3 * D) +
          (Cinv * (3 * Q₃) + 3 * M_b)) *
        DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y := by
  classical
  set J₃ : ℝ := DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y with hJ₃_def
  have hJ₃_nn : 0 ≤ J₃ := DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet3DiffSum_nonneg (I := I) (M := M) g₁ g₂ α y
  have hJ₂_le : DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y ≤ J₃ :=
    DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet2DiffSum_le_chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y
  have hP₁_le : DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramPartialDiffSum (I := I) (M := M) g₁ g₂ α y ≤ J₃ :=
    ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramPartialDiffSum_le_chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y).trans
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet1DiffSum_le_chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y)).trans hJ₂_le
  have hP₂_le : DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramPartial2DiffSum (I := I) (M := M) g₁ g₂ α y ≤ J₃ :=
    (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramPartial2DiffSum_le_chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y).trans hJ₂_le
  have hP₃_le : DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramPartial3DiffSum (I := I) (M := M) g₁ g₂ α y ≤ J₃ :=
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramPartial3DiffSum_le_chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y
  have hInv₃ : ∀ a c, |chartInvGramOnE (I := I) g₁ α a c y -
      chartInvGramOnE (I := I) g₂ α a c y| ≤ Cinv * J₃ := by
    intro a c
    exact (hInv a c).trans (mul_le_mul_of_nonneg_left hJ₂_le hCinv_nn)
  have hInvD₃ : ∀ e a c, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
        (chartInvGramOnE (I := I) g₁ α a c) y -
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e (chartInvGramOnE (I := I) g₂ α a c) y| ≤ CD * J₃ := by
    intro e a c
    exact (hInvD e a c).trans (mul_le_mul_of_nonneg_left hJ₂_le hCD_nn)
  have hInvD2₃ : ∀ e r a c, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) r (chartInvGramOnE (I := I) g₁ α a c)) y -
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) r (chartInvGramOnE (I := I) g₂ α a c)) y| ≤ CT * J₃ := by
    intro e r a c
    exact (hInvD2 e r a c).trans (mul_le_mul_of_nonneg_left hJ₂_le hCT_nn)
  let K : ℝ := (CT * (3 * Q₁) + 3 * T) + 2 * (CD * (3 * Q₂) + 3 * D) +
    (Cinv * (3 * Q₃) + 3 * M_b)
  rw [partialDeriv2_chartChristoffel_eq (I := I) g₁ α d m i j k hy,
    partialDeriv2_chartChristoffel_eq (I := I) g₂ α d m i j k hy,
    ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  let F : Fin (Module.finrank ℝ E) → ℝ := fun l =>
    ((DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₁ α k l)) y *
        chartChristoffelBracket (I := I) g₁ α i j l y +
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₁ α k l) y *
        chartChristoffelBracketDeriv (I := I) g₁ α d i j l y +
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g₁ α k l) y *
        chartChristoffelBracketDeriv (I := I) g₁ α m i j l y +
      chartInvGramOnE (I := I) g₁ α k l y *
        chartChristoffelBracketSecondDeriv (I := I) g₁ α d m i j l y) -
     (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α k l)) y *
        chartChristoffelBracket (I := I) g₂ α i j l y +
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α k l) y *
        chartChristoffelBracketDeriv (I := I) g₂ α d i j l y +
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g₂ α k l) y *
        chartChristoffelBracketDeriv (I := I) g₂ α m i j l y +
      chartInvGramOnE (I := I) g₂ α k l y *
        chartChristoffelBracketSecondDeriv (I := I) g₂ α d m i j l y))
  change (1 / 2 : ℝ) * abs (∑ l, F l) ≤ _
  rw [show (1 / 2 : ℝ) * (Module.finrank ℝ E : ℝ) *
      ((CT * (3 * Q₁) + 3 * T) + 2 * (CD * (3 * Q₂) + 3 * D) +
        (Cinv * (3 * Q₃) + 3 * M_b)) * J₃ =
      (1 / 2 : ℝ) * ((Module.finrank ℝ E : ℝ) * K * J₃) by
    dsimp [K]
    ring]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hAbs : abs (∑ l, F l) ≤ ∑ l, |F l| := Finset.abs_sum_le_sum_abs _ _
  refine hAbs.trans ?_
  calc
    ∑ l, |F l| ≤ ∑ _l : Fin (Module.finrank ℝ E), K * J₃ := by
        refine Finset.sum_le_sum fun l _ => ?_
        dsimp only [F]
        let A₁ : ℝ := DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₁ α k l)) y *
          chartChristoffelBracket (I := I) g₁ α i j l y
        let A₂ : ℝ := DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α k l)) y *
          chartChristoffelBracket (I := I) g₂ α i j l y
        let B₁ : ℝ := DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
            (chartInvGramOnE (I := I) g₁ α k l) y *
          chartChristoffelBracketDeriv (I := I) g₁ α d i j l y
        let B₂ : ℝ := DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
            (chartInvGramOnE (I := I) g₂ α k l) y *
          chartChristoffelBracketDeriv (I := I) g₂ α d i j l y
        let C₁ : ℝ := DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (chartInvGramOnE (I := I) g₁ α k l) y *
          chartChristoffelBracketDeriv (I := I) g₁ α m i j l y
        let C₂ : ℝ := DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (chartInvGramOnE (I := I) g₂ α k l) y *
          chartChristoffelBracketDeriv (I := I) g₂ α m i j l y
        let L₁ : ℝ := chartInvGramOnE (I := I) g₁ α k l y *
          chartChristoffelBracketSecondDeriv (I := I) g₁ α d m i j l y
        let L₂ : ℝ := chartInvGramOnE (I := I) g₂ α k l y *
          chartChristoffelBracketSecondDeriv (I := I) g₂ α d m i j l y
        change |(A₁ + B₁ + C₁ + L₁) - (A₂ + B₂ + C₂ + L₂)| ≤ K * J₃
        have hP : |chartChristoffelBracket (I := I) g₁ α i j l y| ≤ 3 * Q₁ :=
          chartChristoffelBracket_abs_le (I := I) (M := M) g₁ α y hQ₁ i j l
        have hRd : |chartChristoffelBracketDeriv (I := I) g₁ α d i j l y| ≤ 3 * Q₂ :=
          chartChristoffelBracketDeriv_abs_le (I := I) (M := M) g₁ α y hQ₂ d i j l
        have hRm : |chartChristoffelBracketDeriv (I := I) g₁ α m i j l y| ≤ 3 * Q₂ :=
          chartChristoffelBracketDeriv_abs_le (I := I) (M := M) g₁ α y hQ₂ m i j l
        have hU : |chartChristoffelBracketSecondDeriv (I := I) g₁ α d m i j l y| ≤ 3 * Q₃ :=
          chartChristoffelBracketSecondDeriv_abs_le (I := I) (M := M) g₁ α y hQ₃ d m i j l
        have hBr : |chartChristoffelBracket (I := I) g₁ α i j l y -
            chartChristoffelBracket (I := I) g₂ α i j l y| ≤ 3 * J₃ := by
          have h₁ := (DifferentialGeometry.Geometry.Metric.Coordinates.partialDeriv_chartGramOnE_sub_abs_le_chartGramPartialDiffSum
            (I := I) (M := M) g₁ g₂ α y i l j).trans hP₁_le
          have h₂ := (DifferentialGeometry.Geometry.Metric.Coordinates.partialDeriv_chartGramOnE_sub_abs_le_chartGramPartialDiffSum
            (I := I) (M := M) g₁ g₂ α y j l i).trans hP₁_le
          have h₃ := (DifferentialGeometry.Geometry.Metric.Coordinates.partialDeriv_chartGramOnE_sub_abs_le_chartGramPartialDiffSum
            (I := I) (M := M) g₁ g₂ α y l i j).trans hP₁_le
          set e₁ : ℝ := DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
              (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α l j) y -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α l j) y with he₁
          set e₂ : ℝ := DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
              (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α l i) y -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α l i) y with he₂
          set e₃ : ℝ := DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l
              (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α i j) y -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α i j) y with he₃
          have heq : chartChristoffelBracket (I := I) g₁ α i j l y -
              chartChristoffelBracket (I := I) g₂ α i j l y = e₁ + e₂ - e₃ := by
            simp only [he₁, he₂, he₃, chartChristoffelBracket]
            ring
          rw [heq]
          calc
            |e₁ + e₂ - e₃| ≤ (|e₁| + |e₂|) + |e₃| := by
              exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
            _ ≤ J₃ + J₃ + J₃ := add_le_add (add_le_add h₁ h₂) h₃
            _ = 3 * J₃ := by ring
        have hBrd : |chartChristoffelBracketDeriv (I := I) g₁ α d i j l y -
            chartChristoffelBracketDeriv (I := I) g₂ α d i j l y| ≤ 3 * J₃ :=
          (chartChristoffelBracketDeriv_sub_abs_le (I := I) (M := M) g₁ g₂ α y d i j l).trans
            (mul_le_mul_of_nonneg_left hP₂_le (by norm_num))
        have hBrm : |chartChristoffelBracketDeriv (I := I) g₁ α m i j l y -
            chartChristoffelBracketDeriv (I := I) g₂ α m i j l y| ≤ 3 * J₃ :=
          (chartChristoffelBracketDeriv_sub_abs_le (I := I) (M := M) g₁ g₂ α y m i j l).trans
            (mul_le_mul_of_nonneg_left hP₂_le (by norm_num))
        have hBr2 : |chartChristoffelBracketSecondDeriv (I := I) g₁ α d m i j l y -
            chartChristoffelBracketSecondDeriv (I := I) g₂ α d m i j l y| ≤ 3 * J₃ :=
          (chartChristoffelBracketSecondDeriv_sub_abs_le (I := I) (M := M) g₁ g₂ α y d m i j l).trans
            (mul_le_mul_of_nonneg_left hP₃_le (by norm_num))
        have hA : |A₁ - A₂| ≤ (CT * (3 * Q₁) + T * 3) * J₃ := by
          dsimp only [A₁, A₂]
          exact DifferentialGeometry.Analysis.Calculus.abs_mul_sub_mul_le hT_nn hCT_nn hJ₃_nn
            (hT₂ d m k l) hP (hInvD2₃ d m k l) hBr
        have hB : |B₁ - B₂| ≤ (CD * (3 * Q₂) + D * 3) * J₃ := by
          dsimp only [B₁, B₂]
          exact DifferentialGeometry.Analysis.Calculus.abs_mul_sub_mul_le hD_nn hCD_nn hJ₃_nn
            (hD₂ m k l) hRd (hInvD₃ m k l) hBrd
        have hC : |C₁ - C₂| ≤ (CD * (3 * Q₂) + D * 3) * J₃ := by
          dsimp only [C₁, C₂]
          exact DifferentialGeometry.Analysis.Calculus.abs_mul_sub_mul_le hD_nn hCD_nn hJ₃_nn
            (hD₂ d k l) hRm (hInvD₃ d k l) hBrm
        have hL : |L₁ - L₂| ≤ (Cinv * (3 * Q₃) + M_b * 3) * J₃ := by
          dsimp only [L₁, L₂]
          exact DifferentialGeometry.Analysis.Calculus.abs_mul_sub_mul_le hMb_nn hCinv_nn hJ₃_nn
            (hMb₂ k l) hU (hInv₃ k l) hBr2
        rw [show (A₁ + B₁ + C₁ + L₁) - (A₂ + B₂ + C₂ + L₂) =
          (A₁ - A₂) + (B₁ - B₂) + (C₁ - C₂) + (L₁ - L₂) by ring]
        calc
          |(A₁ - A₂) + (B₁ - B₂) + (C₁ - C₂) + (L₁ - L₂)| ≤
              ((|A₁ - A₂| + |B₁ - B₂|) + |C₁ - C₂|) + |L₁ - L₂| := by
            exact (abs_add_le _ _).trans
              (add_le_add ((abs_add_le _ _).trans
                (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
          _ ≤ (((CT * (3 * Q₁) + T * 3) * J₃ +
                (CD * (3 * Q₂) + D * 3) * J₃) +
              (CD * (3 * Q₂) + D * 3) * J₃) +
            (Cinv * (3 * Q₃) + M_b * 3) * J₃ :=
              add_le_add (add_le_add (add_le_add hA hB) hC) hL
          _ = K * J₃ := by dsimp [K]; ring
    _ = (Module.finrank ℝ E : ℝ) * (K * J₃) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (Module.finrank ℝ E : ℝ) * K * J₃ := by ring

end DifferentialGeometry.Geometry.Connection

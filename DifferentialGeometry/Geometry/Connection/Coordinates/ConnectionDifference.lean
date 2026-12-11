module

public import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Iterated
public import DifferentialGeometry.Analysis.Calculus.ProductPerturbation
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Connection.ChristoffelBounds
public import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Algebra
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.PartialDerivWithin
public import DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference
public import DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.Components

public section

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Calculus.PartialDerivative
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence

namespace DifferentialGeometry.Geometry.Connection

open scoped ContDiff Manifold _root_.Topology BigOperators

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartInvGramOnE_differentiableAt_int'
    (g : SmoothRiemannianMetric I M) (α : M) (a b : Fin (Module.finrank ℝ E))
    {y : E} (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (chartInvGramOnE (I := I) g α a b) y := by
  have h := (chartInvGramOnE_contDiffOn (I := I) g α a b).mono interior_subset
  exact (h.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartChristoffel_differentiableAt_int
    (g : SmoothRiemannianMetric I M) (α : M)
    (a b k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k) y := by
  exact ((chartChristoffel_contDiffOn_interior (I := I) g α a b k).contDiffAt
    (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

private lemma abs_mul_le {a b A B : ℝ} (hA_nn : 0 ≤ A)
    (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) hA_nn

private lemma abs_add4_le (a b c d : ℝ) :
    |a + b + c + d| ≤ ((|a| + |b|) + |c|) + |d| := by
  exact (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)

private lemma prod_sub_bnd
    {a₁ a₂ b₁ b₂ A B Cₐ Cb J : ℝ}
    (hA_nn : 0 ≤ A) (hCa_nn : 0 ≤ Cₐ) (hJ_nn : 0 ≤ J)
    (ha₂ : |a₂| ≤ A) (hb₁ : |b₁| ≤ B)
    (ha : |a₁ - a₂| ≤ Cₐ * J) (hb : |b₁ - b₂| ≤ Cb * J) :
    |a₁ * b₁ - a₂ * b₂| ≤ (Cₐ * B + A * Cb) * J :=
  DifferentialGeometry.Analysis.Calculus.abs_mul_sub_mul_le hA_nn hCa_nn hJ_nn ha₂ hb₁ ha hb

private lemma abs_sum2_bnd
    {n : ℕ} (F : Fin n → Fin n → ℝ) {C : ℝ}
    (hF : ∀ a b, |F a b| ≤ C) :
    |∑ a, ∑ b, F a b| ≤ (n : ℝ) ^ 2 * C := by
  classical
  calc
    |∑ a, ∑ b, F a b| ≤ ∑ a, |∑ b, F a b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin n, ∑ _b : Fin n, C := by
      refine Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun b _ => hF a b
    _ = (n : ℝ) ^ 2 * C := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

omit [NeZero (Module.finrank ℝ E)] in
private lemma christ_diffAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k) y := by
  exact ((chartChristoffel_contDiffOn_interior (I := I) g α i j k).contDiffAt
    (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
private lemma christD_diffAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (d i j k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k)) y := by
  have h := partialDeriv_contDiffOn_of_isOpen isOpen_interior
    (chartChristoffel_contDiffOn_interior (I := I) g α i j k) d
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
private lemma invD_diffAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (d a b : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α a b)) y := by
  have h := partialDeriv_contDiffOn_of_isOpen isOpen_interior
    ((chartInvGramOnE_contDiffOn (I := I) g α a b).mono interior_subset) d
  exact (h.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
theorem partialDeriv_chartRaisedConnectionDifference_eq
    (g g_bg : SmoothRiemannianMetric I M) (α : M)
    (m k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g g_bg α k) y =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α a b) y *
            (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k y -
              ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y)
          + chartInvGramOnE (I := I) g α a b y *
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k) y -
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) y)) := by
  classical
  have heq : DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g g_bg α k =
      fun z : E => ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g α a b z *
          (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k z -
            ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k z) := by
    rfl
  rw [show DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g g_bg α k) y =
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
          (fun z : E => ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α a b z *
              (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k z -
                ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k z)) y from by rw [heq]]
  have hsummand_diff : ∀ a b : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ
        (fun z : E => chartInvGramOnE (I := I) g α a b z *
          (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k z -
            ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k z)) y := by
    intro a b
    exact (chartInvGramOnE_differentiableAt_int' (I := I) g α a b hy).mul
      ((chartChristoffel_differentiableAt_int (I := I) g α a b k hy).sub
        (chartChristoffel_differentiableAt_int (I := I) g_bg α a b k hy))
  have hinner_diff : ∀ a : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ
        (fun z : E => ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α a b z *
            (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k z -
              ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k z)) y :=
    fun a => DifferentiableAt.fun_sum (fun b _ => hsummand_diff a b)
  rw [partialDeriv_sum (i := m) Finset.univ
      (fun a => fun z : E => ∑ b : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g α a b z *
          (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k z -
            ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k z))
      (fun a _ => hinner_diff a)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [partialDeriv_sum (i := m) Finset.univ
      (fun b => fun z : E => chartInvGramOnE (I := I) g α a b z *
        (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k z -
          ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k z))
      (fun b _ => hsummand_diff a b)]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [partialDeriv_mul (i := m) (chartInvGramOnE (I := I) g α a b)
      (fun z : E => ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k z -
        ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k z)
      (chartInvGramOnE_differentiableAt_int' (I := I) g α a b hy)
      ((chartChristoffel_differentiableAt_int (I := I) g α a b k hy).sub
        (chartChristoffel_differentiableAt_int (I := I) g_bg α a b k hy))]
  rw [partialDeriv_sub (i := m) (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k)
      (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k)
      (chartChristoffel_differentiableAt_int (I := I) g α a b k hy)
      (chartChristoffel_differentiableAt_int (I := I) g_bg α a b k hy)]

omit [NeZero (Module.finrank ℝ E)] in
theorem partialDeriv2_chartRaisedConnectionDifference_eq
    (g g_bg : SmoothRiemannianMetric I M) (α : M)
    (d m k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g g_bg α k)) y =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α a b)) y *
            (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k y -
              ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y) +
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α a b) y *
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k) y -
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) y) +
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α a b) y *
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k) y -
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) y) +
          chartInvGramOnE (I := I) g α a b y *
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k)) y -
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k)) y)) := by
  classical
  let s : Set E := interior (extChartAt I α).target
  have hs_open : IsOpen s := isOpen_interior
  have hEqOn : Set.EqOn
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g g_bg α k))
      (fun z => ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α a b) z *
            (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k z -
              ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k z) +
          chartInvGramOnE (I := I) g α a b z *
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k) z -
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) z))) s := by
    intro z hz
    exact partialDeriv_chartRaisedConnectionDifference_eq (I := I) g g_bg α m k hz
  have hCongr := partialDerivWithin_congr_of_eqOn_of_mem
    (E := E) (i := d) hEqOn hy
  rw [partialDerivWithin_eq_partialDeriv_of_isOpen hs_open hy,
    partialDerivWithin_eq_partialDeriv_of_isOpen hs_open hy] at hCongr
  rw [hCongr]
  have hSummand : ∀ a b : Fin (Module.finrank ℝ E), DifferentiableAt ℝ
      (fun z => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α a b) z *
          (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k z -
            ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k z) +
        chartInvGramOnE (I := I) g α a b z *
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k) z -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) z)) y := by
    intro a b
    exact ((invD_diffAt (I := I) g α m a b hy).mul
      ((christ_diffAt (I := I) g α a b k hy).sub
        (christ_diffAt (I := I) g_bg α a b k hy))).add
      ((inv_diffAt (I := I) g α a b hy).mul
        ((christD_diffAt (I := I) g α m a b k hy).sub
          (christD_diffAt (I := I) g_bg α m a b k hy)))
  rw [partialDeriv_sum (i := d) Finset.univ _
      (fun a _ => DifferentiableAt.fun_sum fun b _ => hSummand a b)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [partialDeriv_sum (i := d) Finset.univ _ (fun b _ => hSummand a b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hInvD := invD_diffAt (I := I) g α m a b hy
  have hΓdiff := (christ_diffAt (I := I) g α a b k hy).sub
    (christ_diffAt (I := I) g_bg α a b k hy)
  have hInv := inv_diffAt (I := I) g α a b hy
  have hΓDdiff := (christD_diffAt (I := I) g α m a b k hy).sub
    (christD_diffAt (I := I) g_bg α m a b k hy)
  rw [partialDeriv_add (i := d)
      (fun z => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α a b) z *
        (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k z -
          ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k z))
      (fun z => chartInvGramOnE (I := I) g α a b z *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k) z -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) z))
      (hInvD.mul hΓdiff) (hInv.mul hΓDdiff),
    partialDeriv_mul (i := d)
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α a b))
      (fun z => ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k z -
        ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k z) hInvD hΓdiff,
    partialDeriv_mul (i := d) (chartInvGramOnE (I := I) g α a b)
      (fun z => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k) z -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) z)
      hInv hΓDdiff,
    partialDeriv_sub (i := d) (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k)
      (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k)
      (christ_diffAt (I := I) g α a b k hy)
      (christ_diffAt (I := I) g_bg α a b k hy),
    partialDeriv_sub (i := d)
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k))
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k))
      (christD_diffAt (I := I) g α m a b k hy)
      (christD_diffAt (I := I) g_bg α m a b k hy)]
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRaisedConnectionDifference_partialDeriv2_abs_le
    (g g_bg : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (d m k : Fin (Module.finrank ℝ E))
    {M_b D T P R S : ℝ} (hMb_nn : 0 ≤ M_b) (hD_nn : 0 ≤ D) (hT_nn : 0 ≤ T)
    (hMb : ∀ a b, |chartInvGramOnE (I := I) g α a b y| ≤ M_b)
    (hD : ∀ e a b, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
      (chartInvGramOnE (I := I) g α a b) y| ≤ D)
    (hT : ∀ e r a b, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) r (chartInvGramOnE (I := I) g α a b)) y| ≤ T)
    (hP : ∀ a b, |ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k y -
      ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y| ≤ P)
    (hR : ∀ e a b, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
        (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k) y -
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) y| ≤ R)
    (hS : ∀ e r a b, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) r (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k)) y -
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) r (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k)) y| ≤ S) :
    |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g g_bg α k)) y| ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * (T * P + 2 * D * R + M_b * S) := by
  classical
  rw [partialDeriv2_chartRaisedConnectionDifference_eq (I := I) g g_bg α d m k hy]
  have hterm : ∀ a b : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α a b)) y *
          (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k y -
            ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y) +
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α a b) y *
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k) y -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) y) +
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α a b) y *
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k) y -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) y) +
        chartInvGramOnE (I := I) g α a b y *
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k)) y -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k)) y)| ≤
        T * P + 2 * D * R + M_b * S := by
    intro a b
    calc
      |_ + _ + _ + _| ≤ ((|_| + |_|) + |_|) + |_| := _root_.DifferentialGeometry.Geometry.Connection.abs_add4_le _ _ _ _
      _ ≤ ((T * P + D * R) + D * R) + M_b * S := by
        exact add_le_add
          (add_le_add
            (add_le_add (abs_mul_le hT_nn (hT d m a b) (hP a b))
              (abs_mul_le hD_nn (hD m a b) (hR d a b)))
            (abs_mul_le hD_nn (hD d a b) (hR m a b)))
          (abs_mul_le hMb_nn (hMb a b) (hS d m a b))
      _ = T * P + 2 * D * R + M_b * S := by ring
  calc
    |∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E), _| ≤
        ∑ a : Fin (Module.finrank ℝ E), |∑ b : Fin (Module.finrank ℝ E), _| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin (Module.finrank ℝ E),
        ∑ _b : Fin (Module.finrank ℝ E), (T * P + 2 * D * R + M_b * S) := by
      refine Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun b _ => hterm a b
    _ = (Module.finrank ℝ E : ℝ) ^ 2 * (T * P + 2 * D * R + M_b * S) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRaisedConnectionDifference_partialDeriv2_sub_abs_le
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (d m k : Fin (Module.finrank ℝ E))
    {M_b D T P R S C₀ C₁ C₂ G₀ G₁ G₂ : ℝ}
    (hMb_nn : 0 ≤ M_b) (hD_nn : 0 ≤ D) (hT_nn : 0 ≤ T)
    (hC₀_nn : 0 ≤ C₀) (hC₁_nn : 0 ≤ C₁) (hC₂_nn : 0 ≤ C₂)
    (hMb₂ : ∀ a b, |chartInvGramOnE (I := I) g₂ α a b y| ≤ M_b)
    (hD₂ : ∀ e a b, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
      (chartInvGramOnE (I := I) g₂ α a b) y| ≤ D)
    (hT₂ : ∀ e r a b, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) r (chartInvGramOnE (I := I) g₂ α a b)) y| ≤ T)
    (hP₁ : ∀ a b, |ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b k y -
      ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y| ≤ P)
    (hR₁ : ∀ e a b, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
        (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b k) y -
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) y| ≤ R)
    (hS₁ : ∀ e r a b, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) r (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b k)) y -
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) r (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k)) y| ≤ S)
    (hInv : ∀ a b, |chartInvGramOnE (I := I) g₁ α a b y -
      chartInvGramOnE (I := I) g₂ α a b y| ≤
        C₀ * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y)
    (hInvD : ∀ e a b, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
        (chartInvGramOnE (I := I) g₁ α a b) y -
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e (chartInvGramOnE (I := I) g₂ α a b) y| ≤
        C₁ * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y)
    (hInvD2 : ∀ e r a b, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) r (chartInvGramOnE (I := I) g₁ α a b)) y -
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) r (chartInvGramOnE (I := I) g₂ α a b)) y| ≤
        C₂ * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y)
    (hΓ : ∀ a b q, |ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b q y -
      ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b q y| ≤
        G₀ * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y)
    (hΓD : ∀ e a b q, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
        (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b q) y -
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b q) y| ≤
        G₁ * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y)
    (hΓD2 : ∀ e r a b q, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) r (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b q)) y -
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) r (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b q)) y| ≤
        G₂ * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y) :
    |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₁ g_bg α k)) y -
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₂ g_bg α k)) y| ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        ((C₂ * P + T * G₀) + 2 * (C₁ * R + D * G₁) + (C₀ * S + M_b * G₂)) *
        DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y := by
  classical
  set J : ℝ := DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y with hJ_def
  have hJ_nn : 0 ≤ J := DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet3DiffSum_nonneg (I := I) (M := M) g₁ g₂ α y
  let K : ℝ := (C₂ * P + T * G₀) + 2 * (C₁ * R + D * G₁) + (C₀ * S + M_b * G₂)
  rw [partialDeriv2_chartRaisedConnectionDifference_eq (I := I) g₁ g_bg α d m k hy,
    partialDeriv2_chartRaisedConnectionDifference_eq (I := I) g₂ g_bg α d m k hy,
    ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  let F : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ := fun a b =>
    (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₁ α a b)) y *
        (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b k y -
          ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y) +
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₁ α a b) y *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b k) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) y) +
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g₁ α a b) y *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b k) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) y) +
      chartInvGramOnE (I := I) g₁ α a b y *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b k)) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k)) y)) -
    (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α a b)) y *
        (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b k y -
          ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y) +
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α a b) y *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b k) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) y) +
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g₂ α a b) y *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b k) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) y) +
      chartInvGramOnE (I := I) g₂ α a b y *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b k)) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k)) y))
  change |∑ a, ∑ b, F a b| ≤ (Module.finrank ℝ E : ℝ) ^ 2 * K * J
  refine (abs_sum2_bnd F (C := K * J) ?_).trans_eq ?_
  · intro a b
    dsimp only [F]
    let A₁ : ℝ := DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₁ α a b)) y *
      (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b k y -
        ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y)
    let A₂ : ℝ := DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α a b)) y *
      (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b k y -
        ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y)
    let B₁ : ℝ := DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₁ α a b) y *
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b k) y -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) y)
    let B₂ : ℝ := DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α a b) y *
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b k) y -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) y)
    let C₁' : ℝ := DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g₁ α a b) y *
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b k) y -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) y)
    let C₂' : ℝ := DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g₂ α a b) y *
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b k) y -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) y)
    let L₁ : ℝ := chartInvGramOnE (I := I) g₁ α a b y *
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b k)) y -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k)) y)
    let L₂ : ℝ := chartInvGramOnE (I := I) g₂ α a b y *
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b k)) y -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k)) y)
    change |(A₁ + B₁ + C₁' + L₁) - (A₂ + B₂ + C₂' + L₂)| ≤ K * J
    have hΓ0 : |(ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b k y -
          ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y) -
        (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b k y -
          ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y)| ≤ G₀ * J := by
      rw [show (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b k y -
          ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y) -
        (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b k y -
          ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y) =
        ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b k y -
          ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b k y by ring]
      exact hΓ a b k
    have hΓ1 : ∀ e, |(DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
            (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b k) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) y) -
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b k) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) y)| ≤
        G₁ * J := by
      intro e
      rw [show (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b k) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) y) -
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b k) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) y) =
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b k) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b k) y by ring]
      exact hΓD e a b k
    have hΓ2 : |(DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b k)) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k)) y) -
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b k)) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k)) y)| ≤
        G₂ * J := by
      rw [show (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b k)) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k)) y) -
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b k)) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k)) y) =
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b k)) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b k)) y by ring]
      exact hΓD2 d m a b k
    have hA : |A₁ - A₂| ≤ (C₂ * P + T * G₀) * J := by
      dsimp only [A₁, A₂]
      exact prod_sub_bnd hT_nn hC₂_nn hJ_nn (hT₂ d m a b) (hP₁ a b)
        (hInvD2 d m a b) hΓ0
    have hB : |B₁ - B₂| ≤ (C₁ * R + D * G₁) * J := by
      dsimp only [B₁, B₂]
      exact prod_sub_bnd hD_nn hC₁_nn hJ_nn (hD₂ m a b) (hR₁ d a b)
        (hInvD m a b) (hΓ1 d)
    have hC : |C₁' - C₂'| ≤ (C₁ * R + D * G₁) * J := by
      dsimp only [C₁', C₂']
      exact prod_sub_bnd hD_nn hC₁_nn hJ_nn (hD₂ d a b) (hR₁ m a b)
        (hInvD d a b) (hΓ1 m)
    have hL : |L₁ - L₂| ≤ (C₀ * S + M_b * G₂) * J := by
      dsimp only [L₁, L₂]
      exact prod_sub_bnd hMb_nn hC₀_nn hJ_nn (hMb₂ a b) (hS₁ d m a b)
        (hInv a b) hΓ2
    rw [show (A₁ + B₁ + C₁' + L₁) - (A₂ + B₂ + C₂' + L₂) =
      (A₁ - A₂) + (B₁ - B₂) + (C₁' - C₂') + (L₁ - L₂) by ring]
    calc
      |(A₁ - A₂) + (B₁ - B₂) + (C₁' - C₂') + (L₁ - L₂)| ≤
          ((|A₁ - A₂| + |B₁ - B₂|) + |C₁' - C₂'|) + |L₁ - L₂| := by
        exact (abs_add_le _ _).trans
          (add_le_add ((abs_add_le _ _).trans
            (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      _ ≤ (((C₂ * P + T * G₀) * J + (C₁ * R + D * G₁) * J) +
          (C₁ * R + D * G₁) * J) + (C₀ * S + M_b * G₂) * J :=
        add_le_add (add_le_add (add_le_add hA hB) hC) hL
      _ = K * J := by dsimp [K]; ring
  · ring

end DifferentialGeometry.Geometry.Connection

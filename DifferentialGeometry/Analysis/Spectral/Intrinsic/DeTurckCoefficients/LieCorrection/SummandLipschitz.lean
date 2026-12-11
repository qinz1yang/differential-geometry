module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Christoffel.Perturbation
public import DifferentialGeometry.Geometry.Connection.Coordinates.ConnectionDifference
public import DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.Components
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Symbol.SecondOrderPart

@[expose] public section
section

noncomputable section

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection

theorem abs_sum_mul_sub_sum_mul_le {ι : Type*} [Fintype ι]
    (A₁ A₂ B₁ B₂ : ι → ℝ) {Ca Cb Ma Mb jet : ℝ}
    (hjet : 0 ≤ jet) (hCa : 0 ≤ Ca) (hMa : 0 ≤ Ma)
    (hA : ∀ i, |A₁ i - A₂ i| ≤ Ca * jet)
    (hB : ∀ i, |B₁ i - B₂ i| ≤ Cb * jet)
    (hA₂ : ∀ i, |A₂ i| ≤ Ma) (hB₁ : ∀ i, |B₁ i| ≤ Mb) :
    |(∑ i, A₁ i * B₁ i) - (∑ i, A₂ i * B₂ i)| ≤
      (Fintype.card ι : ℝ) * ((Ca * Mb + Ma * Cb) * jet) := by
  classical
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (Finset.sum_le_sum
    (g := fun _ : ι => (Ca * Mb + Ma * Cb) * jet) (fun i _ => ?_)) ?_
  · have hsplit : A₁ i * B₁ i - A₂ i * B₂ i =
        (A₁ i - A₂ i) * B₁ i + A₂ i * (B₁ i - B₂ i) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have h1 : |(A₁ i - A₂ i) * B₁ i| ≤ Ca * Mb * jet := by
      rw [abs_mul]
      calc |A₁ i - A₂ i| * |B₁ i|
          ≤ (Ca * jet) * Mb := mul_le_mul (hA i) (hB₁ i) (abs_nonneg _)
              (mul_nonneg hCa hjet)
        _ = Ca * Mb * jet := by ring
    have h2 : |A₂ i * (B₁ i - B₂ i)| ≤ Ma * Cb * jet := by
      rw [abs_mul]
      calc |A₂ i| * |B₁ i - B₂ i|
          ≤ Ma * (Cb * jet) := mul_le_mul (hA₂ i) (hB i) (abs_nonneg _) hMa
        _ = Ma * Cb * jet := by ring
    calc |(A₁ i - A₂ i) * B₁ i| + |A₂ i * (B₁ i - B₂ i)|
        ≤ Ca * Mb * jet + Ma * Cb * jet := add_le_add h1 h2
      _ = (Ca * Mb + Ma * Cb) * jet := by ring
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact le_rfl

end DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection
end
end

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Set Matrix
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection

attribute [local instance] Fintype.ofFinite Classical.propDecidable




open DifferentialGeometry.Analysis.Integration.Measure.Family
open DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartChristoffel_contDiffOn_int
    (g : SmoothRiemannianMetric I M) (α : M)
    (a b k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k)
      (interior (extChartAt I α).target) :=
  chartChristoffel_contDiffOn_interior (I := I) g α a b k

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma partial_chartDeTurckVFComp_contDiffOn_int
    (g g_bg : SmoothRiemannianMetric I M) (α : M)
    (m k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartDeTurckVFComp (I := I) g g_bg α k))
      (interior (extChartAt I α).target) := by
  have hfderiv : ContDiffOn ℝ ∞ (fderiv ℝ (chartDeTurckVFComp (I := I) g g_bg α k))
      (interior (extChartAt I α).target) :=
    (chartDeTurckVFComp_contDiffOn_interior (I := I) g g_bg α k).fderiv_of_isOpen
      isOpen_interior (by rw [ENat.coe_top_add_one])
  unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
  exact hfderiv.clm_apply contDiffOn_const

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartChristoffel_differentiableAt_int
    (g : SmoothRiemannianMetric I M) (α : M)
    (a b k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k) y :=
  ((chartChristoffel_contDiffOn_int (I := I) g α a b k).contDiffAt
    (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private lemma exists_chartChristoffel_diff_bound_on_compact
    (g g_bg : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K) (hKsub : K ⊆ interior (extChartAt I α).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ a b k : Fin (Module.finrank ℝ E),
      |ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k y -
          ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y| ≤ C := by
  classical
  obtain ⟨C, hC_nn, hC⟩ := Christoffel.exists_uniform_bound_of_finite_contDiffOn_family (I := I) α
    (fun p : ((Fin (Module.finrank ℝ E)) × (Fin (Module.finrank ℝ E))) ×
        (Fin (Module.finrank ℝ E)) =>
      fun y : E => ChartBridge.Christoffel.chartChristoffel (I := I) g α p.1.1 p.1.2 p.2 y -
        ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α p.1.1 p.1.2 p.2 y)
    (fun p => (chartChristoffel_contDiffOn_int (I := I) g α p.1.1 p.1.2 p.2).sub
      (chartChristoffel_contDiffOn_int (I := I) g_bg α p.1.1 p.1.2 p.2)) hK hKsub
  exact ⟨C, hC_nn, fun y hy a b k => hC y hy ((a, b), k)⟩

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private lemma exists_partial_chartChristoffel_bound_on_compact
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K) (hKsub : K ⊆ interior (extChartAt I α).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ m a b k : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k) y| ≤ C := by
  classical
  have hsmooth : ∀ p : (((Fin (Module.finrank ℝ E)) × (Fin (Module.finrank ℝ E))) ×
        (Fin (Module.finrank ℝ E))) × (Fin (Module.finrank ℝ E)),
      ContDiffOn ℝ ∞ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p.1.1.1
          (ChartBridge.Christoffel.chartChristoffel (I := I) g α p.1.1.2 p.1.2 p.2))
        (interior (extChartAt I α).target) := by
    intro p
    have hfderiv : ContDiffOn ℝ ∞
        (fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g α p.1.1.2 p.1.2 p.2))
        (interior (extChartAt I α).target) :=
      (chartChristoffel_contDiffOn_int (I := I) g α p.1.1.2 p.1.2 p.2).fderiv_of_isOpen
        isOpen_interior (by rw [ENat.coe_top_add_one])
    unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
    exact hfderiv.clm_apply contDiffOn_const
  obtain ⟨C, hC_nn, hC⟩ := Christoffel.exists_uniform_bound_of_finite_contDiffOn_family (I := I) α
    (fun p : (((Fin (Module.finrank ℝ E)) × (Fin (Module.finrank ℝ E))) ×
        (Fin (Module.finrank ℝ E))) × (Fin (Module.finrank ℝ E)) =>
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p.1.1.1 (ChartBridge.Christoffel.chartChristoffel (I := I) g α p.1.1.2 p.1.2 p.2))
    hsmooth hK hKsub
  exact ⟨C, hC_nn, fun y hy m a b k => hC y hy (((m, a), b), k)⟩

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private lemma exists_partial_chartChristoffel_diff_bound_on_compact
    (g g_bg : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K) (hKsub : K ⊆ interior (extChartAt I α).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ m a b k : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) y| ≤ C := by
  classical
  have hsmooth : ∀ p : (((Fin (Module.finrank ℝ E)) × (Fin (Module.finrank ℝ E))) ×
        (Fin (Module.finrank ℝ E))) × (Fin (Module.finrank ℝ E)),
      ContDiffOn ℝ ∞
        (fun y : E =>
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p.1.1.1 (ChartBridge.Christoffel.chartChristoffel (I := I) g α p.1.1.2 p.1.2 p.2) y -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p.1.1.1 (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α p.1.1.2 p.1.2 p.2) y)
        (interior (extChartAt I α).target) := by
    intro p
    have hg : ContDiffOn ℝ ∞
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p.1.1.1 (ChartBridge.Christoffel.chartChristoffel (I := I) g α p.1.1.2 p.1.2 p.2))
        (interior (extChartAt I α).target) := by
      have hfderiv : ContDiffOn ℝ ∞
          (fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g α p.1.1.2 p.1.2 p.2))
          (interior (extChartAt I α).target) :=
        (chartChristoffel_contDiffOn_int (I := I) g α p.1.1.2 p.1.2 p.2).fderiv_of_isOpen
          isOpen_interior (by rw [ENat.coe_top_add_one])
      unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
      exact hfderiv.clm_apply contDiffOn_const
    have hg' : ContDiffOn ℝ ∞
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p.1.1.1 (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α p.1.1.2 p.1.2 p.2))
        (interior (extChartAt I α).target) := by
      have hfderiv : ContDiffOn ℝ ∞
          (fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α p.1.1.2 p.1.2 p.2))
          (interior (extChartAt I α).target) :=
        (chartChristoffel_contDiffOn_int (I := I) g_bg α p.1.1.2 p.1.2 p.2).fderiv_of_isOpen
          isOpen_interior (by rw [ENat.coe_top_add_one])
      unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
      exact hfderiv.clm_apply contDiffOn_const
    exact hg.sub hg'
  obtain ⟨C, hC_nn, hC⟩ := Christoffel.exists_uniform_bound_of_finite_contDiffOn_family (I := I) α
    (fun p : (((Fin (Module.finrank ℝ E)) × (Fin (Module.finrank ℝ E))) ×
        (Fin (Module.finrank ℝ E))) × (Fin (Module.finrank ℝ E)) =>
      fun y : E =>
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p.1.1.1 (ChartBridge.Christoffel.chartChristoffel (I := I) g α p.1.1.2 p.1.2 p.2) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p.1.1.1 (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α p.1.1.2 p.1.2 p.2) y)
    hsmooth hK hKsub
  exact ⟨C, hC_nn, fun y hy m a b k => hC y hy (((m, a), b), k)⟩

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private lemma exists_gramOnE_bound_on_compact
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K) (hKsub : K ⊆ interior (extChartAt I α).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ a b : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α a b y| ≤ C := by
  classical
  obtain ⟨C, hC_nn, hC⟩ := Christoffel.exists_uniform_bound_of_finite_contDiffOn_family (I := I) α
    (fun p : (Fin (Module.finrank ℝ E)) × (Fin (Module.finrank ℝ E)) =>
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α p.1 p.2)
    (fun p => (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) g α p.1 p.2).mono interior_subset) hK hKsub
  exact ⟨C, hC_nn, fun y hy a b => hC y hy (a, b)⟩

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private lemma exists_chartDeTurckVFComp_bound_on_compact
    (g g_bg : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K) (hKsub : K ⊆ interior (extChartAt I α).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ k : Fin (Module.finrank ℝ E),
      |chartDeTurckVFComp (I := I) g g_bg α k y| ≤ C := by
  classical
  obtain ⟨C, hC_nn, hC⟩ := Christoffel.exists_uniform_bound_of_finite_contDiffOn_family (I := I) α
    (fun k : Fin (Module.finrank ℝ E) => chartDeTurckVFComp (I := I) g g_bg α k)
    (fun k => chartDeTurckVFComp_contDiffOn_interior (I := I) g g_bg α k) hK hKsub
  exact ⟨C, hC_nn, fun y hy k => hC y hy k⟩

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private lemma exists_partial_chartDeTurckVFComp_bound_on_compact
    (g g_bg : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K) (hKsub : K ⊆ interior (extChartAt I α).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ m k : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartDeTurckVFComp (I := I) g g_bg α k) y| ≤ C := by
  classical
  obtain ⟨C, hC_nn, hC⟩ := Christoffel.exists_uniform_bound_of_finite_contDiffOn_family (I := I) α
    (fun p : (Fin (Module.finrank ℝ E)) × (Fin (Module.finrank ℝ E)) =>
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p.1 (chartDeTurckVFComp (I := I) g g_bg α p.2))
    (fun p => partial_chartDeTurckVFComp_contDiffOn_int (I := I) g g_bg α p.1 p.2) hK hKsub
  exact ⟨C, hC_nn, fun y hy m k => hC y hy (m, k)⟩

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem chartDeTurckVFComp_sub_abs_le
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M) {y : E}
    {Cinv CΓ M_b P : ℝ}
    (hCinv_nn : 0 ≤ Cinv) (hMb_nn : 0 ≤ M_b) (hP_nn : 0 ≤ P)
    (hP : ∀ a b k : Fin (Module.finrank ℝ E),
      |ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b k y -
          ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y| ≤ P)
    (hMb : ∀ a b : Fin (Module.finrank ℝ E),
      |chartInvGramOnE (I := I) g₂ α a b y| ≤ M_b)
    (hCinv : ∀ a b : Fin (Module.finrank ℝ E),
      |chartInvGramOnE (I := I) g₁ α a b y - chartInvGramOnE (I := I) g₂ α a b y| ≤
        Cinv * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramDiffSum (I := I) (M := M) g₁ g₂ α ((extChartAt I α).symm y))
    (hCΓ : ∀ a b k : Fin (Module.finrank ℝ E),
      |ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b k y - ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b k y| ≤
        CΓ * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y)
    (k : Fin (Module.finrank ℝ E)) :
    |chartDeTurckVFComp (I := I) g₁ g_bg α k y -
        chartDeTurckVFComp (I := I) g₂ g_bg α k y| ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * (Cinv * P + M_b * CΓ) *
        DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y := by
  classical
  rw [chartDeTurckVFComp_def, chartDeTurckVFComp_def, ← Finset.sum_sub_distrib]
  set jet1 : ℝ := DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y with hjet1_def
  have hjet1_nn : 0 ≤ jet1 := DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet1DiffSum_nonneg _ _ _ _
  set gd : ℝ := DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramDiffSum (I := I) (M := M) g₁ g₂ α ((extChartAt I α).symm y) with hgd
  have hgd_le : gd ≤ jet1 := DifferentialGeometry.Geometry.Metric.Coordinates.chartGramDiffSum_le_chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y
  have hA : ∀ a b : Fin (Module.finrank ℝ E),
      |chartInvGramOnE (I := I) g₁ α a b y - chartInvGramOnE (I := I) g₂ α a b y| ≤ Cinv * jet1 := by
    intro a b
    exact (hCinv a b).trans (mul_le_mul_of_nonneg_left hgd_le hCinv_nn)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ a : Fin (Module.finrank ℝ E),
      |(∑ b : Fin (Module.finrank ℝ E), chartInvGramOnE (I := I) g₁ α a b y *
            (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b k y - ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y)) -
        (∑ b : Fin (Module.finrank ℝ E), chartInvGramOnE (I := I) g₂ α a b y *
            (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b k y - ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y))| ≤
        (Module.finrank ℝ E : ℝ) * ((Cinv * P + M_b * CΓ) * jet1) := by
    intro a
    have h := DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.abs_sum_mul_sub_sum_mul_le
      (A₁ := fun b : Fin (Module.finrank ℝ E) => chartInvGramOnE (I := I) g₁ α a b y)
      (A₂ := fun b : Fin (Module.finrank ℝ E) => chartInvGramOnE (I := I) g₂ α a b y)
      (B₁ := fun b : Fin (Module.finrank ℝ E) => ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b k y - ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y)
      (B₂ := fun b : Fin (Module.finrank ℝ E) => ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b k y - ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y)
      hjet1_nn hCinv_nn hMb_nn (fun b => hA a b)
      (fun b => by simpa only [sub_sub_sub_cancel_right] using hCΓ a b k)
      (fun b => hMb a b) (fun b => by
        have hP_nonneg : 0 ≤ P := hP_nn
        exact hP a b k)
    simpa only [Fintype.card_fin] using h
  refine le_trans (Finset.sum_le_sum (fun a _ => hterm a)) ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (Module.finrank ℝ E : ℝ) ^ 2 * (Cinv * P + M_b * CΓ) * jet1 =
        (Module.finrank ℝ E : ℝ) *
          ((Module.finrank ℝ E : ℝ) * ((Cinv * P + M_b * CΓ) * jet1)) by ring]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem deTurckVF_abs_le
    (g g_bg : SmoothRiemannianMetric I M) (α : M) (y : E)
    (k : Fin (Module.finrank ℝ E)) {M_b P : ℝ}
    (hMb_nn : 0 ≤ M_b)
    (hMb : ∀ a b : Fin (Module.finrank ℝ E),
      |chartInvGramOnE (I := I) g α a b y| ≤ M_b)
    (hP : ∀ a b : Fin (Module.finrank ℝ E),
      |ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k y -
        ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y| ≤ P) :
    |chartDeTurckVFComp (I := I) g g_bg α k y| ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * M_b * P := by
  classical
  rw [chartDeTurckVFComp_def]
  calc
    |∑ a : Fin (Module.finrank ℝ E),
        ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α a b y *
            (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k y -
              ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y)|
        ≤ ∑ a : Fin (Module.finrank ℝ E),
            |∑ b : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g α a b y *
                (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k y -
                  ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin (Module.finrank ℝ E),
          ∑ _b : Fin (Module.finrank ℝ E), M_b * P := by
      refine Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun b _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hMb a b) (hP a b) (abs_nonneg _) hMb_nn
    _ = (Module.finrank ℝ E : ℝ) ^ 2 * M_b * P := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartDeTurckVFComp_partialDeriv_abs_le
    (g g_bg : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (m k : Fin (Module.finrank ℝ E)) {D P M_b R : ℝ}
    (hD_nn : 0 ≤ D) (hMb_nn : 0 ≤ M_b)
    (hD : ∀ a b : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α a b) y| ≤ D)
    (hP : ∀ a b : Fin (Module.finrank ℝ E),
      |ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k y -
        ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y| ≤ P)
    (hMb : ∀ a b : Fin (Module.finrank ℝ E),
      |chartInvGramOnE (I := I) g α a b y| ≤ M_b)
    (hR : ∀ a b : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k) y -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) y| ≤ R) :
    |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartDeTurckVFComp (I := I) g g_bg α k) y| ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * (D * P + M_b * R) := by
  classical
  rw [DifferentialGeometry.Geometry.Connection.partialDeriv_chartRaisedConnectionDifference_eq (I := I) g g_bg α m k hy]
  calc
    |∑ a : Fin (Module.finrank ℝ E),
        ∑ b : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α a b) y *
              (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k y -
                ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y) +
            chartInvGramOnE (I := I) g α a b y *
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k) y -
                DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
                  (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) y))|
        ≤ ∑ a : Fin (Module.finrank ℝ E),
            |∑ b : Fin (Module.finrank ℝ E),
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α a b) y *
                  (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k y -
                    ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y) +
                chartInvGramOnE (I := I) g α a b y *
                  (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
                      (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k) y -
                    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
                      (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) y))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin (Module.finrank ℝ E),
          ∑ _b : Fin (Module.finrank ℝ E), (D * P + M_b * R) := by
      refine Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun b _ => ?_
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add
        (mul_le_mul (hD a b) (hP a b) (abs_nonneg _) hD_nn)
        (mul_le_mul (hMb a b) (hR a b) (abs_nonneg _) hMb_nn)
    _ = (Module.finrank ℝ E : ℝ) ^ 2 * (D * P + M_b * R) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

omit [NeZero (Module.finrank ℝ E)]
    [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
lemma isCompact_extChartAt_symm_image_subset_source
    (α : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target) :
    IsCompact ((extChartAt I α).symm '' K) ∧
      (extChartAt I α).symm '' K ⊆ (chartAt H α).source := by
  have hKsub_target : K ⊆ (extChartAt I α).target := hKsub.trans interior_subset
  refine ⟨hK.image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := I) α).mono hKsub_target), ?_⟩
  rintro x ⟨z, hzK, rfl⟩
  have hsource : (extChartAt I α).symm z ∈ (extChartAt I α).source :=
    (extChartAt I α).map_target (hKsub_target hzK)
  rwa [extChartAt_source_eq_chartAt_source (I := I)] at hsource

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem exists_chartDeTurckVFComp_lipschitz_on_compact
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K, ∀ k : Fin (Module.finrank ℝ E),
      |chartDeTurckVFComp (I := I) g₁ g_bg α k y -
          chartDeTurckVFComp (I := I) g₂ g_bg α k y| ≤
        C * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y := by
  classical
  obtain ⟨hK'_compact, hK'_sub⟩ := isCompact_extChartAt_symm_image_subset_source (I := I) α hK hKsub
  obtain ⟨Cinv, hCinv_pos, hCinv⟩ :=
    InverseGram.exists_chartInvGramMatrix_lipschitz_on_compact (I := I) (M := M) g₁ g₂ α hK'_compact hK'_sub
  obtain ⟨CΓ, hCΓ_pos, hCΓ⟩ :=
    Christoffel.exists_chartChristoffel_lipschitz_on_compact (I := I) (M := M) g₁ g₂ α hK hKsub
  obtain ⟨P, hP_nn, hP⟩ :=
    exists_chartChristoffel_diff_bound_on_compact (I := I) g₁ g_bg α hK hKsub
  obtain ⟨M_b, hMb_nn, hMb⟩ := Christoffel.exists_chartInvGramOnE_bound_on_compact (I := I) g₂ α hK hKsub
  refine ⟨(Module.finrank ℝ E : ℝ) ^ 2 * (Cinv * P + M_b * CΓ) + 1, ?_, ?_⟩
  · have hnn : 0 ≤ (Module.finrank ℝ E : ℝ) ^ 2 * (Cinv * P + M_b * CΓ) := by
      refine mul_nonneg (by positivity) ?_
      have h1 : 0 ≤ Cinv * P := mul_nonneg hCinv_pos.le hP_nn
      have h2 : 0 ≤ M_b * CΓ := mul_nonneg hMb_nn hCΓ_pos.le
      linarith
    linarith
  intro y hy k
  have hxy_mem : (extChartAt I α).symm y ∈ (extChartAt I α).symm '' K := ⟨y, hy, rfl⟩
  have hCinv' : ∀ a b : Fin (Module.finrank ℝ E),
      |chartInvGramOnE (I := I) g₁ α a b y - chartInvGramOnE (I := I) g₂ α a b y| ≤
        Cinv * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramDiffSum (I := I) (M := M) g₁ g₂ α ((extChartAt I α).symm y) := by
    intro a b
    simpa only [chartInvGramOnE_def] using hCinv ((extChartAt I α).symm y) hxy_mem a b
  have h_pt := chartDeTurckVFComp_sub_abs_le (I := I) (M := M) g₁ g₂ g_bg α
    hCinv_pos.le hMb_nn hP_nn
    (fun a b kk => hP y hy a b kk) (fun a b => hMb y hy a b) hCinv'
    (fun a b kk => hCΓ y hy a b kk) k
  have hjet1_nn : 0 ≤ DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y :=
    DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet1DiffSum_nonneg _ _ _ _
  refine h_pt.trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) hjet1_nn

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem partialDeriv_chartDeTurckVFComp_sub_abs_le
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    {Cd Cinv CΓ CdΓ M_b P D R : ℝ}
    (hCd_nn : 0 ≤ Cd) (hCinv_nn : 0 ≤ Cinv) (hCΓ_nn : 0 ≤ CΓ)
    (hMb_nn : 0 ≤ M_b) (hP_nn : 0 ≤ P) (hD_nn : 0 ≤ D) (hR_nn : 0 ≤ R)
    (m k : Fin (Module.finrank ℝ E))
    (hCd : ∀ a b : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₁ α a b) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α a b) y| ≤
        Cd * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y)
    (hCinv : ∀ a b : Fin (Module.finrank ℝ E),
      |chartInvGramOnE (I := I) g₁ α a b y - chartInvGramOnE (I := I) g₂ α a b y| ≤
        Cinv * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramDiffSum (I := I) (M := M) g₁ g₂ α ((extChartAt I α).symm y))
    (hCΓ : ∀ a b kk : Fin (Module.finrank ℝ E),
      |ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b kk y - ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b kk y| ≤
        CΓ * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y)
    (hCdΓ : ∀ a b kk : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b kk) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b kk) y| ≤
        CdΓ * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y)
    (hP : ∀ a b kk : Fin (Module.finrank ℝ E),
      |ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b kk y -
          ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b kk y| ≤ P)
    (hMb : ∀ a b : Fin (Module.finrank ℝ E),
      |chartInvGramOnE (I := I) g₂ α a b y| ≤ M_b)
    (hD : ∀ a b : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α a b) y| ≤ D)
    (hR : ∀ a b kk : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b kk) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b kk) y| ≤ R) :
    |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartDeTurckVFComp (I := I) g₁ g_bg α k) y -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartDeTurckVFComp (I := I) g₂ g_bg α k) y| ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * (Cd * P + D * CΓ + Cinv * R + M_b * CdΓ) *
        DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y := by
  classical
  rw [DifferentialGeometry.Geometry.Connection.partialDeriv_chartRaisedConnectionDifference_eq (I := I) g₁ g_bg α m k hy,
    DifferentialGeometry.Geometry.Connection.partialDeriv_chartRaisedConnectionDifference_eq (I := I) g₂ g_bg α m k hy,
    ← Finset.sum_sub_distrib]
  set jet2 : ℝ := DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y with hjet2_def
  have hjet2_nn : 0 ≤ jet2 := DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet2DiffSum_nonneg _ _ _ _
  set jet1 : ℝ := DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y with hjet1_def
  have hjet1_le : jet1 ≤ jet2 := DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet1DiffSum_le_chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y
  set gd : ℝ := DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramDiffSum (I := I) (M := M) g₁ g₂ α ((extChartAt I α).symm y) with hgd
  have hgd_le2 : gd ≤ jet2 :=
    le_trans (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramDiffSum_le_chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y) hjet1_le
  set C0 : ℝ := Cd * P + D * CΓ + Cinv * R + M_b * CdΓ with hC0_def
  have hCd2 : ∀ a b : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₁ α a b) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α a b) y| ≤
        Cd * jet2 := by
    intro a b
    exact (hCd a b).trans (mul_le_mul_of_nonneg_left hjet1_le hCd_nn)
  have hCinv2 : ∀ a b : Fin (Module.finrank ℝ E),
      |chartInvGramOnE (I := I) g₁ α a b y - chartInvGramOnE (I := I) g₂ α a b y| ≤ Cinv * jet2 := by
    intro a b
    exact (hCinv a b).trans (mul_le_mul_of_nonneg_left hgd_le2 hCinv_nn)
  have hCΓ2 : ∀ a b kk : Fin (Module.finrank ℝ E),
      |ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b kk y - ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b kk y| ≤
        CΓ * jet2 := by
    intro a b kk
    exact (hCΓ a b kk).trans (mul_le_mul_of_nonneg_left hjet1_le hCΓ_nn)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ a : Fin (Module.finrank ℝ E),
      |(∑ b : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₁ α a b) y *
                (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b k y - ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y)
              + chartInvGramOnE (I := I) g₁ α a b y *
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b k) y -
                  DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) y))) -
        (∑ b : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α a b) y *
                (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b k y - ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y)
              + chartInvGramOnE (I := I) g₂ α a b y *
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b k) y -
                  DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) y)))| ≤
        (Module.finrank ℝ E : ℝ) * (C0 * jet2) := by
    intro a
    let dG1 : Fin (Module.finrank ℝ E) → ℝ := fun b =>
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₁ α a b) y
    let dG2 : Fin (Module.finrank ℝ E) → ℝ := fun b =>
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α a b) y
    let G1 : Fin (Module.finrank ℝ E) → ℝ := fun b => chartInvGramOnE (I := I) g₁ α a b y
    let G2 : Fin (Module.finrank ℝ E) → ℝ := fun b => chartInvGramOnE (I := I) g₂ α a b y
    let Γ1 : Fin (Module.finrank ℝ E) → ℝ := fun b =>
      ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b k y - ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y
    let Γ2 : Fin (Module.finrank ℝ E) → ℝ := fun b =>
      ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b k y - ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y
    let dΓ1 : Fin (Module.finrank ℝ E) → ℝ := fun b =>
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a b k) y -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) y
    let dΓ2 : Fin (Module.finrank ℝ E) → ℝ := fun b =>
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a b k) y -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k) y
    change |(∑ b, (dG1 b * Γ1 b + G1 b * dΓ1 b)) -
        (∑ b, (dG2 b * Γ2 b + G2 b * dΓ2 b))| ≤
      (Module.finrank ℝ E : ℝ) * (C0 * jet2)
    have hsplit :
        (∑ b, (dG1 b * Γ1 b + G1 b * dΓ1 b)) -
          (∑ b, (dG2 b * Γ2 b + G2 b * dΓ2 b)) =
        ((∑ b, dG1 b * Γ1 b) - (∑ b, dG2 b * Γ2 b)) +
          ((∑ b, G1 b * dΓ1 b) - (∑ b, G2 b * dΓ2 b)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have hgroup1 :
        |(∑ b, dG1 b * Γ1 b) - (∑ b, dG2 b * Γ2 b)| ≤
          (Module.finrank ℝ E : ℝ) * ((Cd * P + D * CΓ) * jet2) := by
      have h := DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.abs_sum_mul_sub_sum_mul_le
        (A₁ := dG1) (A₂ := dG2) (B₁ := Γ1) (B₂ := Γ2)
        hjet2_nn hCd_nn hD_nn (fun b => hCd2 a b)
        (fun b => by simpa only [Γ1, Γ2, sub_sub_sub_cancel_right] using hCΓ2 a b k)
        (fun b => hD a b) (fun b => by
          have hP_nonneg : 0 ≤ P := hP_nn
          exact hP a b k)
      simpa only [Fintype.card_fin] using h
    have hgroup2 :
        |(∑ b, G1 b * dΓ1 b) - (∑ b, G2 b * dΓ2 b)| ≤
          (Module.finrank ℝ E : ℝ) * ((Cinv * R + M_b * CdΓ) * jet2) := by
      have h := DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.abs_sum_mul_sub_sum_mul_le
        (A₁ := G1) (A₂ := G2) (B₁ := dΓ1) (B₂ := dΓ2)
        hjet2_nn hCinv_nn hMb_nn (fun b => hCinv2 a b)
        (fun b => by simpa only [dΓ1, dΓ2, sub_sub_sub_cancel_right] using hCdΓ a b k) (fun b => hMb a b) (fun b => by
          have hR_nonneg : 0 ≤ R := hR_nn
          exact hR a b k)
      simpa only [Fintype.card_fin] using h
    calc |(∑ b, dG1 b * Γ1 b) - (∑ b, dG2 b * Γ2 b)| +
          |(∑ b, G1 b * dΓ1 b) - (∑ b, G2 b * dΓ2 b)|
        ≤ (Module.finrank ℝ E : ℝ) * ((Cd * P + D * CΓ) * jet2) +
            (Module.finrank ℝ E : ℝ) * ((Cinv * R + M_b * CdΓ) * jet2) := add_le_add hgroup1 hgroup2
      _ = (Module.finrank ℝ E : ℝ) * (C0 * jet2) := by rw [hC0_def]; ring
  refine le_trans (Finset.sum_le_sum
    (g := fun _ : Fin (Module.finrank ℝ E) => (Module.finrank ℝ E : ℝ) * (C0 * jet2))
    (fun a _ => hterm a)) ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (Module.finrank ℝ E : ℝ) ^ 2 * C0 * jet2 =
        (Module.finrank ℝ E : ℝ) *
          ((Module.finrank ℝ E : ℝ) * (C0 * jet2)) by ring]

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem exists_partialDeriv_chartDeTurckVFComp_lipschitz_on_compact
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M) (m : Fin (Module.finrank ℝ E))
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K, ∀ k : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartDeTurckVFComp (I := I) g₁ g_bg α k) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartDeTurckVFComp (I := I) g₂ g_bg α k) y| ≤
        C * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y := by
  classical
  obtain ⟨hK'_compact, hK'_sub⟩ := isCompact_extChartAt_symm_image_subset_source (I := I) α hK hKsub
  obtain ⟨Cinv, hCinv_pos, hCinv⟩ :=
    InverseGram.exists_chartInvGramMatrix_lipschitz_on_compact (I := I) (M := M) g₁ g₂ α hK'_compact hK'_sub
  obtain ⟨CΓ, hCΓ_pos, hCΓ⟩ :=
    Christoffel.exists_chartChristoffel_lipschitz_on_compact (I := I) (M := M) g₁ g₂ α hK hKsub
  obtain ⟨CdΓ, hCdΓ_pos, hCdΓ⟩ :=
    Christoffel.exists_chartChristoffelDeriv_lipschitz_on_compact (I := I) (M := M) g₁ g₂ α m hK hKsub
  obtain ⟨Mb1, hMb1_nn, hMb1⟩ := Christoffel.exists_chartInvGramOnE_bound_on_compact (I := I) g₁ α hK hKsub
  obtain ⟨Mb2, hMb2_nn, hMb2⟩ := Christoffel.exists_chartInvGramOnE_bound_on_compact (I := I) g₂ α hK hKsub
  set M_b : ℝ := max Mb1 Mb2 with hMb_def
  have hMb_nn : 0 ≤ M_b := le_max_of_le_left hMb1_nn
  obtain ⟨Q, hQ_nn, hQ⟩ := Christoffel.exists_partial_chartGramOnE_bound_on_compact (I := I) g₁ α hK hKsub
  obtain ⟨P, hP_nn, hP⟩ :=
    exists_chartChristoffel_diff_bound_on_compact (I := I) g₁ g_bg α hK hKsub
  obtain ⟨D, hD_nn, hD⟩ := Christoffel.exists_partialDeriv_chartInvGramOnE_bound_on_compact (I := I) g₂ α hK hKsub
  obtain ⟨R, hR_nn, hR⟩ :=
    exists_partial_chartChristoffel_diff_bound_on_compact (I := I) g₁ g_bg α hK hKsub
  set Cd : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 * (2 * Cinv * M_b * Q + M_b ^ 2) with hCd_def
  have hCd_nn : 0 ≤ Cd := by
    refine mul_nonneg (by positivity) ?_
    have h1 : 0 ≤ 2 * Cinv * M_b * Q := by positivity
    have h2 : 0 ≤ M_b ^ 2 := sq_nonneg _
    linarith
  set C0 : ℝ := Cd * P + D * CΓ + Cinv * R + M_b * CdΓ with hC0_def
  have hC0_nn : 0 ≤ C0 := by
    refine add_nonneg (add_nonneg (add_nonneg (mul_nonneg hCd_nn hP_nn)
      (mul_nonneg hD_nn hCΓ_pos.le)) (mul_nonneg hCinv_pos.le hR_nn))
      (mul_nonneg hMb_nn hCdΓ_pos.le)
  refine ⟨(Module.finrank ℝ E : ℝ) ^ 2 * C0 + 1, ?_, ?_⟩
  · have hnn : 0 ≤ (Module.finrank ℝ E : ℝ) ^ 2 * C0 := mul_nonneg (by positivity) hC0_nn
    linarith
  intro y hy k
  have hy_int : y ∈ interior (extChartAt I α).target := hKsub hy
  have hxy_mem : (extChartAt I α).symm y ∈ (extChartAt I α).symm '' K := ⟨y, hy, rfl⟩
  have hCinv' : ∀ a b : Fin (Module.finrank ℝ E),
      |chartInvGramOnE (I := I) g₁ α a b y - chartInvGramOnE (I := I) g₂ α a b y| ≤
        Cinv * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramDiffSum (I := I) (M := M) g₁ g₂ α ((extChartAt I α).symm y) := by
    intro a b
    simpa only [chartInvGramOnE_def] using hCinv ((extChartAt I α).symm y) hxy_mem a b
  have hMb1' : ∀ a b, |chartInvGramOnE (I := I) g₁ α a b y| ≤ M_b :=
    fun a b => (hMb1 y hy a b).trans (le_max_left _ _)
  have hMb2' : ∀ a b, |chartInvGramOnE (I := I) g₂ α a b y| ≤ M_b :=
    fun a b => (hMb2 y hy a b).trans (le_max_right _ _)
  have hCd : ∀ a b : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₁ α a b) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α a b) y| ≤
        Cd * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y := by
    intro a b
    exact DifferentialGeometry.Geometry.Metric.Coordinates.partialDeriv_chartInvGramOnE_sub_abs_le (I := I) (M := M) g₁ g₂ α hy_int
      hMb_nn hQ_nn hCinv_pos.le hMb1' hMb2' (fun mm aa bb => hQ y hy mm aa bb) hCinv' m a b
  have h_pt := partialDeriv_chartDeTurckVFComp_sub_abs_le (I := I) (M := M) g₁ g₂ g_bg α hy_int
    hCd_nn hCinv_pos.le hCΓ_pos.le hMb_nn hP_nn hD_nn hR_nn m k
    hCd hCinv' (fun a b kk => hCΓ y hy a b kk) (fun a b kk => hCdΓ y hy a b kk)
    (fun a b kk => hP y hy a b kk) hMb2' (fun a b => hD y hy m a b)
    (fun a b kk => hR y hy m a b kk)
  have hjet2_nn : 0 ≤ DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y :=
    DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet2DiffSum_nonneg _ _ _ _
  refine h_pt.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hjet2_nn
  rw [← hC0_def]
  linarith

def chartLieDeTurckComp (g g_bg : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (∑ k : Fin (Module.finrank ℝ E),
      chartDeTurckVFComp (I := I) g g_bg α k y *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) y)
  + (∑ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α k j y *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g g_bg α k) y)
  + (∑ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i k y *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g g_bg α k) y)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
@[simp] lemma chartLieDeTurckComp_def
    (g g_bg : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (y : E) :
    chartLieDeTurckComp (I := I) g g_bg α i j y =
      (∑ k : Fin (Module.finrank ℝ E),
          chartDeTurckVFComp (I := I) g g_bg α k y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) y)
      + (∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α k j y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g g_bg α k) y)
      + (∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i k y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g g_bg α k) y) := rfl

private lemma sum_prod_sub_abs_le
    {n : ℕ} (A₁ A₂ B₁ B₂ : Fin n → ℝ) {Ca Cb Ma Mb jet : ℝ}
    (hjet_nn : 0 ≤ jet) (hCa_nn : 0 ≤ Ca) (hMa_nn : 0 ≤ Ma)
    (hCa : ∀ k, |A₁ k - A₂ k| ≤ Ca * jet) (hCb : ∀ k, |B₁ k - B₂ k| ≤ Cb * jet)
    (hMa : ∀ k, |A₂ k| ≤ Ma) (hMb : ∀ k, |B₁ k| ≤ Mb) :
    |(∑ k, A₁ k * B₁ k) - (∑ k, A₂ k * B₂ k)| ≤
      (n : ℝ) * ((Ca * Mb + Ma * Cb) * jet) := by
  simpa only [Fintype.card_fin] using
    DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.abs_sum_mul_sub_sum_mul_le
      (A₁ := A₁) (A₂ := A₂) (B₁ := B₁) (B₂ := B₂)
      hjet_nn hCa_nn hMa_nn hCa hCb hMa hMb

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartLie_sub_abs_le
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M) (y : E)
    (i j : Fin (Module.finrank ℝ E))
    {Cw U Q V Gb Cdw : ℝ} (hCw_nn : 0 ≤ Cw) (hU_nn : 0 ≤ U) (hGb_nn : 0 ≤ Gb)
    (hCw : ∀ k : Fin (Module.finrank ℝ E),
      |chartDeTurckVFComp (I := I) g₁ g_bg α k y -
        chartDeTurckVFComp (I := I) g₂ g_bg α k y| ≤
          Cw * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y)
    (hU : ∀ k : Fin (Module.finrank ℝ E),
      |chartDeTurckVFComp (I := I) g₂ g_bg α k y| ≤ U)
    (hQ : ∀ k : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α i j) y| ≤ Q)
    (hV : ∀ m k : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartDeTurckVFComp (I := I) g₁ g_bg α k) y| ≤ V)
    (hGb : ∀ a b : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α a b y| ≤ Gb)
    (hCdw : ∀ m k : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartDeTurckVFComp (I := I) g₁ g_bg α k) y -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartDeTurckVFComp (I := I) g₂ g_bg α k) y| ≤
          Cdw * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y) :
    |chartLieDeTurckComp (I := I) g₁ g_bg α i j y -
      chartLieDeTurckComp (I := I) g₂ g_bg α i j y| ≤
        (Module.finrank ℝ E : ℝ) *
          ((Cw * Q + U * 1) + (1 * V + Gb * Cdw) + (1 * V + Gb * Cdw)) *
            DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y := by
  classical
  set jet2 : ℝ := DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y with hjet2_def
  have hjet2_nn : 0 ≤ jet2 := DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet2DiffSum_nonneg _ _ _ _
  have hjet1_le : DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y ≤ jet2 :=
    DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet1DiffSum_le_chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y
  have hG_partial_diff : ∀ k : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α i j) y -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α i j) y| ≤ 1 * jet2 := by
    intro k
    rw [one_mul]
    refine (DifferentialGeometry.Geometry.Metric.Coordinates.partialDeriv_chartGramOnE_sub_abs_le_chartGramPartialDiffSum (I := I) (M := M)
      g₁ g₂ α y k i j).trans ?_
    exact (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramPartialDiffSum_le_chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y).trans hjet1_le
  have hGram_diff : ∀ a b : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α a b y - DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α a b y| ≤
        1 * jet2 := by
    intro a b
    rw [one_mul, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def]
    refine (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_sub_entry_abs_le_chartGramDiffSum (I := I) (M := M)
      g₁ g₂ α ((extChartAt I α).symm y) a b).trans ?_
    exact (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramDiffSum_le_chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y).trans hjet1_le
  let A₁ : ℝ := ∑ k, chartDeTurckVFComp (I := I) g₁ g_bg α k y *
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α i j) y
  let A₂ : ℝ := ∑ k, chartDeTurckVFComp (I := I) g₂ g_bg α k y *
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α i j) y
  let B₁ : ℝ := ∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α k j y *
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α k) y
  let B₂ : ℝ := ∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α k j y *
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₂ g_bg α k) y
  let C₁ : ℝ := ∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α i k y *
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₁ g_bg α k) y
  let C₂ : ℝ := ∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α i k y *
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₂ g_bg α k) y
  have hA : |A₁ - A₂| ≤
      (Module.finrank ℝ E : ℝ) * ((Cw * Q + U * 1) * jet2) := by
    dsimp [A₁, A₂]
    exact sum_prod_sub_abs_le
      (A₁ := fun k => chartDeTurckVFComp (I := I) g₁ g_bg α k y)
      (A₂ := fun k => chartDeTurckVFComp (I := I) g₂ g_bg α k y)
      (B₁ := fun k => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α i j) y)
      (B₂ := fun k => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α i j) y)
      hjet2_nn hCw_nn hU_nn hCw hG_partial_diff hU hQ
  have hB : |B₁ - B₂| ≤
      (Module.finrank ℝ E : ℝ) * ((1 * V + Gb * Cdw) * jet2) := by
    dsimp [B₁, B₂]
    exact sum_prod_sub_abs_le
      (A₁ := fun k => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α k j y)
      (A₂ := fun k => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α k j y)
      (B₁ := fun k => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
        (chartDeTurckVFComp (I := I) g₁ g_bg α k) y)
      (B₂ := fun k => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
        (chartDeTurckVFComp (I := I) g₂ g_bg α k) y)
      hjet2_nn (by norm_num) hGb_nn
      (fun k => hGram_diff k j) (fun k => hCdw i k) (fun k => hGb k j) (fun k => hV i k)
  have hC : |C₁ - C₂| ≤
      (Module.finrank ℝ E : ℝ) * ((1 * V + Gb * Cdw) * jet2) := by
    dsimp [C₁, C₂]
    exact sum_prod_sub_abs_le
      (A₁ := fun k => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α i k y)
      (A₂ := fun k => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α i k y)
      (B₁ := fun k => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
        (chartDeTurckVFComp (I := I) g₁ g_bg α k) y)
      (B₂ := fun k => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
        (chartDeTurckVFComp (I := I) g₂ g_bg α k) y)
      hjet2_nn (by norm_num) hGb_nn
      (fun k => hGram_diff i k) (fun k => hCdw j k) (fun k => hGb i k) (fun k => hV j k)
  rw [chartLieDeTurckComp_def, chartLieDeTurckComp_def]
  change |(A₁ + B₁ + C₁) - (A₂ + B₂ + C₂)| ≤ _
  calc
    |(A₁ + B₁ + C₁) - (A₂ + B₂ + C₂)| =
        |(A₁ - A₂) + (B₁ - B₂) + (C₁ - C₂)| := by
      apply congrArg abs
      ring
    _ ≤ (|A₁ - A₂| + |B₁ - B₂|) + |C₁ - C₂| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
    _ ≤ ((Module.finrank ℝ E : ℝ) * ((Cw * Q + U * 1) * jet2) +
        (Module.finrank ℝ E : ℝ) * ((1 * V + Gb * Cdw) * jet2)) +
        (Module.finrank ℝ E : ℝ) * ((1 * V + Gb * Cdw) * jet2) :=
      add_le_add (add_le_add hA hB) hC
    _ = (Module.finrank ℝ E : ℝ) *
          ((Cw * Q + U * 1) + (1 * V + Gb * Cdw) + (1 * V + Gb * Cdw)) * jet2 := by
      ring

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private lemma exists_partialDeriv_chartDeTurckVFComp_lipschitz_alldir
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K, ∀ m k : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartDeTurckVFComp (I := I) g₁ g_bg α k) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartDeTurckVFComp (I := I) g₂ g_bg α k) y| ≤
        C * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y := by
  classical
  have hper : ∀ m : Fin (Module.finrank ℝ E), ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K,
      ∀ k : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartDeTurckVFComp (I := I) g₁ g_bg α k) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartDeTurckVFComp (I := I) g₂ g_bg α k) y| ≤
        C * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y := fun m =>
    exists_partialDeriv_chartDeTurckVFComp_lipschitz_on_compact (I := I) (M := M)
      g₁ g₂ g_bg α m hK hKsub
  choose C hC_pos hC using hper
  refine ⟨Finset.univ.sup' Finset.univ_nonempty C, ?_, ?_⟩
  · exact lt_of_lt_of_le (hC_pos (Classical.arbitrary _))
      (Finset.le_sup' C (Finset.mem_univ (Classical.arbitrary _)))
  · intro y hy m k
    refine (hC m y hy k).trans ?_
    refine mul_le_mul_of_nonneg_right (Finset.le_sup' C (Finset.mem_univ m)) ?_
    exact DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet2DiffSum_nonneg _ _ _ _

omit [NeZero (Module.finrank ℝ E)] in
theorem chartLie_pou_lip
    [CompactSpace M]
    {ι : Type*} (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hequiv : ∀ k : ι, ∀ b : M, ∀ v : TangentSpace I b,
      Λ⁻¹ * gBase.inner b v v ≤ (gSeq k).inner b v v ∧
        (gSeq k).inner b v v ≤ Λ * gBase.inner b v v)
    (Q₀ : ℝ) (hQ₀_nn : 0 ≤ Q₀)
    (hQ₀ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gSeq k) α a c (extChartAt I α b)| ≤ Q₀)
    (Q₁ : ℝ) (hQ₁_nn : 0 ≤ Q₁)
    (hQ₁ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gSeq k) α a c)
              (extChartAt I α b)| ≤ Q₁)
    (hQ₁Base : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ b ∈ tsupport
        ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) gBase α a c)
              (extChartAt I α b)| ≤ Q₁)
    (Q₂ : ℝ) (hQ₂_nn : 0 ≤ Q₂)
    (hQ₂ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ c m a q : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) c
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
              (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gSeq k) α a q)) (extChartAt I α b)| ≤ Q₂)
    (hQ₂Base : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ b ∈ tsupport
        ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ c m a q : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) c
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
              (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) gBase α a q)) (extChartAt I α b)| ≤ Q₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ k₁ k₂ : ι, ∀ b ∈ tsupport
          ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ i j : Fin (Module.finrank ℝ E),
            |chartLieDeTurckComp (I := I) (gSeq k₁) gBase α i j (extChartAt I α b) -
              chartLieDeTurckComp (I := I) (gSeq k₂) gBase α i j (extChartAt I α b)| ≤
                C * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M)
                  (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
  classical
  obtain ⟨M_b, hM_b_pos, hMb⟩ :=
    DifferentialGeometry.Analysis.Calculus.Manifold.chartInvGram_pou_bnd
      (I := I) (M := M) gBase gSeq Λ hΛ hequiv
  obtain ⟨Cinv, hCinv_pos, hInvLip⟩ :=
    InverseGram.chartInvGram_pou_lip (I := I) (M := M) gBase gSeq Λ hΛ hequiv
  obtain ⟨CΓ, hCΓ_pos, hΓLip⟩ :=
    Christoffel.christoffel_pou_lip (I := I) (M := M) gBase gSeq Λ hΛ hequiv
      Q₁ hQ₁_nn hQ₁
  obtain ⟨Cd, hCd_pos, hInvDLip⟩ :=
    Christoffel.invGramD_pou_lip (I := I) (M := M) gBase gSeq Λ hΛ hequiv
      Q₁ hQ₁_nn hQ₁
  obtain ⟨CdΓ, hCdΓ_pos, hΓDLip⟩ :=
    Christoffel.christoffelD_pou_lip (I := I) (M := M) gBase gSeq Λ hΛ hequiv
      Q₁ hQ₁_nn hQ₁ Q₂ hQ₂_nn hQ₂
  obtain ⟨MΓ, hMΓ_nn, hMΓ⟩ :=
    Christoffel.christoffel_pou_bnd (I := I) (M := M) gBase gSeq Λ hΛ hequiv
      Q₁ hQ₁_nn hQ₁
  obtain ⟨MdΓ, hMdΓ_nn, hMdΓ⟩ :=
    Christoffel.christoffelD_pou_bnd (I := I) (M := M) gBase gSeq Λ hΛ hequiv
      Q₁ hQ₁_nn hQ₁ Q₂ hQ₂_nn hQ₂
  have hbase_equiv : ∀ _k : Unit, ∀ b : M, ∀ v : TangentSpace I b,
      (1 : ℝ)⁻¹ * gBase.inner b v v ≤ gBase.inner b v v ∧
        gBase.inner b v v ≤ (1 : ℝ) * gBase.inner b v v := by
    intro _ b v
    simp only [inv_one, one_mul, le_refl, and_self]
  obtain ⟨MΓb, hMΓb_nn, hMΓb⟩ :=
    Christoffel.christoffel_pou_bnd (I := I) (M := M) gBase (fun _ : Unit => gBase)
      1 (le_refl 1) hbase_equiv Q₁ hQ₁_nn
      (fun α hα _ b hb m a c => hQ₁Base α hα b hb m a c)
  obtain ⟨MdΓb, hMdΓb_nn, hMdΓb⟩ :=
    Christoffel.christoffelD_pou_bnd (I := I) (M := M) gBase (fun _ : Unit => gBase)
      1 (le_refl 1) hbase_equiv Q₁ hQ₁_nn
      (fun α hα _ b hb m a c => hQ₁Base α hα b hb m a c)
      Q₂ hQ₂_nn
      (fun α hα _ b hb c m a q => hQ₂Base α hα b hb c m a q)
  let n : ℝ := Module.finrank ℝ E
  let P : ℝ := MΓ + MΓb
  let R : ℝ := MdΓ + MdΓb
  let D : ℝ := n ^ 2 * M_b ^ 2 * Q₁
  let Cw : ℝ := n ^ 2 * (Cinv * P + M_b * CΓ)
  let Cdw : ℝ := n ^ 2 * (Cd * P + D * CΓ + Cinv * R + M_b * CdΓ)
  let U : ℝ := n ^ 2 * M_b * P
  let V : ℝ := n ^ 2 * (D * P + M_b * R)
  let C : ℝ := n * ((Cw * Q₁ + U * 1) +
    (1 * V + Q₀ * Cdw) + (1 * V + Q₀ * Cdw)) + 1
  have hn_nn : 0 ≤ n := by
    dsimp [n]
    exact_mod_cast Nat.zero_le (n := Module.finrank ℝ E)
  have hP_nn : 0 ≤ P := add_nonneg hMΓ_nn hMΓb_nn
  have hR_nn : 0 ≤ R := add_nonneg hMdΓ_nn hMdΓb_nn
  have hD_nn : 0 ≤ D := mul_nonneg (mul_nonneg (sq_nonneg n) (sq_nonneg M_b)) hQ₁_nn
  have hCw_nn : 0 ≤ Cw := mul_nonneg (sq_nonneg n)
    (add_nonneg (mul_nonneg hCinv_pos.le hP_nn) (mul_nonneg hM_b_pos.le hCΓ_pos.le))
  have hCdw_nn : 0 ≤ Cdw := mul_nonneg (sq_nonneg n)
    (add_nonneg
      (add_nonneg
        (add_nonneg (mul_nonneg hCd_pos.le hP_nn) (mul_nonneg hD_nn hCΓ_pos.le))
        (mul_nonneg hCinv_pos.le hR_nn))
      (mul_nonneg hM_b_pos.le hCdΓ_pos.le))
  have hU_nn : 0 ≤ U := mul_nonneg (mul_nonneg (sq_nonneg n) hM_b_pos.le) hP_nn
  have hV_nn : 0 ≤ V := mul_nonneg (sq_nonneg n)
    (add_nonneg (mul_nonneg hD_nn hP_nn) (mul_nonneg hM_b_pos.le hR_nn))
  have hC_pos : 0 < C := by
    have hfirst : 0 ≤ Cw * Q₁ + U * 1 :=
      add_nonneg (mul_nonneg hCw_nn hQ₁_nn) (mul_nonneg hU_nn zero_le_one)
    have hsecond : 0 ≤ 1 * V + Q₀ * Cdw :=
      add_nonneg (mul_nonneg zero_le_one hV_nn) (mul_nonneg hQ₀_nn hCdw_nn)
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg hn_nn (add_nonneg (add_nonneg hfirst hsecond) hsecond)) one_pos
  refine ⟨C, hC_pos, ?_⟩
  intro α hα k₁ k₂ b hb i j
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.InnerBounds.pouTsupport_subset_baseSet
      (I := I) (M := M) α hb
  have hb_source : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I),
      ← trivializationAt_baseSet_eq_chartAt_source (I := I)]
    exact hb_base
  have hleft : (extChartAt I α).symm (extChartAt I α b) = b :=
    (extChartAt I α).left_inv hb_source
  have hy : extChartAt I α b ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α
      ((extChartAt I α).map_source hb_source)
  have hjet2_nn : 0 ≤ DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M)
      (gSeq k₁) (gSeq k₂) α (extChartAt I α b) :=
    DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet2DiffSum_nonneg _ _ _ _
  have hjet1_le : DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet1DiffSum (I := I) (M := M)
      (gSeq k₁) (gSeq k₂) α (extChartAt I α b) ≤
        DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M)
          (gSeq k₁) (gSeq k₂) α (extChartAt I α b) :=
    DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet1DiffSum_le_chartMetricJet2DiffSum (I := I) (M := M)
      (gSeq k₁) (gSeq k₂) α (extChartAt I α b)
  have hMb1 : ∀ a c : Fin (Module.finrank ℝ E),
      |chartInvGramOnE (I := I) (gSeq k₁) α a c (extChartAt I α b)| ≤ M_b := by
    intro a c
    rw [chartInvGramOnE_def, hleft]
    exact hMb α hα k₁ b hb a c
  have hMb2 : ∀ a c : Fin (Module.finrank ℝ E),
      |chartInvGramOnE (I := I) (gSeq k₂) α a c (extChartAt I α b)| ≤ M_b := by
    intro a c
    rw [chartInvGramOnE_def, hleft]
    exact hMb α hα k₂ b hb a c
  have hD1 : ∀ m a c : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (chartInvGramOnE (I := I) (gSeq k₁) α a c) (extChartAt I α b)| ≤ D := by
    intro m a c
    simpa only [D, n] using
      DifferentialGeometry.Geometry.Metric.Coordinates.invGramD_abs_le (I := I) (M := M) (gSeq k₁) α hy hM_b_pos.le hMb1
        (fun r p q => hQ₁ α hα k₁ b hb r p q) m a c
  have hD2 : ∀ m a c : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (chartInvGramOnE (I := I) (gSeq k₂) α a c) (extChartAt I α b)| ≤ D := by
    intro m a c
    simpa only [D, n] using
      DifferentialGeometry.Geometry.Metric.Coordinates.invGramD_abs_le (I := I) (M := M) (gSeq k₂) α hy hM_b_pos.le hMb2
        (fun r p q => hQ₁ α hα k₂ b hb r p q) m a c
  have hP1 : ∀ a c q : Fin (Module.finrank ℝ E),
      |ChartBridge.Christoffel.chartChristoffel (I := I) (gSeq k₁) α a c q (extChartAt I α b) -
        ChartBridge.Christoffel.chartChristoffel (I := I) gBase α a c q (extChartAt I α b)| ≤ P := by
    intro a c q
    calc
      |ChartBridge.Christoffel.chartChristoffel (I := I) (gSeq k₁) α a c q (extChartAt I α b) -
          ChartBridge.Christoffel.chartChristoffel (I := I) gBase α a c q (extChartAt I α b)|
          ≤ |ChartBridge.Christoffel.chartChristoffel (I := I) (gSeq k₁) α a c q (extChartAt I α b)| +
            |ChartBridge.Christoffel.chartChristoffel (I := I) gBase α a c q (extChartAt I α b)| := by
              rw [sub_eq_add_neg]
              simpa only [abs_neg] using abs_add_le
                (ChartBridge.Christoffel.chartChristoffel (I := I) (gSeq k₁) α a c q (extChartAt I α b))
                (-ChartBridge.Christoffel.chartChristoffel (I := I) gBase α a c q (extChartAt I α b))
      _ ≤ MΓ + MΓb := add_le_add
        (hMΓ α hα k₁ b hb a c q) (hMΓb α hα () b hb a c q)
      _ = P := rfl
  have hP2 : ∀ a c q : Fin (Module.finrank ℝ E),
      |ChartBridge.Christoffel.chartChristoffel (I := I) (gSeq k₂) α a c q (extChartAt I α b) -
        ChartBridge.Christoffel.chartChristoffel (I := I) gBase α a c q (extChartAt I α b)| ≤ P := by
    intro a c q
    calc
      |ChartBridge.Christoffel.chartChristoffel (I := I) (gSeq k₂) α a c q (extChartAt I α b) -
          ChartBridge.Christoffel.chartChristoffel (I := I) gBase α a c q (extChartAt I α b)|
          ≤ |ChartBridge.Christoffel.chartChristoffel (I := I) (gSeq k₂) α a c q (extChartAt I α b)| +
            |ChartBridge.Christoffel.chartChristoffel (I := I) gBase α a c q (extChartAt I α b)| := by
              rw [sub_eq_add_neg]
              simpa only [abs_neg] using abs_add_le
                (ChartBridge.Christoffel.chartChristoffel (I := I) (gSeq k₂) α a c q (extChartAt I α b))
                (-ChartBridge.Christoffel.chartChristoffel (I := I) gBase α a c q (extChartAt I α b))
      _ ≤ MΓ + MΓb := add_le_add
        (hMΓ α hα k₂ b hb a c q) (hMΓb α hα () b hb a c q)
      _ = P := rfl
  have hR1 : ∀ m a c q : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
          (ChartBridge.Christoffel.chartChristoffel (I := I) (gSeq k₁) α a c q) (extChartAt I α b) -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
          (ChartBridge.Christoffel.chartChristoffel (I := I) gBase α a c q) (extChartAt I α b)| ≤ R := by
    intro m a c q
    calc
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
          (ChartBridge.Christoffel.chartChristoffel (I := I) (gSeq k₁) α a c q) (extChartAt I α b) -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
          (ChartBridge.Christoffel.chartChristoffel (I := I) gBase α a c q) (extChartAt I α b)|
          ≤ |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
              (ChartBridge.Christoffel.chartChristoffel (I := I) (gSeq k₁) α a c q) (extChartAt I α b)| +
            |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
              (ChartBridge.Christoffel.chartChristoffel (I := I) gBase α a c q) (extChartAt I α b)| := by
              rw [sub_eq_add_neg]
              simpa only [abs_neg] using abs_add_le
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
                  (ChartBridge.Christoffel.chartChristoffel (I := I) (gSeq k₁) α a c q) (extChartAt I α b))
                (-DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
                  (ChartBridge.Christoffel.chartChristoffel (I := I) gBase α a c q) (extChartAt I α b))
      _ ≤ MdΓ + MdΓb := add_le_add
        (hMdΓ α hα k₁ b hb m a c q) (hMdΓb α hα () b hb m a c q)
      _ = R := rfl
  have hInv : ∀ a c : Fin (Module.finrank ℝ E),
      |chartInvGramOnE (I := I) (gSeq k₁) α a c (extChartAt I α b) -
        chartInvGramOnE (I := I) (gSeq k₂) α a c (extChartAt I α b)| ≤
          Cinv * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramDiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α ((extChartAt I α).symm (extChartAt I α b)) := by
    intro a c
    rw [chartInvGramOnE_def, chartInvGramOnE_def, hleft]
    exact hInvLip α hα k₁ k₂ b hb a c
  have hCw : ∀ q : Fin (Module.finrank ℝ E),
      |chartDeTurckVFComp (I := I) (gSeq k₁) gBase α q (extChartAt I α b) -
        chartDeTurckVFComp (I := I) (gSeq k₂) gBase α q (extChartAt I α b)| ≤
          Cw * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
    intro q
    have hpoint := chartDeTurckVFComp_sub_abs_le (I := I) (M := M)
      (gSeq k₁) (gSeq k₂) gBase α hCinv_pos.le hM_b_pos.le hP_nn
      hP1 hMb2 hInv (fun a c r => hΓLip α hα k₁ k₂ b hb a c r) q
    have hpoint' :
        |chartDeTurckVFComp (I := I) (gSeq k₁) gBase α q (extChartAt I α b) -
          chartDeTurckVFComp (I := I) (gSeq k₂) gBase α q (extChartAt I α b)| ≤
            Cw * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet1DiffSum (I := I) (M := M)
              (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
      simpa only [Cw, n] using hpoint
    exact hpoint'.trans (mul_le_mul_of_nonneg_left hjet1_le hCw_nn)
  have hCdw : ∀ m q : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
          (chartDeTurckVFComp (I := I) (gSeq k₁) gBase α q) (extChartAt I α b) -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
          (chartDeTurckVFComp (I := I) (gSeq k₂) gBase α q) (extChartAt I α b)| ≤
          Cdw * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
    intro m q
    simpa only [Cdw, D, n] using
      partialDeriv_chartDeTurckVFComp_sub_abs_le (I := I) (M := M)
        (gSeq k₁) (gSeq k₂) gBase α hy hCd_pos.le hCinv_pos.le hCΓ_pos.le
        hM_b_pos.le hP_nn hD_nn hR_nn m q
        (fun a c => hInvDLip α hα k₁ k₂ b hb m a c) hInv
        (fun a c r => hΓLip α hα k₁ k₂ b hb a c r)
        (fun a c r => hΓDLip α hα k₁ k₂ b hb m a c r)
        hP1 hMb2 (hD2 m) (hR1 m)
  have hU : ∀ q : Fin (Module.finrank ℝ E),
      |chartDeTurckVFComp (I := I) (gSeq k₂) gBase α q (extChartAt I α b)| ≤ U := by
    intro q
    simpa only [U, n] using
      deTurckVF_abs_le (I := I) (M := M) (gSeq k₂) gBase α
        (extChartAt I α b) q hM_b_pos.le hMb2 (fun a c => hP2 a c q)
  have hV : ∀ m q : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (chartDeTurckVFComp (I := I) (gSeq k₁) gBase α q) (extChartAt I α b)| ≤ V := by
    intro m q
    simpa only [V, D, n] using
      chartDeTurckVFComp_partialDeriv_abs_le (I := I) (M := M) (gSeq k₁) gBase α hy m q
        hD_nn hM_b_pos.le (hD1 m) (fun a c => hP1 a c q) hMb1
        (fun a c => hR1 m a c q)
  have hpoint := chartLie_sub_abs_le (I := I) (M := M)
    (gSeq k₁) (gSeq k₂) gBase α (extChartAt I α b) i j
    hCw_nn hU_nn hQ₀_nn hCw hU (fun q => hQ₁ α hα k₁ b hb q i j)
    hV (fun a c => hQ₀ α hα k₂ b hb a c) hCdw
  exact hpoint.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hjet2_nn)

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem exists_chartLieDeTurckComp_lipschitz_on_compact
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K, ∀ i j : Fin (Module.finrank ℝ E),
      |chartLieDeTurckComp (I := I) g₁ g_bg α i j y -
          chartLieDeTurckComp (I := I) g₂ g_bg α i j y| ≤
        C * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y := by
  classical
  obtain ⟨Cw, hCw_pos, hCw⟩ :=
    exists_chartDeTurckVFComp_lipschitz_on_compact (I := I) (M := M) g₁ g₂ g_bg α hK hKsub
  obtain ⟨U, hU_nn, hU⟩ := exists_chartDeTurckVFComp_bound_on_compact (I := I) g₂ g_bg α hK hKsub
  obtain ⟨Q, hQ_nn, hQ⟩ := Christoffel.exists_partial_chartGramOnE_bound_on_compact (I := I) g₁ α hK hKsub
  obtain ⟨Gb, hGb_nn, hGb⟩ := exists_gramOnE_bound_on_compact (I := I) g₂ α hK hKsub
  obtain ⟨Cdw, hCdw_pos, hCdw⟩ :=
    exists_partialDeriv_chartDeTurckVFComp_lipschitz_alldir (I := I) (M := M) g₁ g₂ g_bg α hK hKsub
  obtain ⟨V, hV_nn, hV⟩ :=
    exists_partial_chartDeTurckVFComp_bound_on_compact (I := I) g₁ g_bg α hK hKsub
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn_def
  refine ⟨n * ((Cw * Q + U * 1)
      + (1 * V + Gb * Cdw)
      + (1 * V + Gb * Cdw)) + 1, ?_, ?_⟩
  · have hn_nn : 0 ≤ n := by positivity
    have h1 : 0 ≤ Cw * Q := mul_nonneg hCw_pos.le hQ_nn
    have h2 : 0 ≤ U * 1 := by positivity
    have h3 : 0 ≤ 1 * V := by positivity
    have h4 : 0 ≤ Gb * Cdw := mul_nonneg hGb_nn hCdw_pos.le
    have : 0 ≤ n * ((Cw * Q + U * 1) + (1 * V + Gb * Cdw) + (1 * V + Gb * Cdw)) := by
      refine mul_nonneg hn_nn ?_; linarith
    linarith
  intro y hy i j
  have hjet2_nn : 0 ≤ DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y :=
    DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet2DiffSum_nonneg _ _ _ _
  have hjet1_le : DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y ≤
      DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y :=
    DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet1DiffSum_le_chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y
  set jet2 : ℝ := DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y with hjet2_def
  have hCw2 : ∀ k : Fin (Module.finrank ℝ E),
      |chartDeTurckVFComp (I := I) g₁ g_bg α k y -
          chartDeTurckVFComp (I := I) g₂ g_bg α k y| ≤ Cw * jet2 := by
    intro k
    refine (hCw y hy k).trans ?_
    exact mul_le_mul_of_nonneg_left hjet1_le hCw_pos.le
  have hG_partial_diff : ∀ k : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α i j) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α i j) y| ≤ 1 * jet2 := by
    intro k
    rw [one_mul]
    refine (DifferentialGeometry.Geometry.Metric.Coordinates.partialDeriv_chartGramOnE_sub_abs_le_chartGramPartialDiffSum (I := I) (M := M)
      g₁ g₂ α y k i j).trans ?_
    exact (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramPartialDiffSum_le_chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y).trans hjet1_le
  have hGram_diff : ∀ a b : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α a b y - DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α a b y| ≤ 1 * jet2 := by
    intro a b
    rw [one_mul, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def]
    refine (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_sub_entry_abs_le_chartGramDiffSum (I := I) (M := M)
      g₁ g₂ α ((extChartAt I α).symm y) a b).trans ?_
    exact (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramDiffSum_le_chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y).trans hjet1_le
  rw [chartLieDeTurckComp_def, chartLieDeTurckComp_def]
  have hgroupC :
      |(∑ k, chartDeTurckVFComp (I := I) g₁ g_bg α k y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α i j) y) -
        (∑ k, chartDeTurckVFComp (I := I) g₂ g_bg α k y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α i j) y)| ≤
        n * ((Cw * Q + U * 1) * jet2) :=
    sum_prod_sub_abs_le
      (A₁ := fun k => chartDeTurckVFComp (I := I) g₁ g_bg α k y)
      (A₂ := fun k => chartDeTurckVFComp (I := I) g₂ g_bg α k y)
      (B₁ := fun k => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α i j) y)
      (B₂ := fun k => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α i j) y)
      hjet2_nn hCw_pos.le hU_nn hCw2 hG_partial_diff
      (fun k => hU y hy k) (fun k => hQ y hy k i j)
  have hgroupD1 :
      |(∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α k j y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α k) y) -
        (∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α k j y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₂ g_bg α k) y)| ≤
        n * ((1 * V + Gb * Cdw) * jet2) :=
    sum_prod_sub_abs_le
      (A₁ := fun k => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α k j y)
      (A₂ := fun k => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α k j y)
      (B₁ := fun k => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α k) y)
      (B₂ := fun k => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₂ g_bg α k) y)
      hjet2_nn (by norm_num) hGb_nn (fun k => hGram_diff k j)
      (fun k => hCdw y hy i k) (fun k => hGb y hy k j) (fun k => hV y hy i k)
  have hgroupD2 :
      |(∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α i k y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₁ g_bg α k) y) -
        (∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α i k y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₂ g_bg α k) y)| ≤
        n * ((1 * V + Gb * Cdw) * jet2) :=
    sum_prod_sub_abs_le
      (A₁ := fun k => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α i k y)
      (A₂ := fun k => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α i k y)
      (B₁ := fun k => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₁ g_bg α k) y)
      (B₂ := fun k => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₂ g_bg α k) y)
      hjet2_nn (by norm_num) hGb_nn (fun k => hGram_diff i k)
      (fun k => hCdw y hy j k) (fun k => hGb y hy i k) (fun k => hV y hy j k)
  have habc :
      |((∑ k, chartDeTurckVFComp (I := I) g₁ g_bg α k y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α i j) y)
          + (∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α k j y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α k) y)
          + (∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α i k y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₁ g_bg α k) y)) -
        ((∑ k, chartDeTurckVFComp (I := I) g₂ g_bg α k y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α i j) y)
          + (∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α k j y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₂ g_bg α k) y)
          + (∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α i k y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₂ g_bg α k) y))| ≤
        (n * ((Cw * Q + U * 1) * jet2)
          + n * ((1 * V + Gb * Cdw) * jet2))
          + n * ((1 * V + Gb * Cdw) * jet2) := by
    rw [show
        (((∑ k, chartDeTurckVFComp (I := I) g₁ g_bg α k y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α i j) y)
          + (∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α k j y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α k) y)
          + (∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α i k y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₁ g_bg α k) y)) -
        ((∑ k, chartDeTurckVFComp (I := I) g₂ g_bg α k y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α i j) y)
          + (∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α k j y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₂ g_bg α k) y)
          + (∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α i k y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₂ g_bg α k) y))) =
        (((∑ k, chartDeTurckVFComp (I := I) g₁ g_bg α k y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α i j) y) -
          (∑ k, chartDeTurckVFComp (I := I) g₂ g_bg α k y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α i j) y))
          + ((∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α k j y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α k) y) -
            (∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α k j y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₂ g_bg α k) y)))
          + ((∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α i k y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₁ g_bg α k) y) -
            (∑ k, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α i k y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₂ g_bg α k) y)) by ring]
    exact (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hgroupC hgroupD1)) hgroupD2)
  refine habc.trans ?_
  rw [show (n * ((Cw * Q + U * 1) * jet2) + n * ((1 * V + Gb * Cdw) * jet2)) +
        n * ((1 * V + Gb * Cdw) * jet2) =
      (n * ((Cw * Q + U * 1) + (1 * V + Gb * Cdw) + (1 * V + Gb * Cdw))) * jet2 by ring]
  refine mul_le_mul_of_nonneg_right ?_ hjet2_nn
  linarith




end DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection

end

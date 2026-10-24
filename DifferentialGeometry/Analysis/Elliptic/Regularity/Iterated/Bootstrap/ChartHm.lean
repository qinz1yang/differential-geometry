import DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.NirenbergInterior.MixedPartials
import DifferentialGeometry.Analysis.Sobolev.Euclidean.SupportAndDomain.IteratedSobolevSupportPromotion

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace IteratedChartHmBootstrap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.IteratedMixedPartials
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem MemWkp.extend_of_ae_zero_outside_compact
    (k : ℕ)
    {Ω Ω' K : Set EuclN}
    (hΩ_open : IsOpen Ω) (hΩ'_open : IsOpen Ω')
    (hΩ'_in_Ω : Ω' ⊆ Ω)
    (hK_compact : IsCompact K) (hK_in_Ω' : K ⊆ Ω')
    {u : EuclN → ℝ}
    (hu_local : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) k 2 u Ω')
    (hu_ae_zero : ∀ᵐ y ∂((volume : Measure EuclN).restrict (Ω \ K)),
      u y = 0) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) k 2 u Ω :=
  DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.extend_of_ae_zero_off_compact
    (d := Module.finrank ℝ E) (k := k) (p := 2) (by norm_num)
    hΩ_open hΩ'_open hK_compact hK_in_Ω' hΩ'_in_Ω hu_ae_zero hu_local

omit [NeZero (Module.finrank ℝ E)] in
private theorem chosenMthMixed_memWkp_of_chartH_at_all_multi_indices
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) :
    ∀ (n_succ : ℕ),
    ∀ (m : ℕ) (dirs : Fin m → Fin (Module.finrank ℝ E)),
      (∀ (idx_all : Fin m → Fin (Module.finrank ℝ E)),
        DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
          (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m idx_all)
          (chartTargetEuclid (I := I) (M := M) α)) →
      (∀ (idx_next : Fin (m + 1) → Fin (Module.finrank ℝ E)),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) (n_succ + 1) 2
          (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
            (m + 1) idx_next)
          (chartTargetEuclid (I := I) (M := M) α)) →
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (n_succ + 2) 2
        (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m dirs)
        (chartTargetEuclid (I := I) (M := M) α) := by
  intro n_succ m dirs h_w1p_m h_memWkp_succ
  refine ⟨h_w1p_m dirs, ?_⟩
  intro i
  have h_snoc_last : (Fin.snoc dirs i : Fin (m + 1) →
      Fin (Module.finrank ℝ E)) (Fin.last m) = i := Fin.snoc_last _ _
  have h_initial_snoc : (Fin.init (Fin.snoc dirs i : Fin (m + 1) →
      Fin (Module.finrank ℝ E)) : Fin m → Fin (Module.finrank ℝ E)) = dirs :=
    Fin.init_snoc _ _
  have h_succ_eq :
      chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h (m + 1)
        (Fin.snoc dirs i) =
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) 2 i
        (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m dirs)
        (chartTargetEuclid (I := I) (M := M) α) := by
    rw [chosenMthMixedPartialChartPushedU_succ, h_snoc_last, h_initial_snoc]
  have h_next := h_memWkp_succ (Fin.snoc dirs i)
  rw [h_succ_eq] at h_next
  exact h_next

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushed_memWkp_m_plus_two_of_mthMixed_chart_H_two
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (m : ℕ)
    (h_intermediate_w1p :
      ∀ (j : ℕ), j ≤ m → ∀ (idx : Fin j → Fin (Module.finrank ℝ E)),
        DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
          (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h j idx)
          (chartTargetEuclid (I := I) (M := M) α))
    (h_top_memWkp_two :
      ∀ (idx : Fin m → Fin (Module.finrank ℝ E)),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) 2 2
          (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m idx)
          (chartTargetEuclid (I := I) (M := M) α)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) (m + 2) 2
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
        (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) := by
  suffices h : ∀ s : ℕ, ∀ (j : ℕ), s + j = m → ∀ (dirs : Fin j → Fin (Module.finrank ℝ E)),
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (s + 2) 2
        (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h j dirs)
        (chartTargetEuclid (I := I) (M := M) α) by
    have h_apply := h m 0 (by omega) (Fin.elim0)
    simpa [chosenMthMixedPartialChartPushedU_zero] using h_apply
  intro s
  induction s with
  | zero =>
      intro j hj dirs
      have hj_eq : j = m := by omega
      subst hj_eq
      exact h_top_memWkp_two dirs
  | succ s ih =>
      intro j hj dirs
      have hj_le_m : j ≤ m := by omega
      have hj_succ_in_m : s + (j + 1) = m := by omega
      have h_w1p : DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
          (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h j dirs)
          (chartTargetEuclid (I := I) (M := M) α) :=
        h_intermediate_w1p j hj_le_m dirs
      have h_next : ∀ (idx : Fin (j + 1) → Fin (Module.finrank ℝ E)),
          DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
            (d := Module.finrank ℝ E) (s + 2) 2
            (chosenMthMixedPartialChartPushedU
              (I := I) (M := M) g α u_h (j + 1) idx)
            (chartTargetEuclid (I := I) (M := M) α) :=
        fun idx => ih (j + 1) hj_succ_in_m idx
      have h_w1p_at_all : ∀ idx_all : Fin j → Fin (Module.finrank ℝ E),
          DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
            (chosenMthMixedPartialChartPushedU
              (I := I) (M := M) g α u_h j idx_all)
            (chartTargetEuclid (I := I) (M := M) α) :=
        h_intermediate_w1p j hj_le_m
      have h_aux := chosenMthMixed_memWkp_of_chartH_at_all_multi_indices
        (I := I) (M := M) g α u_h (s + 1) j dirs h_w1p_at_all h_next
      have h_eq : s + 1 + 2 = s + 1 + 2 := rfl
      exact h_aux

theorem chartPushed_memWkp_two_of_laplacianDomainPow_one
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 1) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 2 2
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
        (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) := by
  have h := (iteratedH2Regularity_one (I := I) (M := M) g hu_h).1
  exact h α

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushed_memWkp_m_plus_two_step
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (m : ℕ)
    (h_chart_H_m_plus_1 :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (m + 1) 2
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
          (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α))
    (h_top_memWkp_two :
      ∀ (idx : Fin m → Fin (Module.finrank ℝ E)),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) 2 2
          (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m idx)
          (chartTargetEuclid (I := I) (M := M) α)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) (m + 2) 2
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
        (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) := by
  have h_intermediate_w1p : ∀ (j : ℕ), j ≤ m →
      ∀ (idx : Fin j → Fin (Module.finrank ℝ E)),
        DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
          (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h j idx)
          (chartTargetEuclid (I := I) (M := M) α) := by
    intro j hj idx
    have h_parent_j_plus_1 :
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) (j + 1) 2
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
            (I := I) (M := M) (chartAtlasPOU I M) α
            ((H1ComplToLp (I := I) (M := M) g u_h :
              Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α) := by
      have h_le : j + 1 ≤ m + 1 := by omega
      exact h_chart_H_m_plus_1.le_of_le h_le
    exact chosenMthMixedPartialChartPushedU_memW1p_two
      (I := I) (M := M) g α u_h j h_parent_j_plus_1 idx
  exact chartPushed_memWkp_m_plus_two_of_mthMixed_chart_H_two
    (I := I) (M := M) g α u_h m h_intermediate_w1p h_top_memWkp_two

omit [NeZero (Module.finrank ℝ E)] in
theorem memWkpChart_m_plus_two_of_chartPushed_memWkp_m_plus_two
    (g : SmoothRiemannianMetric I M)
    (u_h : H1Compl (I := I) (M := M) g) (m : ℕ)
    (h_chart_pushed_memWkp :
      ∀ α : M,
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) (m + 2) 2
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
            (I := I) (M := M) (chartAtlasPOU I M) α
            ((H1ComplToLp (I := I) (M := M) g u_h :
              Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α)) :
    DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
      (I := I) (M := M) (m + 2) 2
      ((H1ComplToLp (I := I) (M := M) g u_h :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) := by
  intro α
  exact h_chart_pushed_memWkp α

end IteratedChartHmBootstrap
end Laplacian
end Analysis
end DifferentialGeometry

end

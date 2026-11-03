module

public import DifferentialGeometry.Analysis.Elliptic.Regularity.ChartPushed.MemWkpFour
public import DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.Bootstrap.ChartHmJump
public import DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Powers.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology Function
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.IteratedChartHmJump
open DifferentialGeometry.Analysis.Laplacian.ChartPushedMemWkpFour

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

theorem memWkpChart_two_k_of_laplacianDomainPow
    (g : SmoothRiemannianMetric I M) :
    ∀ (k : ℕ) {u_h : H1Compl (I := I) (M := M) g},
      u_h ∈ laplacianDomainPow (I := I) (M := M) g k →
      DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
        (I := I) (M := M) (2 * k) 2
        ((H1ComplToLp (I := I) (M := M) g u_h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) := by
  intro k
  induction k with
  | zero =>
      intro u_h _hu_h
      have h_eq : (2 : ℕ) * 0 = 0 := by norm_num
      rw [h_eq]
      exact iteratedH2Regularity_zero (I := I) (M := M) g u_h
  | succ k ih =>
      intro u_h hu_h
      match k, hu_h with
      | 0, hu_h =>
          have h_eq : (2 : ℕ) * 1 = 2 := by norm_num
          rw [h_eq]
          exact (iteratedH2Regularity_one (I := I) (M := M) g hu_h).1
      | 1, hu_h =>
          have h_eq : (2 : ℕ) * 2 = 4 := by norm_num
          rw [h_eq]
          intro α
          exact chartPushed_memWkp_four_two_of_laplacianDomainPow_two
            (I := I) (M := M) g α hu_h
      | k' + 2, hu_h =>
          set kk : ℕ := k' + 2 with hkk_def
          have hkk_ge_2 : 2 ≤ kk := by omega
          have hu_h_kk : u_h ∈ laplacianDomainPow (I := I) (M := M) g kk :=
            laplacianDomainPow_le_of_le (I := I) (M := M) g
              (Nat.le_succ kk) hu_h
          have hu_h_2 : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2 :=
            laplacianDomainPow_le_of_le (I := I) (M := M) g hkk_ge_2 hu_h_kk
          have h_u_kk : DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
              (I := I) (M := M) (2 * kk) 2
              ((H1ComplToLp (I := I) (M := M) g u_h :
                Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) :=
            ih hu_h_kk
          have hkk_pos : 1 ≤ kk := by omega
          obtain ⟨v_h, hv_h_kk, hv_h_eq⟩ :=
            laplacianDomainPow_succ_exists_resolvent_preimage (I := I) (M := M) g
              (k := kk) hkk_pos hu_h
          have h_v_kk : DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
              (I := I) (M := M) (2 * kk) 2
              ((H1ComplToLp (I := I) (M := M) g v_h :
                Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) :=
            ih hv_h_kk
          have h_preimage_2kk : DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
              (I := I) (M := M) (2 * kk) 2
              ((laplacianDomain.preimage (I := I) (M := M) g
                  ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
                    (I := I) (M := M) g kk hu_h⟩ :
                Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) := by
            rw [show (laplacianDomain.preimage (I := I) (M := M) g
                  ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
                    (I := I) (M := M) g kk hu_h⟩) =
                H1ComplToLp (I := I) (M := M) g v_h from hv_h_eq.symm]
            exact h_v_kk
          have h_2kk_pos : 1 ≤ 2 * kk := by omega
          set m₁ : ℕ := 2 * kk - 1 with hm₁_def
          have hm₁_succ_eq : m₁ + 1 = 2 * kk := by omega
          have hm₁_succ_succ_eq : m₁ + 2 = 2 * kk + 1 := by omega
          have h_chart_H_m1_plus_1_u :
              DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
                (I := I) (M := M) (m₁ + 1) 2
                ((H1ComplToLp (I := I) (M := M) g u_h :
                  Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) := by
            rw [hm₁_succ_eq]; exact h_u_kk
          have h_chart_H_m1_RHS :
              DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
                (I := I) (M := M) m₁ 2
                ((laplacianDomain.preimage (I := I) (M := M) g
                    ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
                      (I := I) (M := M) g 1 hu_h_2⟩ :
                  Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) := by
            have h_eq_preimage :
                (laplacianDomain.preimage (I := I) (M := M) g
                    ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
                      (I := I) (M := M) g 1 hu_h_2⟩ :
                  Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =
                (laplacianDomain.preimage (I := I) (M := M) g
                    ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
                      (I := I) (M := M) g kk hu_h⟩ :
                  Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) := by
              congr 1
            rw [h_eq_preimage]
            exact DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart.le_of_le
              (by omega : m₁ ≤ 2 * kk) h_preimage_2kk
          have h_succ_jump_1 :
              ∀ α : M, DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
                (d := Module.finrank ℝ E) (m₁ + 2) 2
                (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
                  (I := I) (M := M) (chartAtlasPOU I M) α
                  ((H1ComplToLp (I := I) (M := M) g u_h :
                    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
                (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
                  (I := I) (M := M) α) := by
            intro α
            exact chartPushed_memWkp_succ_jump (I := I) (M := M) g α m₁ hu_h_2
              h_chart_H_m1_plus_1_u h_chart_H_m1_RHS
          have h_chart_H_2kk_plus_1_u :
              DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
                (I := I) (M := M) (2 * kk + 1) 2
                ((H1ComplToLp (I := I) (M := M) g u_h :
                  Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) := by
            intro α
            have := h_succ_jump_1 α
            rw [hm₁_succ_succ_eq] at this
            exact this
          set m₂ : ℕ := 2 * kk with hm₂_def
          have hm₂_succ_eq : m₂ + 1 = 2 * kk + 1 := rfl
          have hm₂_succ_succ_eq : m₂ + 2 = 2 * (kk + 1) := by ring
          have h_chart_H_m2_plus_1_u :
              DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
                (I := I) (M := M) (m₂ + 1) 2
                ((H1ComplToLp (I := I) (M := M) g u_h :
                  Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) := by
            rw [hm₂_succ_eq]; exact h_chart_H_2kk_plus_1_u
          have h_chart_H_m2_RHS :
              DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
                (I := I) (M := M) m₂ 2
                ((laplacianDomain.preimage (I := I) (M := M) g
                    ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
                      (I := I) (M := M) g 1 hu_h_2⟩ :
                  Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) := by
            have h_eq_preimage :
                (laplacianDomain.preimage (I := I) (M := M) g
                    ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
                      (I := I) (M := M) g 1 hu_h_2⟩ :
                  Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =
                (laplacianDomain.preimage (I := I) (M := M) g
                    ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
                      (I := I) (M := M) g kk hu_h⟩ :
                  Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) := by
              congr 1
            rw [h_eq_preimage, hm₂_def]
            exact h_preimage_2kk
          have h_succ_jump_2 :
              ∀ α : M, DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
                (d := Module.finrank ℝ E) (m₂ + 2) 2
                (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
                  (I := I) (M := M) (chartAtlasPOU I M) α
                  ((H1ComplToLp (I := I) (M := M) g u_h :
                    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
                (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
                  (I := I) (M := M) α) := by
            intro α
            exact chartPushed_memWkp_succ_jump (I := I) (M := M) g α m₂ hu_h_2
              h_chart_H_m2_plus_1_u h_chart_H_m2_RHS
          intro α
          have := h_succ_jump_2 α
          rw [hm₂_succ_succ_eq] at this
          change DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
              (d := Module.finrank ℝ E) (2 * (k' + 2 + 1)) 2 _ _
          have h_arith : 2 * (kk + 1) = 2 * (k' + 2 + 1) := by
            rw [hkk_def]
          rw [← h_arith]
          exact this

theorem chartPushed_memWkp_two_k_of_laplacianDomainPow
    (g : SmoothRiemannianMetric I M) (α : M) (k : ℕ)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g k) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) (2 * k) 2
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
        (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) :=
  memWkpChart_two_k_of_laplacianDomainPow (I := I) (M := M) g k hu_h α

theorem laplacianDomainPow_memWkpChart_two_k
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g k) :
    DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
      (I := I) (M := M) (2 * k) 2
      ((H1ComplToLp (I := I) (M := M) g u_h :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) ∧
    DifferentialGeometry.Analysis.Sobolev.Chart.wkpNormChart
      (I := I) (M := M) (2 * k) 2
      ((H1ComplToLp (I := I) (M := M) g u_h :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) < ⊤ := by
  have h_mem := memWkpChart_two_k_of_laplacianDomainPow
    (I := I) (M := M) g k hu_h
  refine ⟨h_mem, ?_⟩
  exact DifferentialGeometry.Analysis.Sobolev.Chart.wkpNormChart_lt_top_of_memWkpChart
    (I := I) (M := M) (k := 2 * k) (p := 2) (by norm_num) h_mem

theorem memWkpChart_preimage_of_laplacianDomainPow_succ
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g (k + 1)) :
    MemWkpChart (I := I) (M := M) (2 * k) 2
      ((laplacianDomain.preimage (I := I) (M := M) g
          ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g k hu_h⟩ :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) := by
  by_cases hk : k = 0
  · subst k
    simpa only [Nat.mul_zero] using memWkpChart_zero_of_lp (I := I) (M := M) g
      (laplacianDomain.preimage (I := I) (M := M) g
        ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
          (I := I) (M := M) g 0 hu_h⟩)
  · obtain ⟨v_h, hv_mem, hv_eq⟩ :=
      laplacianDomainPow_succ_exists_resolvent_preimage
        (I := I) (M := M) g (Nat.one_le_iff_ne_zero.mpr hk) hu_h
    rw [← hv_eq]
    exact memWkpChart_two_k_of_laplacianDomainPow (I := I) (M := M) g k hv_mem

end Laplacian
end Analysis
end DifferentialGeometry

end

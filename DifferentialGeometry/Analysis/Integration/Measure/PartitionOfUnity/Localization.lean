module

public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Basic.ENNReal.BigOperators

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Measure

theorem lintegral_eq_of_partitionOfUnity_eqOn_support
    {X i : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    (rho : PartitionOfUnity i X Set.univ)
    (mu_i : i → Measure X) (nu : Measure X) (F : X → ℝ≥0∞)
    (hF : Measurable F) (s : Finset i)
    (hs : ∀ j, j ∉ s → ∀ x : X, rho j x = 0)
    (h : ∀ j, ∫⁻ x, ENNReal.ofReal (rho j x) * F x ∂(mu_i j) =
      ∫⁻ x, ENNReal.ofReal (rho j x) * F x ∂nu) :
    ∫⁻ x, F x ∂(Measure.sum (fun j =>
      (mu_i j).withDensity (fun x => ENNReal.ofReal (rho j x)))) =
      ∫⁻ x, F x ∂nu := by
  classical
  have hweight_meas : ∀ j, Measurable (fun x : X => ENNReal.ofReal (rho j x)) :=
    fun j => ENNReal.measurable_ofReal.comp (rho j).continuous.measurable
  rw [lintegral_sum_measure]
  have hterm : ∀ j, ∫⁻ x, F x ∂((mu_i j).withDensity
      (fun x => ENNReal.ofReal (rho j x))) =
      ∫⁻ x, ENNReal.ofReal (rho j x) * F x ∂(mu_i j) := by
    intro j
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ (mu_i j)
      (hweight_meas j).aemeasurable]
    · rfl
    · exact Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  simp_rw [hterm]
  have hzero_mu : ∀ j, j ∉ s →
      ∫⁻ x, ENNReal.ofReal (rho j x) * F x ∂(mu_i j) = 0 := by
    intro j hj
    have hzero : (fun x : X => ENNReal.ofReal (rho j x) * F x) = 0 := by
      funext x
      rw [hs j hj x, ENNReal.ofReal_zero, zero_mul]
      rfl
    calc
      ∫⁻ x, ENNReal.ofReal (rho j x) * F x ∂(mu_i j)
          = ∫⁻ x, (0 : ℝ≥0∞) ∂(mu_i j) := by
            refine lintegral_congr (fun x => ?_)
            exact congrFun hzero x
      _ = 0 := lintegral_zero
  have hzero_nu : ∀ j, j ∉ s →
      ∫⁻ x, ENNReal.ofReal (rho j x) * F x ∂nu = 0 := by
    intro j hj
    have hzero : (fun x : X => ENNReal.ofReal (rho j x) * F x) = 0 := by
      funext x
      rw [hs j hj x, ENNReal.ofReal_zero, zero_mul]
      rfl
    calc
      ∫⁻ x, ENNReal.ofReal (rho j x) * F x ∂nu
          = ∫⁻ x, (0 : ℝ≥0∞) ∂nu := by
            refine lintegral_congr (fun x => ?_)
            exact congrFun hzero x
      _ = 0 := lintegral_zero
  calc
    ∑' j, ∫⁻ x, ENNReal.ofReal (rho j x) * F x ∂(mu_i j)
        = ∑ j ∈ s, ∫⁻ x, ENNReal.ofReal (rho j x) * F x ∂(mu_i j) := by
          rw [tsum_eq_sum]
          exact hzero_mu
    _ = ∑ j ∈ s, ∫⁻ x, ENNReal.ofReal (rho j x) * F x ∂nu :=
          Finset.sum_congr rfl (fun j _ => h j)
    _ = ∫⁻ x, ∑ j ∈ s, ENNReal.ofReal (rho j x) * F x ∂nu := by
          rw [lintegral_finsetSum s]
          intro j _
          exact (hweight_meas j).mul hF
    _ = ∫⁻ x, F x ∂nu := by
          refine lintegral_congr (fun x => ?_)
          rw [← Finset.sum_mul,
            ← ENNReal.ofReal_sum_of_nonneg (fun j _ => rho.nonneg j x)]
          have hsupp_sub : Function.support (fun j : i => rho j x) ⊆ s := by
            intro j hj
            by_contra hjnot
            have hjne : rho j x ≠ 0 := by
              simpa [Function.mem_support] using hj
            exact hjne (hs j hjnot x)
          have hsum : ∑ j ∈ s, rho j x = 1 := by
            rw [← finsum_eq_sum_of_support_subset _ hsupp_sub]
            exact rho.sum_eq_one (Set.mem_univ x)
          rw [hsum, _root_.ENNReal.ofReal_one, one_mul]

end Measure
end Analysis
end DifferentialGeometry

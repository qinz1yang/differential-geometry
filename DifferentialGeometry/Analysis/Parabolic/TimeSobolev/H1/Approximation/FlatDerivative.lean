module

public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.L2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import DifferentialGeometry.Analysis.Integration.Lp.SmoothCompactSupport

@[expose] public section

open Set MeasureTheory Metric
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

noncomputable section

variable {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

omit [FiniteDimensional ℝ X] in
theorem exists_flat_deriv {T : ℝ} (hT : 0 < T) (v : timeL2 X T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℝ → X) (d : timeL2 X T),
      ContDiff ℝ (⊤ : ℕ∞) q ∧ Function.support q ⊆ Ioo 0 T ∧
        d =ᵐ[timeMeasure T] q ∧ dist d v < ε := by
  have hμU : timeMeasure T (Set.Ioo 0 T)ᶜ = 0 := by
    rw [timeMeasure, Measure.restrict_apply' measurableSet_Icc]
    have hset : (Set.Ioo 0 T)ᶜ ∩ Set.Icc 0 T = ({0, T} : Set ℝ) := by
      ext x
      simp only [mem_inter_iff, mem_compl_iff, mem_Ioo, mem_Icc, mem_insert_iff,
        mem_singleton_iff, not_and_or, not_lt]
      constructor
      · rintro ⟨hxnot, hx0, hxT⟩
        rcases hxnot with hxle | hTle
        · left
          linarith
        · right
          linarith
      · rintro (hx0 | hxT)
        · rw [hx0]
          exact ⟨Or.inl (le_refl 0), le_refl 0, hT.le⟩
        · rw [hxT]
          exact ⟨Or.inr (le_refl T), hT.le, le_refl T⟩
    rw [hset]
    rw [show ({0, T} : Set ℝ) = {0} ∪ {T} by
      ext x
      simp only [mem_insert_iff, mem_singleton_iff, mem_union]]
    exact measure_union_null Real.volume_singleton Real.volume_singleton
  obtain ⟨q, hq, _, hqts, d, hdq, hdist⟩ :=
    DifferentialGeometry.Analysis.exists_contDiff_hasCompactSupport_dist_lt
      isOpen_Ioo hμU v hε
  exact ⟨q, d, hq, fun x hx => hqts (subset_tsupport q hx), hdq, hdist⟩

end

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

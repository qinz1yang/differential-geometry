module

public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Basic

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

theorem ae_contDiff_two_of_timeH1_of_sobolev_lift
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (J : F →L[ℝ] E) (f₀ : E) (R : ℝ → E →L[ℝ] G) (S : ℝ → F →L[ℝ] G)
    (hRS : ∀ x, (R x).comp J = S x)
    {T : ℝ} (u : timeH1 E T) (v : ℝ → F)
    (hlink : ∀ᵐ t ∂timeMeasure T, J (v t) = f₀ + u.toFun t)
    (hreg : ∀ᵐ t ∂timeMeasure T, ContDiff ℝ 2 (fun x => S x (v t))) :
    ∀ᵐ t ∂timeMeasure T,
      ContDiff ℝ 2 (fun x => R x (f₀ + u.toFun t)) ∧
      ∀ x, HasDerivAt (fun s => R x (f₀ + u.toFun s)) (R x (u.deriv t)) t := by
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo (0 : ℝ) T := by
    unfold timeMeasure
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hlink, hreg, u.ae_hasDerivWithinAt_toFun, hmem]
    with t ht hr hdt hmem
  have hxv (x : ℝ) : R x (f₀ + u.toFun t) = S x (v t) := by
    rw [← ht]
    simpa only [ContinuousLinearMap.comp_apply] using
      congrArg (fun L : F →L[ℝ] G => L (v t)) (hRS x)
  constructor
  · have heq : (fun x => R x (f₀ + u.toFun t)) = (fun x => S x (v t)) := by
      funext x
      exact hxv x
    rw [heq]
    exact hr
  · intro x
    have hbase : HasDerivAt (fun s => f₀ + u.toFun s) (u.deriv t) t :=
      (hdt.hasDerivAt (Icc_mem_nhds hmem.1 hmem.2)).const_add f₀
    exact (R x).hasFDerivAt.comp_hasDerivAt t hbase

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

end

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Estimates

open _root_.Bundle Set
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D : Analysis.TimeInterval.RealTimeInterval}

theorem abs_metric_inner_time_sub_le_of_ricci_bound
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b C : ℝ} (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (x : M) (v : TangentSpace I x)
    (hRic : ∀ q ∈ Ioo a b, ‖S.ricciAt q x (vec2 v v)‖ ≤ C)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    |(S.metric t).inner x v v - (S.metric s).inner x v v| ≤
      (2 * C) * |t - s| := by
  let f : ℝ → ℝ := fun q => (S.metric q).inner x v v
  have hcont : ContinuousOn f D.carrier := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hS.smoothMetric.metricTensor_cont.eval_continuous
      (P := {q : ℝ // q ∈ D.carrier}) (τ := Subtype.val) (b := fun _ => x)
      continuous_subtype_val (fun q => q.2) continuous_const
      (v := fun i _ => vec2 v v i) (fun _ => continuous_const)
  have hderiv (q : ℝ) (hq : q ∈ Ioo a b) :
      HasDerivAt f ((-2 : ℝ) * S.ricciAt q x (vec2 v v)) q :=
    DifferentialGeometry.RicciFlow.metricDerivAt (I := I) S hS ⟨q, hreg hq⟩ x v v
  have hdiff : DifferentiableOn ℝ f (interior (Icc a b)) := by
    intro q hq
    have hq' : q ∈ Ioo a b := by simpa only [interior_Icc] using hq
    exact (hderiv q hq').differentiableAt.differentiableWithinAt
  have hbound (q : ℝ) (hq : q ∈ interior (Icc a b)) : |deriv f q| ≤ 2 * C := by
    have hq' : q ∈ Ioo a b := by simpa only [interior_Icc] using hq
    rw [(hderiv q hq').deriv, ← Real.norm_eq_abs, norm_mul]
    norm_num only [norm_neg, Real.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (hRic q hq') (by norm_num)
  have hordered (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b)
      (hst : s ≤ t) : |f t - f s| ≤ (2 * C) * |t - s| := by
    have hupper := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
      (hcont.mono hslab) hdiff (fun q hq => (abs_le.mp (hbound q hq)).2) s hs t ht hst
    have hlower := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
      (hcont.mono hslab) hdiff (fun q hq => (abs_le.mp (hbound q hq)).1) s hs t ht hst
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact abs_le.mpr ⟨by linarith, hupper⟩
  rcases le_total s t with hst | hts
  · exact hordered s hs t ht hst
  · simpa only [abs_sub_comm] using hordered t ht s hs hts

end DifferentialGeometry.RicciFlow.Estimates

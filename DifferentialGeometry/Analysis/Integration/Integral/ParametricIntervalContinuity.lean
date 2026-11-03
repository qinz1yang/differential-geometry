module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace intervalIntegral

variable {X F : Type*} [TopologicalSpace X] [FirstCountableTopology X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem continuousOn_integral_of_continuousOn_prod
    {f : X × ℝ → F} {V : Set X} {a b : ℝ}
    (hV : IsOpen V) (hf : ContinuousOn f (V ×ˢ [[a, b]])) :
    ContinuousOn (fun x => ∫ s in a..b, f (x, s)) V := by
  intro x hx
  have hcenter : ContinuousOn (fun s => f (x, s)) [[a, b]] :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs => ⟨hx, hs⟩)
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hcenter
  obtain ⟨W, hW, hnear⟩ := isCompact_uIcc.mem_uniformity_of_prod
    (f := fun x s => f (x, s)) hf hx (Metric.dist_mem_uniformity (by norm_num : (0 : ℝ) < 1))
  have hWnhds : W ∈ 𝓝 x := by simpa only [hV.nhdsWithin_eq hx] using hW
  have hcont : ContinuousAt (fun x => ∫ s in a..b, f (x, s)) x := by
    refine continuousAt_of_dominated_interval (bound := fun _ => C + 1)
      ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hV.mem_nhds hx] with y hy
      have hs : ContinuousOn (fun s => f (y, s)) (Ι a b) :=
        hf.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun s hs => ⟨hy, uIoc_subset_uIcc hs⟩)
      exact hs.aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [hWnhds] with y hy
      apply ae_of_all
      intro t ht
      have hh := hnear y hy t (uIoc_subset_uIcc ht)
      have hc := hC t (uIoc_subset_uIcc ht)
      have hn : ‖f (y, t)‖ ≤ ‖f (y, t) - f (x, t)‖ + ‖f (x, t)‖ := norm_le_norm_sub_add _ _
      change dist (f (y, t)) (f (x, t)) < 1 at hh
      rw [dist_eq_norm] at hh
      linarith
    · refine ae_of_all _ (fun s hs => ?_)
      have hp : ContinuousOn (fun y => f (y, s)) V :=
        hf.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun y hy => ⟨hy, uIoc_subset_uIcc hs⟩)
      exact (hp x hx).continuousAt (hV.mem_nhds hx)
  exact hcont.continuousWithinAt

theorem continuousWithinAt_of_continuousOn_Iic_prod
    {F : ℝ → ℝ → ℝ} {T a b : ℝ}
    (hF : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (Set.Iic T ×ˢ [[a, b]])) :
    ContinuousWithinAt (fun R => ∫ s in a..b, F R s) (Set.Iic T) T := by
  let K : Set (ℝ × ℝ) := Set.Icc (T - 1) T ×ˢ [[a, b]]
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_uIcc
  have hKsub : K ⊆ Set.Iic T ×ˢ [[a, b]] := by
    rintro ⟨R, s⟩ ⟨hR, hs⟩
    exact ⟨hR.2, hs⟩
  have hFK : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) K := hF.mono hKsub
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hFK
  let C₀ : ℝ := max C 0
  have hnb : Set.Icc (T - 1) T ∈ 𝓝[Set.Iic T] T := by
    refine mem_of_superset
      (Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : T - 1 < T)))
        self_mem_nhdsWithin) ?_
    intro R hR
    exact ⟨le_of_lt hR.1, hR.2⟩
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (s := Set.Iic T) (x₀ := T) (a := a) (b := b)
    (bound := fun _ => C₀) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hnb] with R hR
    have hcontOn : ContinuousOn (fun s : ℝ => F R s) (Ι a b) :=
      ContinuousOn.comp' (g := fun q : ℝ × ℝ => F q.1 q.2)
        (f := fun s : ℝ => (R, s)) (s := Ι a b) (t := K) hFK
        (continuous_const.prodMk continuous_id).continuousOn
        (fun s hs => ⟨hR, uIoc_subset_uIcc hs⟩)
    exact hcontOn.aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [hnb] with R hR
    exact ae_of_all _ (fun s hs =>
      (hC (R, s) ⟨hR, uIoc_subset_uIcc hs⟩).trans (le_max_left C 0))
  · refine ae_of_all _ (fun s hs => ?_)
    exact ContinuousWithinAt.comp
      (g := fun q : ℝ × ℝ => F q.1 q.2)
      (f := fun R : ℝ => (R, s))
      (s := Set.Iic T) (t := Set.Iic T ×ˢ [[a, b]]) (x := T)
      (hF.continuousWithinAt ⟨show T ≤ T from le_rfl, uIoc_subset_uIcc hs⟩)
      (continuous_id.prodMk continuous_const).continuousWithinAt
      (fun R hR => ⟨hR, uIoc_subset_uIcc hs⟩)

end intervalIntegral

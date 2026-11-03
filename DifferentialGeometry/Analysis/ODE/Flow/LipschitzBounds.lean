module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.DenselyOrdered
public import DifferentialGeometry.Topology.MetricSpace.Lipschitz

@[expose] public section

open Set Filter
open scoped Topology NNReal

namespace DifferentialGeometry.Analysis

theorem exists_lipschitzOnWith_of_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E → E} {x₀ : E} {T r₀ : ℝ} (hT : 0 < T) (hr₀ : 0 < r₀)
    (hcont : ContinuousOn (Function.uncurry f)
      (Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall x₀ r₀))
    (hdiff : DifferentiableOn ℝ (Function.uncurry f)
      (Set.Ioo (0 : ℝ) T ×ˢ Metric.ball x₀ r₀))
    (hderiv : ContinuousOn (fun p : ℝ × E => fderiv ℝ (f p.1) p.2)
      (Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall x₀ r₀)) :
    ∃ L K r : ℝ, 0 < L ∧ 0 ≤ K ∧ 0 < r ∧ r ≤ r₀ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) L,
        LipschitzOnWith (Real.toNNReal K) (f t) (Metric.ball x₀ r) := by
  classical
  let L : ℝ := T / 2
  let r : ℝ := r₀ / 2
  have hLpos : 0 < L := by dsimp [L]; positivity
  have hLlt : L < T := by dsimp [L]; linarith
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hrle : r ≤ r₀ := by dsimp [r]; linarith
  let box : Set (ℝ × E) := Set.Icc (0 : ℝ) L ×ˢ Metric.closedBall x₀ r
  have hbox : IsCompact box := isCompact_Icc.prod (isCompact_closedBall x₀ r)
  have hbox_sub : box ⊆ Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall x₀ r₀ := fun p hp =>
    ⟨⟨hp.1.1, le_trans hp.1.2 hLlt.le⟩, _root_.Metric.closedBall_subset_closedBall hrle hp.2⟩
  have hderivBox : ContinuousOn (fun p : ℝ × E => fderiv ℝ (f p.1) p.2) box :=
    hderiv.mono hbox_sub
  obtain ⟨C₀, hC₀⟩ := hbox.exists_bound_of_continuousOn hderivBox
  let K : ℝ := max C₀ 0
  have hKnonneg : 0 ≤ K := le_max_right _ _
  have hbound : ∀ p ∈ box, ‖fderiv ℝ (f p.1) p.2‖ ≤ K := fun p hp =>
    (hC₀ p hp).trans (le_max_left _ _)
  have hopen : IsOpen (Set.Ioo (0 : ℝ) T ×ˢ Metric.ball x₀ r₀) :=
    isOpen_Ioo.prod Metric.isOpen_ball
  have hLipPos : ∀ s ∈ Set.Ioc (0 : ℝ) L,
      LipschitzOnWith (Real.toNNReal K) (f s) (Metric.ball x₀ r) := by
    intro s hs
    have hsT : s ∈ Set.Ioo (0 : ℝ) T := ⟨hs.1, lt_of_le_of_lt hs.2 hLlt⟩
    have hsIcc : s ∈ Set.Icc (0 : ℝ) L := ⟨hs.1.le, hs.2⟩
    refine (convex_ball x₀ r).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (fun y hy => ?_)
      (fun y hy => ?_)
    · have hy' : y ∈ Metric.ball x₀ r₀ := _root_.Metric.ball_subset_ball hrle hy
      have hd : DifferentiableAt ℝ (Function.uncurry f) (s, y) :=
        hdiff.differentiableAt (hopen.mem_nhds ⟨hsT, hy'⟩)
      exact hd.comp y ((differentiableAt_const s).prodMk differentiableAt_id)
    · have hyc : y ∈ Metric.closedBall x₀ r := Metric.ball_subset_closedBall hy
      have hnorm : ‖fderiv ℝ (f s) y‖ ≤ K := hbound (s, y) ⟨hsIcc, hyc⟩
      rw [Real.le_toNNReal_iff_coe_le hKnonneg]
      exact hnorm
  have hEvL : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s < L :=
    (eventually_lt_nhds hLpos).filter_mono nhdsWithin_le_nhds
  have hconv0 : ∀ z ∈ Metric.ball x₀ r,
      Tendsto (fun s : ℝ => f s z) (𝓝[>] (0 : ℝ)) (nhds (f 0 z)) := by
    intro z hz
    have hz' : z ∈ Metric.closedBall x₀ r₀ :=
      Metric.ball_subset_closedBall (_root_.Metric.ball_subset_ball hrle hz)
    have hcontAt : ContinuousWithinAt (Function.uncurry f)
        (Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall x₀ r₀) (0, z) :=
      hcont.continuousWithinAt ⟨⟨le_rfl, hT.le⟩, hz'⟩
    have hpath : Tendsto (fun s : ℝ => (s, z)) (𝓝[>] (0 : ℝ))
        (nhdsWithin (0, z) (Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall x₀ r₀)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · exact (continuousAt_id.prodMk continuousAt_const).tendsto.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, hEvL] with s hs hsL
        exact ⟨⟨hs.le, le_trans hsL.le hLlt.le⟩, hz'⟩
    have h := hcontAt.tendsto.comp hpath
    change Tendsto (fun s : ℝ => f s z) (𝓝[>] (0 : ℝ)) (nhds (f 0 z)) at h
    exact h
  have hLip : ∀ t ∈ Set.Icc (0 : ℝ) L,
      LipschitzOnWith (Real.toNNReal K) (f t) (Metric.ball x₀ r) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0
      refine LipschitzOnWith.of_tendsto (g := f) (g₀ := f 0)
        (K := Real.toNNReal K) (S := Metric.ball x₀ r) (l := 𝓝[>] (0 : ℝ)) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, hEvL] with s hs hsL
        exact hLipPos s ⟨hs, hsL.le⟩
      · exact hconv0
    · exact hLipPos t ⟨h0, ht.2⟩
  exact ⟨L, K, r, hLpos, hKnonneg, hrpos, hrle, hLip⟩

theorem exists_lipschitzOnWith_of_hasFDerivWithin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E → E} {Df : ℝ → E → (E →L[ℝ] E)} {x₀ : E} {T r₀ : ℝ}
    (hT : 0 < T) (hr₀ : 0 < r₀)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ y ∈ Metric.closedBall x₀ r₀,
      HasFDerivWithinAt (f t) (Df t y) (Metric.closedBall x₀ r₀) y)
    (hcont : ContinuousOn (Function.uncurry Df)
      (Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall x₀ r₀)) :
    ∃ L K r : ℝ, 0 < L ∧ 0 ≤ K ∧ 0 < r ∧ r ≤ r₀ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) L,
        LipschitzOnWith (Real.toNNReal K) (f t) (Metric.ball x₀ r) := by
  classical
  let L : ℝ := T / 2
  let r : ℝ := r₀ / 2
  have hLpos : 0 < L := by dsimp [L]; positivity
  have hLlt : L < T := by dsimp [L]; linarith
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hrle : r ≤ r₀ := by dsimp [r]; linarith
  let box : Set (ℝ × E) := Set.Icc (0 : ℝ) L ×ˢ Metric.closedBall x₀ r
  have hbox : IsCompact box := isCompact_Icc.prod (isCompact_closedBall x₀ r)
  have hbox_sub : box ⊆ Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall x₀ r₀ := fun p hp =>
    ⟨⟨hp.1.1, le_trans hp.1.2 hLlt.le⟩, _root_.Metric.closedBall_subset_closedBall hrle hp.2⟩
  obtain ⟨C₀, hC₀⟩ := hbox.exists_bound_of_continuousOn (hcont.mono hbox_sub)
  let K : ℝ := max C₀ 0
  have hKnonneg : 0 ≤ K := le_max_right _ _
  have hbound : ∀ p ∈ box, ‖Function.uncurry Df p‖ ≤ K := fun p hp =>
    (hC₀ p hp).trans (le_max_left _ _)
  refine ⟨L, K, r, hLpos, hKnonneg, hrpos, hrle, ?_⟩
  intro t ht
  have hderOpen : ∀ y ∈ Metric.ball x₀ r,
      HasFDerivWithinAt (f t) (Df t y) (Metric.ball x₀ r) y := by
    intro y hy
    have hyc : y ∈ Metric.closedBall x₀ r₀ :=
      Metric.ball_subset_closedBall (_root_.Metric.ball_subset_ball hrle hy)
    have htT : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1, le_trans ht.2 hLlt.le⟩
    have hsub : Metric.ball x₀ r ⊆ Metric.closedBall x₀ r₀ := fun z hz =>
      Metric.mem_closedBall.mpr (le_of_lt (Metric.mem_ball.mp (_root_.Metric.ball_subset_ball hrle hz)))
    exact (hderiv t htT y hyc).mono hsub
  have hboundOpen : ∀ y ∈ Metric.ball x₀ r, ‖Df t y‖₊ ≤ Real.toNNReal K := by
    intro y hy
    have hyc : y ∈ Metric.closedBall x₀ r := Metric.ball_subset_closedBall hy
    have hnorm : ‖Df t y‖ ≤ K := hbound (t, y) ⟨ht, hyc⟩
    rw [Real.le_toNNReal_iff_coe_le hKnonneg]
    exact hnorm
  exact (convex_ball x₀ r).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le hderOpen hboundOpen

end DifferentialGeometry.Analysis

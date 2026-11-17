module

public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Order.Filter.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis.Order

theorem tendsto_antitoneOn_mul_atTop {V : ℝ → ℝ≥0∞}
    (hV : AntitoneOn V (Ioi 0)) {tau : ℕ → ℝ}
    (htau : ∀ i, 0 < tau i) (hescape : Tendsto tau atTop atTop)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun i => V (tau i * a)) atTop (𝓝 (⨅ t : Ioi (0 : ℝ), V t)) := by
  have hm : Antitone (fun t : Ioi (0 : ℝ) => V t) :=
    fun x y hxy => hV x.property y.property hxy
  have hesc : Tendsto (fun i => (⟨tau i * a, mul_pos (htau i) ha⟩ : Ioi (0 : ℝ)))
      atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [(hescape.atTop_mul_const ha).eventually_ge_atTop (b : ℝ)] with i hi
    exact hi
  exact (tendsto_atTop_iInf hm).comp hesc

theorem seedWin_dilate_of_ratio {nr : ℝ → ℝ} (hanti : AntitoneOn nr (Ici 0))
    {t r : ℕ → ℝ} (htime : ∀ n, 2 * r n ^ 2 < t n) (hratio : ∀ᶠ n in atTop, nr (t n) ≤ r n) :
    ∀ᶠ n in atTop, (fun w => nr (4 * w / 3)) (t n - r n ^ 2 / 2) ≤ r n := by
  filter_upwards [hratio] with n hn
  have ht := htime n
  have hr2 := sq_nonneg (r n)
  change nr (4 * (t n - r n ^ 2 / 2) / 3) ≤ r n
  exact (hanti (show t n ∈ Ici (0 : ℝ) from by change (0 : ℝ) ≤ t n; linarith)
    (show 4 * (t n - r n ^ 2 / 2) / 3 ∈ Ici (0 : ℝ) from by
      change (0 : ℝ) ≤ 4 * (t n - r n ^ 2 / 2) / 3; linarith) (by linarith)).trans hn

theorem ratio_of_seedWin {nr : ℝ → ℝ} (hanti : AntitoneOn nr (Ici 0)) {t r : ℕ → ℝ}
    (htime : ∀ n, 2 * r n ^ 2 < t n) (hseed : ∀ᶠ n in atTop, nr (t n - r n ^ 2 / 2) ≤ r n) :
    ∀ᶠ n in atTop, nr (t n) ≤ r n := by
  filter_upwards [hseed] with n hn
  have ht := htime n
  have hr2 := sq_nonneg (r n)
  exact (hanti (show t n - r n ^ 2 / 2 ∈ Ici (0 : ℝ) from by
      change (0 : ℝ) ≤ t n - r n ^ 2 / 2; linarith)
    (show t n ∈ Ici (0 : ℝ) from by change (0 : ℝ) ≤ t n; linarith) (by linarith)).trans hn

end DifferentialGeometry.Analysis.Order

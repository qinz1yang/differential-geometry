module

public import DifferentialGeometry.Geometry.Comparison.FourPoint
public import DifferentialGeometry.Geometry.Comparison.ModelAngleStability
public import DifferentialGeometry.Geometry.Comparison.PairedAngleComparison
public import DifferentialGeometry.Geometry.Metric.Approximation.FiniteConfiguration

public section

set_option autoImplicit false

open Set Metric Filter
open scoped Topology

namespace DifferentialGeometry.Geometry.Comparison.PairedAngleComparison

universe u v

variable {Y : Type u} {ι : Type*} [MetricSpace Y] [Finite ι]

theorem exists_metric_perturbation_bounds
    {δ : ℝ} {q : Y} (c : ι × Bool → Y)
    (hpacket : PairedAngleComparison (δ / 2) {q}
      (fun j => c (j, true)) (fun j => c (j, false)))
    (hδ : 0 < δ) (hne : ∀ j, q ≠ c j) :
    ∃ a A ξ : ℝ, 0 < a ∧ a ≤ A ∧ 0 < ξ ∧
      ∀ {Z : Type v} [MetricSpace Z] (z : Z) (d : ι × Bool → Z),
        (∀ j, |dist z (d j) - dist q (c j)| < ξ) →
        (∀ j k, |dist (d j) (d k) - dist (c j) (c k)| < ξ) →
        PairedAngleComparison δ {z} (fun j => d (j, true)) (fun j => d (j, false)) ∧
        ∀ j, dist z (d j) ∈ Icc a A := by
  have hfinite : (range c).Finite := finite_range c
  have hq : q ∈ (range c)ᶜ := by
    rintro ⟨j, hj⟩
    exact hne j hj.symm
  obtain ⟨a₀, ha₀, hball⟩ := Metric.isOpen_iff.mp hfinite.isClosed.isOpen_compl q hq
  obtain ⟨A₀, hA₀⟩ := (hfinite.image (fun y => dist q y)).bddAbove
  have hlo (j) : a₀ ≤ dist q (c j) := by
    by_contra hh
    exact hball (by rw [mem_ball, dist_comm]; exact lt_of_not_ge hh) ⟨j, rfl⟩
  have hhi (j) : dist q (c j) ≤ A₀ := hA₀ ⟨c j, ⟨j, rfl⟩, rfl⟩
  let a := a₀ / 2
  let A := max a (A₀ + 1)
  have ha : 0 < a := half_pos ha₀
  obtain ⟨η, hη, hstab⟩ := comparisonAngleNegCurvature_uniform_stability_on_side_window
    (κ := 1) (Lmax := A) (by norm_num) ha (half_pos hδ)
  let ξ := min η (min a 1)
  have hξ : 0 < ξ := lt_min hη (lt_min ha zero_lt_one)
  have hξη : ξ ≤ η := min_le_left _ _
  have hξa : ξ ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hξ1 : ξ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have horig (j) : dist q (c j) ∈ Icc a A :=
    ⟨by dsimp [a]; linarith [hlo j], (hhi j).trans (by dsimp [A]; exact (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))⟩
  refine ⟨a, A, ξ, ha, le_max_left _ _, hξ, ?_⟩
  intro Z _ z d hd hdd
  have hnew (j) : dist z (d j) ∈ Icc a A := by
    have hj := abs_lt.mp (hd j)
    constructor
    · have := hlo j
      dsimp [a] at *
      linarith
    · have := hhi j
      have : A₀ + 1 ≤ A := le_max_right _ _
      linarith
  have hangle (j k) : |comparisonAngleNegCurvature 1 (dist z (d j)) (dist z (d k))
      (dist (d j) (d k)) - comparisonAngleNegCurvature 1 (dist q (c j)) (dist q (c k))
      (dist (c j) (c k))| < δ / 2 := by
    apply hstab _ _ _ _ _ _ (hnew j) (hnew k) ?_ (horig j) (horig k) ?_
      ((hd j).trans_le hξη) ((hd k).trans_le hξη) ((hdd j k).trans_le hξη)
    · constructor
      · exact dist_nonneg
      · have ht := dist_triangle (d j) z (d k)
        rw [dist_comm (d j) z] at ht
        linarith [(hnew j).2, (hnew k).2]
    · constructor
      · exact dist_nonneg
      · have ht := dist_triangle (c j) q (c k)
        rw [dist_comm (c j) q] at ht
        linarith [(horig j).2, (horig k).2]
  refine ⟨?_, hnew⟩
  constructor
  · intro w hw j
    have hwz : w = z := mem_singleton_iff.mp hw
    subst w
    have hp := hpacket.opposite q (by simp) j
    have hh := (abs_lt.mp (hangle (j, true) (j, false))).1
    linarith
  · intro w hw j k hjk u hu v hv
    have hwz : w = z := mem_singleton_iff.mp hw
    subst w
    rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hu :
      u = d (j, true) ∨ u = d (j, false)) with rfl | rfl <;>
      rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hv :
        v = d (k, true) ∨ v = d (k, false)) with rfl | rfl
    all_goals
      have hp := hpacket.cross q (by simp) j k hjk
      first
      | have hp' := hp (c (j, true)) (by simp) (c (k, true)) (by simp)
        have hh := (abs_lt.mp (hangle (j, true) (k, true))).1
        linarith
      | have hp' := hp (c (j, true)) (by simp) (c (k, false)) (by simp)
        have hh := (abs_lt.mp (hangle (j, true) (k, false))).1
        linarith
      | have hp' := hp (c (j, false)) (by simp) (c (k, true)) (by simp)
        have hh := (abs_lt.mp (hangle (j, false) (k, true))).1
        linarith
      | have hp' := hp (c (j, false)) (by simp) (c (k, false)) (by simp)
        have hh := (abs_lt.mp (hangle (j, false) (k, false))).1
        linarith

end DifferentialGeometry.Geometry.Comparison.PairedAngleComparison

namespace DifferentialGeometry.Geometry.Metric.Approximation.PointedGHConverges

universe u v

variable {X : ℕ → Type u} [∀ i, MetricSpace (X i)] [∀ i, CompleteSpace (X i)]
  {Y : Type v} [MetricSpace Y] {ι : Type*} [Finite ι]

theorem exists_uniform_lifted_configuration
    {p : ∀ i, X i} {x : Y} (hconv : PointedGHConverges p x)
    (hcompare : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop, Comparison.fourPointComparison 1 (ball (p i) R))
    (c : Option (ι × Bool) → Y) (hc : Function.Injective c)
    (hq : dist (c none) x < 1 / 4) {δ : ℝ} (hδ : 0 < δ)
    (hpacket : Comparison.PairedAngleComparison (δ / 2) {c none}
      (fun j => c (some (j, true))) (fun j => c (some (j, false)))) :
    ∃ a A r R : ℝ, 0 < a ∧ a ≤ A ∧ 0 < r ∧ r < 1 / 4 ∧ 2 < R ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
        ∃ ε : ℝ, 0 < ε ∧ ε < η ∧
        ∃ f : PointedBallApprox (p i) x R ε,
        ∃ z : Option (ι × Bool) → BallCarrier (p i) R,
          Function.Injective z ∧
          (∀ j, dist (f.toFun (z j)) (c j) < η) ∧
          (∀ j k, |dist (z j).val (z k).val - dist (c j) (c k)| < η) ∧
          dist (z none).val (p i) < 1 / 2 ∧
          (∀ j, (z j).val ∈ ball (p i) R) ∧
          ball (z none).val (2 * r) ⊆ ball (p i) R ∧
          Comparison.fourPointComparison 1 (ball (p i) R) ∧
          Comparison.PairedAngleComparison δ (ball (z none).val (2 * r))
            (fun j => (z (some (j, true))).val) (fun j => (z (some (j, false))).val) ∧
          (∀ w ∈ ball (z none).val (2 * r), ∀ j,
            dist w (z (some j)).val ∈ Icc a A) ∧
          IsComplete (closedBall (z none).val r) := by
  classical
  have hne (j : ι × Bool) : c none ≠ c (some j) := by
    intro hj
    have hh := hc hj
    cases hh
  obtain ⟨a, A, ξ, ha, haA, hξ, hstable⟩ :=
    hpacket.exists_metric_perturbation_bounds (fun j => c (some j)) hδ hne
  obtain ⟨M₀, hM₀⟩ := ((finite_range c).image (fun y => dist y x)).bddAbove
  let M := max 1 M₀
  let R := M + 2
  have hM : 1 ≤ M := le_max_left _ _
  have hR : 2 < R := by dsimp [R]; linarith
  have hbound (j) : dist (c j) x ≤ M :=
    (hM₀ ⟨c j, ⟨j, rfl⟩, rfl⟩).trans (le_max_right _ _)
  let r := min (1 / 8) (ξ / 8)
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hrquarter : r < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hrξ : r ≤ ξ / 8 := min_le_right _ _
  refine ⟨a, A, r, R, ha, haA, hr, hrquarter, hR, ?_⟩
  intro η hη
  have hsep : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ j k, j ≠ k → 3 * ε < dist (c j) (c k) := by
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro k
    by_cases hjk : j = k
    · exact Eventually.of_forall (fun _ hh => (hh hjk).elim)
    have hpos : 0 < dist (c j) (c k) := dist_pos.mpr (fun hh => hjk (hc hh))
    have ht : Tendsto (fun ε : ℝ => 3 * ε) (𝓝[>] 0) (𝓝 0) := by
      have hh : Continuous (fun ε : ℝ => 3 * ε) := by fun_prop
      simpa using hh.continuousAt.tendsto.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    exact (ht.eventually (gt_mem_nhds hpos)).mono (fun _ hh _ => hh)
  have hcap : 0 < min (1 / 16) (min (ξ / 16) (η / 4)) :=
    lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (min (1 / 16) (min (ξ / 16) (η / 4))) :=
    Ioo_mem_nhdsGT hcap
  obtain ⟨ε, hε, hεsep⟩ := (hsmall.and hsep).exists
  have hεsixteen : ε < 1 / 16 := hε.2.trans_le (min_le_left _ _)
  have hεξ : ε < ξ / 16 :=
    hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεη : ε < η / 4 :=
    hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  filter_upwards [hconv.eventually_approx hε.1 (show ε < R by linarith),
    hcompare R (by linarith)] with i hi hcomp
  obtain ⟨f⟩ := hi
  obtain ⟨z, hz, hzf, hzr, hzR, hzd⟩ :=
    f.exists_injective_lift_configuration (by linarith) c hbound hεsep
  have hqnear : dist (z none).val (p i) < 1 / 2 := by linarith [hzr none]
  have hball : ball (z none).val (2 * r) ⊆ ball (p i) R := by
    intro w hw
    change dist w (p i) < R
    have hw' : dist w (z none).val < 2 * r := hw
    linarith [dist_triangle w (z none).val (p i)]
  have hlocal (w : X i) (hw : w ∈ ball (z none).val (2 * r)) :
      Comparison.PairedAngleComparison δ {w}
        (fun j => (z (some (j, true))).val) (fun j => (z (some (j, false))).val) ∧
        ∀ j, dist w (z (some j)).val ∈ Icc a A := by
    apply hstable w (fun j => (z (some j)).val)
    · intro j
      have ht := abs_sub_le (dist w (z (some j)).val)
        (dist (z none).val (z (some j)).val) (dist (c none) (c (some j)))
      have hd := abs_dist_sub_le w (z none).val (z (some j)).val
      have hw' : dist w (z none).val < 2 * r := hw
      linarith [hzd none (some j)]
    · intro j k
      exact (hzd (some j) (some k)).trans (by linarith)
  refine ⟨ε, hε.1, by linarith, f, z, hz,
    (fun j => (hzf j).trans (by linarith)),
    (fun j k => (hzd j k).trans (by linarith)), hqnear,
    (fun j => (hzr j).trans (hzR j)), hball, hcomp, ?_,
    (fun w hw => (hlocal w hw).2), isClosed_closedBall.isComplete⟩
  constructor
  · intro w hw j
    exact (hlocal w hw).1.opposite w (by simp) j
  · intro w hw j k hjk u hu v hv
    exact (hlocal w hw).1.cross w (by simp) j k hjk u hu v hv

end DifferentialGeometry.Geometry.Metric.Approximation.PointedGHConverges

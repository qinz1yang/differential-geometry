module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import DifferentialGeometry.Geometry.Comparison.FourPoint
public import DifferentialGeometry.Geometry.Comparison.ModelAngleStability
public import DifferentialGeometry.Geometry.Comparison.PairedAngleComparison
public import DifferentialGeometry.Geometry.Metric.Approximation.FiniteConfiguration

public section

section UniformPairedPerturbation

set_option autoImplicit false

open Set Metric Real

namespace DifferentialGeometry.Geometry.Comparison.PairedAngleComparison

universe u v w

theorem exists_uniform_metric_perturbation
    {X : Type u} [MetricSpace X] {ι : Type w} {q : X} {a b : ι → X}
    {τ δ a₀ A rmax : ℝ} (hpacket : PairedAngleComparison τ {q} a b)
    (hquality : τ < δ) (ha₀ : 0 < a₀) (hrmax : 0 < rmax)
    (hbounds : ∀ j : ι ⊕ ι, dist q (Sum.elim a b j) ∈ Icc a₀ A) :
    ∃ η r : ℝ, 0 < η ∧ 0 < r ∧ r < rmax ∧
      ∀ (Y : Type v) [MetricSpace Y] (y : Y) (c : ι ⊕ ι → Y),
        (∀ j, |dist y (c j) - dist q (Sum.elim a b j)| < η) →
        (∀ j k, |dist (c j) (c k) - dist (Sum.elim a b j) (Sum.elim a b k)| < η) →
        PairedAngleComparison δ (ball y (2 * r)) (c ∘ Sum.inl) (c ∘ Sum.inr) ∧
          ∀ z ∈ ball y (2 * r), ∀ j, dist z (c j) ∈ Icc (a₀ / 2) (A + 1) := by
  obtain ⟨ξ, hξ, hangle⟩ := comparisonAngleNegCurvature_uniform_stability_on_side_window
    (κ := 1) (Lmax := A + 1) (by norm_num) (half_pos ha₀) (sub_pos.mpr hquality)
  let η := min (a₀ / 4) (min (1 / 4) (ξ / 4))
  have hη : 0 < η := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hηa : η ≤ a₀ / 4 := min_le_left _ _
  have hη1 : η ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hηξ : η ≤ ξ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let r := min (rmax / 2) (η / 4)
  have hr : 0 < r := lt_min (half_pos hrmax) (by positivity)
  have hrmax' : r < rmax := (min_le_left _ _).trans_lt (by linarith)
  have hrη : r ≤ η / 4 := min_le_right _ _
  refine ⟨η, r, hη, hr, hrmax', ?_⟩
  intro Y _ y c hcentral hpair
  have hdiff (z : Y) (hz : z ∈ ball y (2 * r)) (j : ι ⊕ ι) :
      |dist z (c j) - dist q (Sum.elim a b j)| < 2 * η := by
    have hz' := mem_ball.mp hz
    have htri := abs_dist_sub_le z y (c j)
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (hcentral j)
    obtain ⟨htlo, hthi⟩ := abs_le.mp htri
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hwin (z : Y) (hz : z ∈ ball y (2 * r)) (j : ι ⊕ ι) :
      dist z (c j) ∈ Icc (a₀ / 2) (A + 1) := by
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (hdiff z hz j)
    obtain ⟨ha, hA⟩ := hbounds j
    constructor <;> linarith
  have hbase (j : ι ⊕ ι) : dist q (Sum.elim a b j) ∈ Icc (a₀ / 2) (A + 1) := by
    obtain ⟨ha, hA⟩ := hbounds j
    constructor <;> linarith
  have hcompare (z : Y) (hz : z ∈ ball y (2 * r)) (j k : ι ⊕ ι) :
      |comparisonAngleNegCurvature 1
          (dist z (c j)) (dist z (c k)) (dist (c j) (c k)) -
        comparisonAngleNegCurvature 1 (dist q (Sum.elim a b j))
          (dist q (Sum.elim a b k)) (dist (Sum.elim a b j) (Sum.elim a b k))| < δ - τ := by
    apply hangle _ _ _ _ _ _ (hwin z hz j) (hwin z hz k) ?_
      (hbase j) (hbase k) ?_ (by linarith [hdiff z hz j])
      (by linarith [hdiff z hz k]) (by linarith [hpair j k])
    · refine ⟨dist_nonneg, ?_⟩
      have ht := dist_triangle (c j) z (c k)
      rw [dist_comm (c j) z] at ht
      linarith [(hwin z hz j).2, (hwin z hz k).2]
    · refine ⟨dist_nonneg, ?_⟩
      have ht := dist_triangle (Sum.elim a b j) q (Sum.elim a b k)
      rw [dist_comm (Sum.elim a b j) q] at ht
      linarith [(hbase j).2, (hbase k).2]
  refine ⟨⟨?_, ?_⟩, hwin⟩
  · intro z hz i
    have hh := (abs_lt.mp (hcompare z hz (Sum.inl i) (Sum.inr i))).1
    have hp := hpacket.opposite q (by simp) i
    simp only [Sum.elim_inl, Sum.elim_inr] at hh
    change Real.pi - δ < comparisonAngleNegCurvature 1 (dist z (c (Sum.inl i)))
      (dist z (c (Sum.inr i))) (dist (c (Sum.inl i)) (c (Sum.inr i)))
    linarith
  · intro z hz i j hij u hu v hv
    rcases (by simpa only [mem_insert_iff, mem_singleton_iff, Function.comp_apply] using hu :
      u = c (Sum.inl i) ∨ u = c (Sum.inr i)) with rfl | rfl <;>
      rcases (by simpa only [mem_insert_iff, mem_singleton_iff, Function.comp_apply] using hv :
        v = c (Sum.inl j) ∨ v = c (Sum.inr j)) with rfl | rfl
    · have hh := (abs_lt.mp (hcompare z hz (Sum.inl i) (Sum.inl j))).1
      have hp := hpacket.cross q (by simp) i j hij (a i) (by simp) (a j) (by simp)
      simp only [Sum.elim_inl] at hh
      linarith
    · have hh := (abs_lt.mp (hcompare z hz (Sum.inl i) (Sum.inr j))).1
      have hp := hpacket.cross q (by simp) i j hij (a i) (by simp) (b j) (by simp)
      simp only [Sum.elim_inl, Sum.elim_inr] at hh
      linarith
    · have hh := (abs_lt.mp (hcompare z hz (Sum.inr i) (Sum.inl j))).1
      have hp := hpacket.cross q (by simp) i j hij (b i) (by simp) (a j) (by simp)
      simp only [Sum.elim_inl, Sum.elim_inr] at hh
      linarith
    · have hh := (abs_lt.mp (hcompare z hz (Sum.inr i) (Sum.inr j))).1
      have hp := hpacket.cross q (by simp) i j hij (b i) (by simp) (b j) (by simp)
      simp only [Sum.elim_inr] at hh
      linarith

end DifferentialGeometry.Geometry.Comparison.PairedAngleComparison

end UniformPairedPerturbation

set_option autoImplicit false

open Set Metric Filter Real
open scoped Topology

namespace DifferentialGeometry.Geometry.Comparison.PairedAngleComparison

universe u v w

theorem eventually_uniform_lift
    {X : Type v} [MetricSpace X] {Z : ℕ → Type u}
    [∀ n, MetricSpace (Z n)] [∀ n, CompleteSpace (Z n)]
    {ι : Type w} [Finite ι] {p : ∀ n, Z n} {x q : X} {a b : ι → X}
    (hconv : DifferentialGeometry.Geometry.Metric.Approximation.PointedGHConverges p x)
    (hcomp : ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop, fourPointComparison 1 (ball (p n) R))
    {τ δ a₀ A : ℝ} (hpacket : PairedAngleComparison τ {q} a b)
    (hquality : τ < δ) (ha₀ : 0 < a₀)
    (hbounds : ∀ j : ι ⊕ ι, dist q (Sum.elim a b j) ∈ Icc a₀ A)
    (hq : dist q x < 1 / 4) :
    ∃ r R : ℝ, 0 < r ∧ r < 1 / 4 ∧ 0 < R ∧
      ∀ᶠ n in atTop, ∃ y : Z n, ∃ c d : ι → Z n,
        dist y (p n) < 1 / 2 ∧ fourPointComparison 1 (ball (p n) R) ∧
        range c ∪ range d ⊆ ball (p n) R ∧ ball y (2 * r) ⊆ ball (p n) R ∧
        PairedAngleComparison δ (ball y (2 * r)) c d ∧
        IsComplete (closedBall y r) ∧
        ∀ z ∈ ball y (2 * r), ∀ e ∈ range c ∪ range d,
          dist z e ∈ Icc (a₀ / 2) (A + 1) := by
  classical
  obtain ⟨η, r, hη, hr, hrsmall, hperturb⟩ :=
    hpacket.exists_uniform_metric_perturbation hquality ha₀ (by norm_num : (0 : ℝ) < 1 / 4) hbounds
  let v : Option (ι ⊕ ι) → X := fun j => j.elim q (Sum.elim a b)
  obtain ⟨D, hD⟩ := (finite_range (fun j => dist (v j) x)).bddAbove
  let M := max 1 D
  have hM : 1 ≤ M := le_max_left _ _
  have hv (j : Option (ι ⊕ ι)) : dist (v j) x ≤ M :=
    (hD ⟨j, rfl⟩).trans (le_max_right _ _)
  let ε := min (η / 4) (min (1 / 8) ((1 / 2 - dist q x) / 4))
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by norm_num) (by linarith))
  have hεη : ε ≤ η / 4 := min_le_left _ _
  have hεsmall : ε < 1 / 4 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hεq : ε ≤ (1 / 2 - dist q x) / 4 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hR : 0 < M + 3 := by linarith
  refine ⟨r, M + 3, hr, hrsmall, hR, ?_⟩
  filter_upwards [hconv.eventually_approx (R := M + 2) hε (by linarith), hcomp (M + 3) hR] with n hn hcn
  obtain ⟨f⟩ := hn
  obtain ⟨z, _, hzrad, _, hzdist⟩ := f.exists_lift_configuration hεsmall v hv
  let y : Z n := (z none).val
  let c : ι ⊕ ι → Z n := fun j => (z (some j)).val
  have hy : dist y (p n) < 1 / 2 := by
    have hh := hzrad none
    change dist y (p n) < dist q x + 2 * ε at hh
    linarith
  have hcentral (j : ι ⊕ ι) : |dist y (c j) - dist q (Sum.elim a b j)| < η :=
    (hzdist none (some j)).trans (by linarith)
  have hpair (j k : ι ⊕ ι) :
      |dist (c j) (c k) - dist (Sum.elim a b j) (Sum.elim a b k)| < η :=
    (hzdist (some j) (some k)).trans (by linarith)
  obtain ⟨hp, hb⟩ := hperturb (Z n) y c hcentral hpair
  refine ⟨y, c ∘ Sum.inl, c ∘ Sum.inr, hy, hcn, ?_, ?_, hp,
    isClosed_closedBall.isComplete, ?_⟩
  · rintro e (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact lt_of_le_of_lt (z (some (Sum.inl i))).property (by linarith)
    · exact lt_of_le_of_lt (z (some (Sum.inr i))).property (by linarith)
  · intro w hw
    have ht := dist_triangle w y (p n)
    have hw' := mem_ball.mp hw
    rw [mem_ball]
    linarith
  · rintro w hw e (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hb w hw (Sum.inl i)
    · exact hb w hw (Sum.inr i)

end DifferentialGeometry.Geometry.Comparison.PairedAngleComparison

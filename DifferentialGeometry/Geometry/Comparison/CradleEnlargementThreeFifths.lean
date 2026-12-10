module

public import DifferentialGeometry.Analysis.Sequences.MonotoneRecurrence
public import DifferentialGeometry.Geometry.Comparison.CradleSmallHinges
public import DifferentialGeometry.Geometry.Comparison.HingeModel
public import DifferentialGeometry.Geometry.Comparison.HingeSuccessor
public import DifferentialGeometry.Geometry.Comparison.ModelAngleStability
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import DifferentialGeometry.Geometry.Comparison.ModelSide
public import DifferentialGeometry.Topology.MetricSpace.CradleStepThreeFifths
public import DifferentialGeometry.Topology.MetricSpace.GermSegment
public import Mathlib.Topology.Order.MonotoneConvergence

public section

set_option autoImplicit false

open Set Filter Real Metric Topology

namespace DifferentialGeometry.Geometry.Comparison

private theorem cradle_step_bounds_three_fifths {ℓ a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hlower : 3 * ℓ / 5 ≤ a + b) (hupper : a + b < ℓ) :
    let h := (3 * ℓ / 5 - a) / 3
    ℓ / 30 < h ∧ h ≤ ℓ / 5 ∧ h < b ∧ a + h < 8 * ℓ / 15 ∧
      a + 2 * h < 17 * ℓ / 30 ∧ ℓ / 10 ≤ b - h := by
  dsimp only
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem cradle_recurrence_deficit_and_arms_three_fifths
    {ℓ : ℝ} (hℓ : 0 < ℓ) {a b c : ℕ → ℝ}
    (hwindow : ∀ n, 0 ≤ a n ∧ a n ≤ b n ∧ 3 * ℓ / 5 ≤ a n + b n ∧ a n + b n < ℓ)
    (hc : ∀ n, 0 ≤ c n ∧ c n ≤ a n + (3 * ℓ / 5 - a n) / 3)
    (harec : ∀ n, a (n + 1) = min (c n) (b n - (3 * ℓ / 5 - a n) / 3))
    (hbrec : ∀ n, b (n + 1) = max (c n) (b n - (3 * ℓ / 5 - a n) / 3)) :
    Tendsto (fun n => a n + b n - (a (n + 1) + b (n + 1))) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, a n ∈ Icc (ℓ / 60) ℓ ∧ b n ∈ Icc (ℓ / 60) ℓ := by
  obtain ⟨hδ, harms⟩ :=
    DifferentialGeometry.Analysis.tendsto_deficit_zero_of_monotone_recurrence
      (L := 3 * ℓ / 5) (by positivity) hwindow hc harec hbrec
  refine ⟨hδ, ?_⟩
  filter_upwards [harms] with n hn
  exact ⟨⟨by linarith [hn.1.1], hn.1.2⟩, ⟨by linarith [hn.2.1], hn.2.2⟩⟩

theorem tendsto_comparisonAngleNegCurvature_pi_of_cradle_recurrence_three_fifths
    {κ ℓ : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) {a b c : ℕ → ℝ}
    (hwindow : ∀ n, 0 ≤ a n ∧ a n ≤ b n ∧ 3 * ℓ / 5 ≤ a n + b n ∧ a n + b n < ℓ)
    (hc : ∀ n, 0 ≤ c n ∧ c n ≤ a n + (3 * ℓ / 5 - a n) / 3)
    (harec : ∀ n, a (n + 1) = min (c n) (b n - (3 * ℓ / 5 - a n) / 3))
    (hbrec : ∀ n, b (n + 1) = max (c n) (b n - (3 * ℓ / 5 - a n) / 3)) :
    Tendsto (fun n => comparisonAngleNegCurvature κ (a n)
      ((3 * ℓ / 5 - a n) / 3) (c n)) atTop (𝓝 Real.pi) := by
  obtain ⟨hδ, harms⟩ := cradle_recurrence_deficit_and_arms_three_fifths hℓ hwindow hc harec hbrec
  apply tendsto_comparisonAngleNegCurvature_pi_of_deficit hκ (by positivity : 0 < ℓ / 60)
    (Lmax := ℓ)
  · filter_upwards [harms] with n hn
    have hw := hwindow n
    have hs := cradle_step_bounds_three_fifths hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
    exact ⟨hn.1, ⟨by linarith [hs.1], by linarith [hs.2.1]⟩, hc n⟩
  · convert hδ using 1
    funext n
    rw [harec, hbrec, min_add_max]
    ring

end DifferentialGeometry.Geometry.Comparison
end

public section

set_option autoImplicit false

open Set Filter Real Metric Topology

namespace DifferentialGeometry.Geometry.Comparison

theorem tendsto_modelSideNegCurvature_deficit_of_cradle_recurrence_three_fifths
    {κ ℓ : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) {a b c α : ℕ → ℝ}
    (hwindow : ∀ n, 0 ≤ a n ∧ a n ≤ b n ∧ 3 * ℓ / 5 ≤ a n + b n ∧ a n + b n < ℓ)
    (hc : ∀ n, 0 ≤ c n ∧ c n ≤ a n + (3 * ℓ / 5 - a n) / 3)
    (harec : ∀ n, a (n + 1) = min (c n) (b n - (3 * ℓ / 5 - a n) / 3))
    (hbrec : ∀ n, b (n + 1) = max (c n) (b n - (3 * ℓ / 5 - a n) / 3))
    (hα : ∀ n, α n ∈ Icc (0 : ℝ) Real.pi)
    (hangle : ∀ n, comparisonAngleNegCurvature κ (a n)
      ((3 * ℓ / 5 - a n) / 3) (c n) ≤ α n) :
    Tendsto (fun n => a n + b n - modelSideNegCurvature κ (a n) (b n) (α n)) atTop (𝓝 0) := by
  have hmodel := tendsto_comparisonAngleNegCurvature_pi_of_cradle_recurrence_three_fifths
    hκ hℓ hwindow hc harec hbrec
  have hαlim : Tendsto α atTop (𝓝 Real.pi) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hmodel tendsto_const_nhds hangle (fun n => (hα n).2)
  apply tendsto_modelSideNegCurvature_deficit_of_angle_pi (L := ℓ) hκ _ hαlim
  apply Eventually.of_forall
  intro n
  have hn := hwindow n
  exact ⟨⟨hn.1, by linarith [hn.2.1, hn.2.2.2]⟩,
    ⟨hn.1.trans hn.2.1, by linarith [hn.2.2.2]⟩, hα n⟩

theorem le_modelSideNegCurvature_of_cradle_recurrence_three_fifths
    {κ ℓ D : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) {a b c α : ℕ → ℝ}
    (hwindow : ∀ n, 0 ≤ a n ∧ a n ≤ b n ∧ 3 * ℓ / 5 ≤ a n + b n ∧ a n + b n < ℓ)
    (hc : ∀ n, 0 ≤ c n ∧ c n ≤ a n + (3 * ℓ / 5 - a n) / 3)
    (harec : ∀ n, a (n + 1) = min (c n) (b n - (3 * ℓ / 5 - a n) / 3))
    (hbrec : ∀ n, b (n + 1) = max (c n) (b n - (3 * ℓ / 5 - a n) / 3))
    (hα : ∀ n, α n ∈ Icc (0 : ℝ) Real.pi)
    (hangle : ∀ n, comparisonAngleNegCurvature κ (a n)
      ((3 * ℓ / 5 - a n) / 3) (c n) ≤ α n)
    (hmono : Antitone (fun n => modelSideNegCurvature κ (a n) (b n) (α n)))
    (hD : ∀ n, D ≤ a n + b n) :
    ∀ n, D ≤ modelSideNegCurvature κ (a n) (b n) (α n) := by
  have hlim := tendsto_modelSideNegCurvature_deficit_of_cradle_recurrence_three_fifths
    hκ hℓ hwindow hc harec hbrec hα hangle
  intro N
  have hle : D - modelSideNegCurvature κ (a N) (b N) (α N) ≤ 0 := by
    apply ge_of_tendsto hlim
    apply eventually_atTop.mpr
    refine ⟨N, ?_⟩
    intro n hn
    linarith [hmono hn, hD n]
  linarith

end DifferentialGeometry.Geometry.Comparison
end

public section

set_option autoImplicit false

open Set Real

namespace DifferentialGeometry.Geometry.Comparison

theorem le_modelSideNegCurvature_of_cradle_steps_three_fifths
    {Q : Type*} {κ ℓ D : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) (a b α : Q → ℝ)
    (hwindow : ∀ q, modelSideNegCurvature κ (a q) (b q) (α q) < D →
      0 ≤ a q ∧ a q ≤ b q ∧ 3 * ℓ / 5 ≤ a q + b q ∧ a q + b q < ℓ)
    (hα : ∀ q, α q ∈ Icc (0 : ℝ) Real.pi)
    (hD : ∀ q, D ≤ a q + b q)
    (hstep : ∀ q, modelSideNegCurvature κ (a q) (b q) (α q) < D →
      ∃ q' c, 0 ≤ c ∧ c ≤ a q + (3 * ℓ / 5 - a q) / 3 ∧
        a q' = min c (b q - (3 * ℓ / 5 - a q) / 3) ∧
        b q' = max c (b q - (3 * ℓ / 5 - a q) / 3) ∧
        modelSideNegCurvature κ (a q') (b q') (α q') ≤
          modelSideNegCurvature κ (a q) (b q) (α q) ∧
        comparisonAngleNegCurvature κ (a q) ((3 * ℓ / 5 - a q) / 3) c ≤ α q) :
    ∀ q, D ≤ modelSideNegCurvature κ (a q) (b q) (α q) := by
  classical
  intro q
  by_contra hn
  have hbad : modelSideNegCurvature κ (a q) (b q) (α q) < D := lt_of_not_ge hn
  let B := {q : Q // modelSideNegCurvature κ (a q) (b q) (α q) < D}
  have hs : ∀ z : B, ∃ z' : B, ∃ c, 0 ≤ c ∧ c ≤ a z.val + (3 * ℓ / 5 - a z.val) / 3 ∧
      a z'.val = min c (b z.val - (3 * ℓ / 5 - a z.val) / 3) ∧
      b z'.val = max c (b z.val - (3 * ℓ / 5 - a z.val) / 3) ∧
      modelSideNegCurvature κ (a z'.val) (b z'.val) (α z'.val) ≤
        modelSideNegCurvature κ (a z.val) (b z.val) (α z.val) ∧
      comparisonAngleNegCurvature κ (a z.val) ((3 * ℓ / 5 - a z.val) / 3) c ≤ α z.val := by
    intro z
    obtain ⟨z', c, hc, hcb, ha, hb, hm, hangle⟩ := hstep z.val z.property
    exact ⟨⟨z', hm.trans_lt z.property⟩, c, hc, hcb, ha, hb, hm, hangle⟩
  choose f c hc hcb ha hb hm hangle using hs
  let u : ℕ → B := fun n => Nat.rec ⟨q, hbad⟩ (fun _ z => f z) n
  have hsucc (n : ℕ) : u (n + 1) = f (u n) := rfl
  have hmono : Antitone (fun n => modelSideNegCurvature κ
      (a (u n).val) (b (u n).val) (α (u n).val)) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [hsucc]
    exact hm (u n)
  have hbound := le_modelSideNegCurvature_of_cradle_recurrence_three_fifths hκ hℓ
    (a := fun n => a (u n).val) (b := fun n => b (u n).val)
    (c := fun n => c (u n)) (α := fun n => α (u n).val)
    (fun n => hwindow (u n).val (u n).property)
    (fun n => ⟨hc (u n), hcb (u n)⟩)
    (fun n => by rw [hsucc]; exact ha (u n))
    (fun n => by rw [hsucc]; exact hb (u n))
    (fun n => hα (u n).val) (fun n => hangle (u n)) hmono (fun n => hD (u n).val)
  exact (not_lt_of_ge (hbound 0)) hbad

end DifferentialGeometry.Geometry.Comparison
end

public section

set_option autoImplicit false

open Set

namespace Metric.MinimizingHinge


variable {X : Type*} [MetricSpace X] {p q : X}

theorem exists_cradle_successor_of_modelSide_lt_three_fifths (H : MinimizingHinge p q)
    {κ ℓ : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 < ℓ)
    (hsmall : DifferentialGeometry.Geometry.Comparison.endpointHingeComparison κ p (3 * ℓ / 5))
    (hjoins : ∀ z : X, dist z p + dist z q < ℓ →
      ∃ J : MinimizingHinge p q, J.center = z)
    (hlocal : ∀ z : X, dist z p + dist z q < ℓ →
      ∃ Ω : Set X, IsOpen Ω ∧ DifferentialGeometry.Geometry.Comparison.fourPointComparison κ Ω ∧ z ∈ Ω)
    (hsorted : dist H.center p ≤ dist H.center q)
    (hsum : dist H.center p + dist H.center q < ℓ)
    (hbad : H.modelSide κ < dist p q) :
    let h := (3 * ℓ / 5 - dist H.center p) / 3
    ∃ K : MinimizingHinge p q, K.center ∈ range H.right ∧
      dist H.center K.center = h ∧
      dist K.center p ≤ dist H.center p + h ∧
      dist K.center q = dist H.center q - h ∧
      dist K.center p + dist K.center q < ℓ ∧
      K.modelSide κ ≤ H.modelSide κ ∧
      DifferentialGeometry.Geometry.Comparison.comparisonAngleNegCurvature κ (dist H.center p) h (dist K.center p) ≤ H.germAngle κ := by
  dsimp only
  let h := (3 * ℓ / 5 - dist H.center p) / 3
  have ha : 0 < dist H.center p := by
    apply dist_pos.mpr
    intro heq
    rw [H.modelSide_of_center_eq_left hκ heq] at hbad
    exact (lt_irrefl _) hbad
  have hlower : 3 * ℓ / 5 ≤ dist H.center p + dist H.center q := by
    by_contra hn
    exact (not_le_of_gt hbad) (H.modelSide_ge_dist_of_endpoint_comparison hκ hsmall (lt_of_not_ge hn))
  obtain ⟨z, hzrange, hxz, hzq, hhlo, hhhi, hhb, hshort₁, hshort₂, hsumle, hzmem⟩ :=
    Metric.exists_cradle_step_on_segment_three_fifths hℓ hsorted hlower hsum H.right H.right_isometry
      H.right_zero H.right_end
  have hh : 0 < h := by change ℓ / 30 < h at hhlo; linarith
  have hhb' : h < dist H.center q := hhb
  have hz : z = H.right ⟨h, ⟨hh.le, hhb'.le⟩⟩ := by
    obtain ⟨t, ht⟩ := hzrange
    have hrad := H.right_radial t.property
    rw [IccExtend_val, ht] at hrad
    have heq : (t : ℝ) = h := hrad.symm.trans hxz
    exact ht.symm.trans (congrArg H.right (Subtype.ext heq))
  have hnewsum : dist z p + dist z q < ℓ := hsumle.trans_lt hsum
  have hc : 0 < dist z p := by
    apply dist_pos.mpr
    intro hzp
    have hbetween : dist H.center p + dist p q = dist H.center q := by
      have hx := hxz
      have hq := hzq
      rw [hzp] at hx hq
      linarith
    exact (not_le_of_gt hbad)
      (DifferentialGeometry.Geometry.Comparison.dist_le_modelSideNegCurvature_of_between hκ (H.germAngle_mem_Icc κ) hbetween)
  have hnewjoin : ∃ τ : Icc (0 : ℝ) (dist z p) → X,
      Isometry τ ∧ τ ⟨0, ⟨le_rfl, dist_nonneg⟩⟩ = z ∧
        τ ⟨dist z p, ⟨dist_nonneg, le_rfl⟩⟩ = p := by
    obtain ⟨J, hJ⟩ := hjoins z hnewsum
    rcases J with ⟨y, τ, ρ, hτ, hρ, hτ0, hρ0, hτp, hρq⟩
    change y = z at hJ
    subst y
    exact ⟨τ, hτ, hτ0, hτp⟩
  obtain ⟨Ω, hΩ, hcomp, hΩz⟩ := hlocal z hnewsum
  subst z
  obtain ⟨τ, hτ, hτ0, hτp⟩ := hnewjoin
  obtain ⟨K, hK, hKangle, hKside⟩ := H.exists_hinge_with_forward_right κ hh hhb' τ hτ hτ0 hτp
  have hside := hsmall.cradle_modelSide_le hκ ha hh hhb' H.left H.left_isometry
    H.left_zero H.left_end H.right H.right_isometry H.right_zero H.right_end hc
    τ hτ hτ0 hτp hshort₁ hshort₂ hΩ hcomp hΩz
  rw [hzq] at hside
  refine ⟨K, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hK]
    exact hzrange
  · rw [hK]
    exact hxz
  · rw [hK]
    have ht := dist_triangle (H.right ⟨h, ⟨hh.le, hhb'.le⟩⟩) H.center p
    rw [dist_comm _ H.center, hxz] at ht
    linarith
  · rw [hK]
    exact hzq
  · rwa [hK]
  · rw [hKside]
    exact hside
  · rw [hK]
    exact H.short_right_comparison hsmall ha hh hhb'.le hshort₁

end Metric.MinimizingHinge
end

public section

set_option autoImplicit false

open Set Metric

namespace Metric.MinimizingHinge


variable {X : Type*} [MetricSpace X]

theorem exists_hinge_of_germs {κ R S : ℝ} (hR : 0 < R) (hS : 0 < S)
    {x p q : X} {γ β : ℝ → X} (hγend : γ R = p) (hβend : β S = q)
    (hγrad : ∀ s ∈ Ioc (0 : ℝ) R, dist x (γ s) = s)
    (hβrad : ∀ t ∈ Ioc (0 : ℝ) S, dist x (β t) = t)
    (hγmin : ∀ s ∈ Ioc (0 : ℝ) R, ∀ t ∈ Ioc (0 : ℝ) R,
      dist (γ s) (γ t) = |s - t|)
    (hβmin : ∀ s ∈ Ioc (0 : ℝ) S, ∀ t ∈ Ioc (0 : ℝ) S,
      dist (β s) (β t) = |s - t|) :
    ∃ H : MinimizingHinge p q, H.center = x ∧ H.germAngle κ = DifferentialGeometry.Geometry.Comparison.germComparisonAngle κ γ β := by
  have ha : dist x p = R := by simpa only [hγend] using hγrad R ⟨hR, le_rfl⟩
  have hb : dist x q = S := by simpa only [hβend] using hβrad S ⟨hS, le_rfl⟩
  subst R
  subst S
  obtain ⟨η, hη, hη0, hηeq⟩ := exists_isometry_segment_of_germ hR.le hγrad hγmin
  obtain ⟨σ, hσ, hσ0, hσeq⟩ := exists_isometry_segment_of_germ hS.le hβrad hβmin
  have hηp : η ⟨dist x p, ⟨dist_nonneg, le_rfl⟩⟩ = p :=
    (hηeq (dist x p) ⟨hR, le_rfl⟩).trans hγend
  have hσq : σ ⟨dist x q, ⟨dist_nonneg, le_rfl⟩⟩ = q :=
    (hσeq (dist x q) ⟨hS, le_rfl⟩).trans hβend
  let H : MinimizingHinge p q := ⟨x, η, σ, hη, hσ, hη0, hσ0, hηp, hσq⟩
  refine ⟨H, rfl, ?_⟩
  apply DifferentialGeometry.Geometry.Comparison.germComparisonAngle_congr_on hR hS
  · intro s hs
    rw [IccExtend_of_mem _ η ⟨hs.1.le, hs.2⟩]
    exact hηeq s hs
  · intro t ht
    rw [IccExtend_of_mem _ σ ⟨ht.1.le, ht.2⟩]
    exact hσeq t ht

end Metric.MinimizingHinge
end

public section

set_option autoImplicit false

open Set

namespace Metric.MinimizingHinge


variable {X : Type*} [MetricSpace X] {p q : X}

theorem modelSide_ge_dist_of_small_hinges_three_fifths (H : MinimizingHinge p q)
    {κ ℓ : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 < ℓ)
    (hp : DifferentialGeometry.Geometry.Comparison.endpointHingeComparison κ p (3 * ℓ / 5))
    (hq : DifferentialGeometry.Geometry.Comparison.endpointHingeComparison κ q (3 * ℓ / 5))
    (hjoins : ∀ z : X, dist z p + dist z q < ℓ →
      ∃ J : MinimizingHinge p q, J.center = z)
    (hlocal : ∀ z : X, dist z p + dist z q < ℓ →
      ∃ Ω : Set X, IsOpen Ω ∧ DifferentialGeometry.Geometry.Comparison.fourPointComparison κ Ω ∧ z ∈ Ω)
    (hsum : dist H.center p + dist H.center q < ℓ) : dist p q ≤ H.modelSide κ := by
  let T := {J : MinimizingHinge p q // dist J.center p + dist J.center q < ℓ}
  let a : T → ℝ := fun z => min (dist z.val.center p) (dist z.val.center q)
  let b : T → ℝ := fun z => max (dist z.val.center p) (dist z.val.center q)
  let α : T → ℝ := fun z => z.val.germAngle κ
  have heq (z : T) : DifferentialGeometry.Geometry.Comparison.modelSideNegCurvature κ (a z) (b z) (α z) = z.val.modelSide κ :=
    z.val.modelSide_sorted κ
  have hwindow (z : T) (hbad : DifferentialGeometry.Geometry.Comparison.modelSideNegCurvature κ (a z) (b z) (α z) < dist p q) :
      0 ≤ a z ∧ a z ≤ b z ∧ 3 * ℓ / 5 ≤ a z + b z ∧ a z + b z < ℓ := by
    rw [heq] at hbad
    have hlo : 3 * ℓ / 5 ≤ dist z.val.center p + dist z.val.center q := by
      by_contra hn
      exact (not_le_of_gt hbad)
        (z.val.modelSide_ge_dist_of_endpoint_comparison hκ hp (lt_of_not_ge hn))
    exact ⟨le_min dist_nonneg dist_nonneg, (min_le_left _ _).trans (le_max_left _ _),
      by simpa only [a, b, min_add_max] using hlo,
      by simpa only [a, b, min_add_max] using z.property⟩
  have htriangle (z : T) : dist p q ≤ a z + b z := by
    have ht := dist_triangle p z.val.center q
    rw [dist_comm p z.val.center] at ht
    simpa only [a, b, min_add_max] using ht
  have hstep (z : T) (hbad : DifferentialGeometry.Geometry.Comparison.modelSideNegCurvature κ (a z) (b z) (α z) < dist p q) :
      ∃ z' : T, ∃ c, 0 ≤ c ∧ c ≤ a z + (3 * ℓ / 5 - a z) / 3 ∧
        a z' = min c (b z - (3 * ℓ / 5 - a z) / 3) ∧
        b z' = max c (b z - (3 * ℓ / 5 - a z) / 3) ∧
        DifferentialGeometry.Geometry.Comparison.modelSideNegCurvature κ (a z') (b z') (α z') ≤
          DifferentialGeometry.Geometry.Comparison.modelSideNegCurvature κ (a z) (b z) (α z) ∧
        DifferentialGeometry.Geometry.Comparison.comparisonAngleNegCurvature κ (a z) ((3 * ℓ / 5 - a z) / 3) c ≤ α z := by
    rw [heq] at hbad
    by_cases hsort : dist z.val.center p ≤ dist z.val.center q
    · obtain ⟨K, hrange, hmove, hbound, hremain, hsumK, hside, hangle⟩ :=
        z.val.exists_cradle_successor_of_modelSide_lt_three_fifths hκ hℓ hp hjoins hlocal hsort z.property hbad
      refine ⟨⟨K, hsumK⟩, dist K.center p, dist_nonneg, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [a, min_eq_left hsort] using hbound
      · change min (dist K.center p) (dist K.center q) = _
        rw [hremain]
        simp only [a, b, min_eq_left hsort, max_eq_right hsort]
      · change max (dist K.center p) (dist K.center q) = _
        rw [hremain]
        simp only [a, b, min_eq_left hsort, max_eq_right hsort]
      · rw [heq, heq]
        exact hside
      · simpa only [a, α, min_eq_left hsort] using hangle
    · have hsort' : dist z.val.center q ≤ dist z.val.center p := le_of_not_ge hsort
      have hjoins' : ∀ y : X, dist y q + dist y p < ℓ →
          ∃ J : MinimizingHinge q p, J.center = y := by
        intro y hy
        obtain ⟨J, hJ⟩ := hjoins y (by linarith)
        exact ⟨J.reverse, hJ⟩
      have hlocal' : ∀ y : X, dist y q + dist y p < ℓ →
          ∃ Ω : Set X, IsOpen Ω ∧ DifferentialGeometry.Geometry.Comparison.fourPointComparison κ Ω ∧ y ∈ Ω := by
        intro y hy
        exact hlocal y (by linarith)
      have hsum' : dist z.val.reverse.center q + dist z.val.reverse.center p < ℓ := by
        change dist z.val.center q + dist z.val.center p < ℓ
        linarith [z.property]
      have hbad' : z.val.reverse.modelSide κ < dist q p := by
        rw [z.val.modelSide_reverse, dist_comm q p]
        exact hbad
      obtain ⟨K, hrange, hmove, hbound, hremain, hsumK, hside, hangle⟩ :=
        z.val.reverse.exists_cradle_successor_of_modelSide_lt_three_fifths hκ hℓ hq hjoins' hlocal'
          hsort' hsum' hbad'
      have hsumK' : dist K.reverse.center p + dist K.reverse.center q < ℓ := by
        change dist K.center p + dist K.center q < ℓ
        linarith
      refine ⟨⟨K.reverse, hsumK'⟩, dist K.center q, dist_nonneg, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [a, min_eq_right hsort', reverse] using hbound
      · change min (dist K.center p) (dist K.center q) = _
        rw [min_comm (dist K.center p) (dist K.center q), hremain]
        simp only [a, b, min_eq_right hsort', max_eq_left hsort', reverse]
      · change max (dist K.center p) (dist K.center q) = _
        rw [max_comm (dist K.center p) (dist K.center q), hremain]
        simp only [a, b, min_eq_right hsort', max_eq_left hsort', reverse]
      · rw [heq, heq, K.modelSide_reverse, ← z.val.modelSide_reverse κ]
        exact hside
      · change DifferentialGeometry.Geometry.Comparison.comparisonAngleNegCurvature κ (a z) ((3 * ℓ / 5 - a z) / 3)
          (dist K.center q) ≤ z.val.germAngle κ
        rw [← z.val.germAngle_reverse κ]
        simpa only [a, min_eq_right hsort', reverse] using hangle
  have hbound := DifferentialGeometry.Geometry.Comparison.le_modelSideNegCurvature_of_cradle_steps_three_fifths hκ hℓ a b α hwindow
    (fun z => z.val.germAngle_mem_Icc κ) htriangle hstep
  have hfinal := hbound ⟨H, hsum⟩
  rwa [heq] at hfinal

end Metric.MinimizingHinge

namespace Metric.MinimizingHinge


variable {X : Type*} [MetricSpace X] {p q : X}

theorem comparisonAngle_le_of_small_hinges_three_fifths (H : MinimizingHinge p q)
    {κ ℓ : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 < ℓ)
    (hp : DifferentialGeometry.Geometry.Comparison.endpointHingeComparison κ p (3 * ℓ / 5))
    (hq : DifferentialGeometry.Geometry.Comparison.endpointHingeComparison κ q (3 * ℓ / 5))
    (hjoins : ∀ z : X, dist z p + dist z q < ℓ →
      ∃ J : MinimizingHinge p q, J.center = z)
    (hlocal : ∀ z : X, dist z p + dist z q < ℓ →
      ∃ Ω : Set X, IsOpen Ω ∧ DifferentialGeometry.Geometry.Comparison.fourPointComparison κ Ω ∧ z ∈ Ω)
    (ha : 0 < dist H.center p) (hb : 0 < dist H.center q)
    (hsum : dist H.center p + dist H.center q < ℓ) :
    DifferentialGeometry.Geometry.Comparison.comparisonAngleNegCurvature κ (dist H.center p) (dist H.center q) (dist p q) ≤
      H.germAngle κ :=
  (H.comparisonAngle_le_iff_dist_le_modelSide hκ ha hb).mpr
    (H.modelSide_ge_dist_of_small_hinges_three_fifths hκ hℓ hp hq hjoins hlocal hsum)

end Metric.MinimizingHinge

namespace DifferentialGeometry.Geometry.Comparison

open Set _root_.Metric

theorem endpointHingeComparison_enlarge_three_fifths
    {X : Type*} [MetricSpace X] {κ ℓ : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) {p : X}
    (hp : endpointHingeComparison κ p (3 * ℓ / 5))
    (hq : ∀ q ∈ ball p ℓ, endpointHingeComparison κ q (3 * ℓ / 5))
    (hjoins : ∀ q ∈ ball p ℓ, ∀ z : X, dist z p + dist z q < ℓ →
      ∃ J : MinimizingHinge p q, J.center = z)
    (hlocal : ∀ z ∈ ball p ℓ,
      ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison κ Ω ∧ z ∈ Ω) :
    endpointHingeComparison κ p ℓ := by
  intro x R S γ β hR hS hsum hγend hγrad hβrad hγmin hβmin
  let q := β S
  have ha : dist x p = R := by simpa only [hγend] using hγrad R ⟨hR, le_rfl⟩
  have hb : dist x q = S := hβrad S ⟨hS, le_rfl⟩
  have hqball : q ∈ ball p ℓ := by
    have ht := dist_triangle q x p
    rw [dist_comm q x, ha, hb] at ht
    exact ht.trans_lt (by linarith)
  obtain ⟨H, hcenter, hangle⟩ := MinimizingHinge.exists_hinge_of_germs
    (κ := κ) hR hS hγend (show β S = q from rfl) hγrad hβrad hγmin hβmin
  have ht := H.comparisonAngle_le_of_small_hinges_three_fifths hκ hℓ hp (hq q hqball)
    (hjoins q hqball)
    (fun z hz => hlocal z (show z ∈ ball p ℓ from
      (le_add_of_nonneg_right (dist_nonneg (x := z) (y := q))).trans_lt hz))
    (by rw [hcenter, ha]; exact hR) (by rw [hcenter, hb]; exact hS)
    (by rw [hcenter, ha, hb]; exact hsum)
  rwa [hcenter, ha, hb, hangle] at ht

theorem endpointHingeComparison_enlarge
    {X : Type*} [MetricSpace X] {κ ℓ : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) {p : X}
    (hp : endpointHingeComparison κ p (2 * ℓ / 3))
    (hq : ∀ q ∈ ball p ℓ, endpointHingeComparison κ q (2 * ℓ / 3))
    (hjoins : ∀ q ∈ ball p ℓ, ∀ z : X, dist z p + dist z q < ℓ →
      ∃ J : MinimizingHinge p q, J.center = z)
    (hlocal : ∀ z ∈ ball p ℓ,
      ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison κ Ω ∧ z ∈ Ω) :
    endpointHingeComparison κ p ℓ := by
  exact endpointHingeComparison_enlarge_three_fifths hκ hℓ
    (hp.mono (by linarith))
    (fun q hqball => (hq q hqball).mono (by linarith)) hjoins hlocal

end DifferentialGeometry.Geometry.Comparison

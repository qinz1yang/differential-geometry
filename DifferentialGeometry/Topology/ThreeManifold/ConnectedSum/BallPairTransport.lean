module

public import DifferentialGeometry.Topology.Manifold.BallChartSupportedTransport
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Action.Pi
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Abel
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Data.Set.Image
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

universe u

section BallPairTransportContent

variable {M : ConnectedClosedOrientedManifold.{u} 3}

theorem exists_oriented_diffeomorph_ballPair
    (c d c' d' : OrientedBallChart M.toClosedOrientedManifold)
    (hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
    (hcd' : Disjoint (c'.chart '' Metric.closedBall 0 2) (d'.chart '' Metric.closedBall 0 2)) :
    ∃ F : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.Carrier,
      F.preservesOrientation M.orientation M.orientation ∧
      (∀ x ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2, F (c.chart x) = c'.chart x) ∧
      ∀ x ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2, F (d.chart x) = d'.chart x := by
  obtain ⟨F, hFo, hFc, _, _, _, _⟩ := c.exists_compact_diffeomorph_of_isPreconnected c' univ
    isOpen_univ isPreconnected_univ (subset_univ _) (subset_univ _)
  let d₀ := d.pushforward F hFo
  let U : Set M.Carrier := (c'.chart '' Metric.closedBall 0 2)ᶜ
  have hcompact : IsCompact (c'.chart '' Metric.closedBall 0 2) :=
    (isCompact_closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2).image_of_continuousOn
      (c'.chart.contMDiffOn_toFun.continuousOn.mono c'.closedBall_subset_source)
  have hU : IsOpen U := hcompact.isClosed.isOpen_compl
  have hUc : IsPreconnected U := (c'.toBallChart.isPathConnected_compl_image_closedBall_two).isConnected.isPreconnected
  have hd₀U : d₀.chart '' Metric.closedBall 0 2 ⊆ U := by
    rintro y ⟨x, hx, rfl⟩ ⟨z, hz, he⟩
    change c'.chart z = F (d.chart x) at he
    rw [← hFc z hz] at he
    have hzx := F.injective he
    exact Set.disjoint_left.mp hcd ⟨z, hz, rfl⟩ ⟨x, hx, hzx.symm⟩
  have hd'U : d'.chart '' Metric.closedBall 0 2 ⊆ U := by
    intro x hx hc'
    exact Set.disjoint_left.mp hcd' hc' hx
  obtain ⟨G, hGo, hGd, K, _, hKU, hGfix⟩ :=
    d₀.exists_compact_diffeomorph_of_isPreconnected d' U hU hUc hd₀U hd'U
  refine ⟨F.trans G, Diffeomorph.preservesOrientation_trans hFo hGo, ?_, ?_⟩
  · intro x hx
    change G (F (c.chart x)) = c'.chart x
    rw [hFc x hx]
    exact (hGfix _ (fun h => hKU h ⟨x, hx, rfl⟩)).1
  · intro x hx
    exact hGd x hx

theorem exists_oriented_diffeomorph_ballPair_retaining_charts
    (c d c' d' : OrientedBallChart M.toClosedOrientedManifold)
    (hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
    (hcd' : Disjoint (c'.chart '' Metric.closedBall 0 2) (d'.chart '' Metric.closedBall 0 2)) :
    ∃ F : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.Carrier,
      F.preservesOrientation M.orientation M.orientation ∧
      (∀ x ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2, F (c.chart x) = c'.chart x) ∧
      (∀ x ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2, F (d.chart x) = d'.chart x) ∧
      ∀ e : OrientedBallChart M.toClosedOrientedManifold, ∃ e' : OrientedBallChart M.toClosedOrientedManifold,
        (∀ x, e'.chart x = F (e.chart x)) ∧
        (∀ r : ℝ, e'.chart '' Metric.ball 0 r = F '' (e.chart '' Metric.ball 0 r)) ∧
        ∀ r : ℝ, e'.chart '' Metric.closedBall 0 r = F '' (e.chart '' Metric.closedBall 0 r) := by
  obtain ⟨F, hF, hc, hd⟩ := exists_oriented_diffeomorph_ballPair c d c' d' hcd hcd'
  refine ⟨F, hF, hc, hd, ?_⟩
  intro e
  exact ⟨e.pushforward F hF, fun _ => rfl, fun r => Set.image_comp (F : M.Carrier → M.Carrier) (e.chart : (EuclideanSpace ℝ (Fin 3)) → M.Carrier) _,
    fun r => Set.image_comp (F : M.Carrier → M.Carrier) (e.chart : (EuclideanSpace ℝ (Fin 3)) → M.Carrier) _⟩

end BallPairTransportContent

section BallPairPlacementContent

theorem exists_disjoint_ballCharts_in_chart_ball {M : ClosedOrientedManifold.{u} 3}
    (e : OrientedBallChart M) :
    ∃ c d : OrientedBallChart M,
      Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2) ∧
      c.chart '' Metric.closedBall 0 2 ⊆ e.chart '' Metric.ball 0 1 ∧
      d.chart '' Metric.closedBall 0 2 ⊆ e.chart '' Metric.ball 0 1 := by
  let s : (EuclideanSpace ℝ (Fin 3)) := (1 / 2 : ℝ) • EuclideanSpace.single 0 1
  have hs : ‖s‖ = 1 / 2 := by simp [s, norm_smul]
  have hzero : ‖(0 : (EuclideanSpace ℝ (Fin 3)))‖ + 2 * (1 / 16 : ℝ) ≤ 2 := by norm_num
  have hshift : ‖s‖ + 2 * (1 / 16 : ℝ) ≤ 2 := by rw [hs]; norm_num
  let c := e.affine 0 (1 / 16) (by norm_num) hzero
  let d := e.affine s (1 / 16) (by norm_num) hshift
  have hnorm (x : (EuclideanSpace ℝ (Fin 3))) : ‖(1 / 16 : ℝ) • x‖ = (1 / 16) * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hc (x : (EuclideanSpace ℝ (Fin 3))) (hx : x ∈ Metric.closedBall 0 2) : (1 / 16 : ℝ) • x ∈ Metric.ball (0 : (EuclideanSpace ℝ (Fin 3))) 1 := by
    have hx' : ‖x‖ ≤ 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    rw [Metric.mem_ball, dist_zero_right, hnorm]
    linarith
  have hd (x : (EuclideanSpace ℝ (Fin 3))) (hx : x ∈ Metric.closedBall 0 2) : s + (1 / 16 : ℝ) • x ∈ Metric.ball (0 : (EuclideanSpace ℝ (Fin 3))) 1 := by
    have hx' : ‖x‖ ≤ 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    rw [Metric.mem_ball, dist_zero_right]
    have h := norm_add_le s ((1 / 16 : ℝ) • x)
    rw [hs, hnorm] at h
    linarith
  refine ⟨c, d, ?_, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ ⟨z, hz, heq⟩
    have heq' : e.chart (s + (1 / 16 : ℝ) • z) = e.chart ((1 / 16 : ℝ) • x) := by
      simpa only [c, d, OrientedBallChart.affine_apply, zero_add] using heq
    have hvec := e.chart.toPartialEquiv.injOn (e.ball_subset_source (hd z hz))
      (e.ball_subset_source (hc x hx)) heq'
    have hsvec : s = (1 / 16 : ℝ) • (x - z) := by
      rw [smul_sub, ← hvec]
      abel
    have hx' : ‖x‖ ≤ 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    have hz' : ‖z‖ ≤ 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    have hbound : ‖s‖ ≤ 1 / 4 := by
      rw [hsvec, hnorm]
      have h := norm_sub_le x z
      linarith
    rw [hs] at hbound
    norm_num at hbound
  · rintro y ⟨x, hx, rfl⟩
    exact ⟨(1 / 16 : ℝ) • x, hc x hx, by simp only [c, OrientedBallChart.affine_apply, zero_add]⟩
  · rintro y ⟨x, hx, rfl⟩
    exact ⟨s + (1 / 16 : ℝ) • x, hd x hx, rfl⟩

theorem exists_oriented_diffeomorph_ballPair_into_chart
    {M : ConnectedClosedOrientedManifold.{u} 3}
    (c d e : OrientedBallChart M.toClosedOrientedManifold)
    (hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2)) :
    ∃ (F : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.Carrier)
      (c' d' : OrientedBallChart M.toClosedOrientedManifold),
      F.preservesOrientation M.orientation M.orientation ∧
      (∀ x ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2, F (c.chart x) = c'.chart x) ∧
      (∀ x ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2, F (d.chart x) = d'.chart x) ∧
      Disjoint (c'.chart '' Metric.closedBall 0 2) (d'.chart '' Metric.closedBall 0 2) ∧
      c'.chart '' Metric.closedBall 0 2 ⊆ e.chart '' Metric.ball 0 1 ∧
      d'.chart '' Metric.closedBall 0 2 ⊆ e.chart '' Metric.ball 0 1 := by
  obtain ⟨c', d', hdisj, hc', hd'⟩ := exists_disjoint_ballCharts_in_chart_ball e
  obtain ⟨F, hF, hFc, hFd⟩ := exists_oriented_diffeomorph_ballPair c d c' d' hcd hdisj
  exact ⟨F, c', d', hF, hFc, hFd, hdisj, hc', hd'⟩

theorem exists_orientedBallChart_containing_pair
    {M : ConnectedClosedOrientedManifold.{u} 3}
    (c d : OrientedBallChart M.toClosedOrientedManifold)
    (hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2)) :
    ∃ e : OrientedBallChart M.toClosedOrientedManifold,
      c.chart '' Metric.closedBall 0 2 ⊆ e.chart '' Metric.ball 0 1 ∧
      d.chart '' Metric.closedBall 0 2 ⊆ e.chart '' Metric.ball 0 1 := by
  obtain ⟨F, c', d', hF, hc, hd, _, hc', hd'⟩ := exists_oriented_diffeomorph_ballPair_into_chart c d c hcd
  let e := c.pushforward F.symm (Diffeomorph.preservesOrientation_symm hF)
  refine ⟨e, ?_, ?_⟩
  · rintro y ⟨x, hx, rfl⟩
    obtain ⟨z, hz, heq⟩ := hc' ⟨x, hx, rfl⟩
    refine ⟨z, hz, ?_⟩
    change F.symm (c.chart z) = c.chart x
    rw [heq, ← hc x hx, F.symm_apply_apply]
  · rintro y ⟨x, hx, rfl⟩
    obtain ⟨z, hz, heq⟩ := hd' ⟨x, hx, rfl⟩
    refine ⟨z, hz, ?_⟩
    change F.symm (c.chart z) = d.chart x
    rw [heq, ← hd x hx, F.symm_apply_apply]

end BallPairPlacementContent

end DifferentialGeometry.Topology

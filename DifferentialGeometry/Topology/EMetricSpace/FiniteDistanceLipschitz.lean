module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.Basic

@[expose] public section

section

set_option autoImplicit false

open Filter

open scoped ENNReal NNReal Topology

namespace EMetric

variable {X : Type*} [PseudoEMetricSpace X]

theorem abs_toReal_edist_sub_le_of_edist_ne_top
    {x y p : X} (hxp : edist x p ≠ ⊤) (hyp : edist y p ≠ ⊤) :
    |(edist x p).toReal - (edist y p).toReal| ≤ (edist x y).toReal := by
  have hxy : edist x y ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨hxp, by simpa only [edist_comm p y] using hyp⟩) (edist_triangle x p y)
  have hfirst := ENNReal.toReal_le_add (edist_triangle x y p) hxy hyp
  have hsecond := ENNReal.toReal_le_add (edist_triangle y x p)
    (by simpa only [edist_comm y x] using hxy) hxp
  rw [edist_comm y x] at hsecond
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem ofReal_abs_toReal_edist_sub_le_of_edist_ne_top
    {x y p : X} (hxp : edist x p ≠ ⊤) (hyp : edist y p ≠ ⊤) :
    ENNReal.ofReal |(edist x p).toReal - (edist y p).toReal| ≤ edist x y :=
  (ENNReal.ofReal_le_ofReal
    (abs_toReal_edist_sub_le_of_edist_ne_top hxp hyp)).trans ENNReal.ofReal_toReal_le

theorem ofReal_abs_toReal_edist_excess_sub_le_of_edist_ne_top
    {x y p : X} (hxp : edist x p ≠ ⊤) (hyp : edist y p ≠ ⊤) (R : ℝ) :
    ENNReal.ofReal |max ((edist x p).toReal - R) 0 -
      max ((edist y p).toReal - R) 0| ≤ edist x y := by
  have hmax := abs_max_sub_max_le_abs ((edist x p).toReal - R)
    ((edist y p).toReal - R) 0
  have heq : ((edist x p).toReal - R) - ((edist y p).toReal - R) =
      (edist x p).toReal - (edist y p).toReal := by ring
  rw [heq] at hmax
  exact (ENNReal.ofReal_le_ofReal hmax).trans
    (ofReal_abs_toReal_edist_sub_le_of_edist_ne_top hxp hyp)

theorem lipschitzWith_toReal_edist_excess_comp
    {Z : Type*} [PseudoEMetricSpace Z] {U : Z → X} {L : ℝ≥0}
    (hU : LipschitzWith L U) (p : X) (hfin : ∀ z, edist (U z) p ≠ ⊤) (R : ℝ) :
    LipschitzWith L (fun z => max ((edist (U z) p).toReal - R) 0) := by
  intro z w
  rw [edist_dist, Real.dist_eq]
  exact (ofReal_abs_toReal_edist_excess_sub_le_of_edist_ne_top
    (hfin z) (hfin w) R).trans (hU z w)

theorem lipschitzWith_toReal_edist_comp
    {Z : Type*} [PseudoEMetricSpace Z] {U : Z → X} {L : ℝ≥0}
    (hU : LipschitzWith L U) (p : X) (hfin : ∀ z, edist (U z) p ≠ ⊤) :
    LipschitzWith L (fun z => (edist (U z) p).toReal) := by
  have h := lipschitzWith_toReal_edist_excess_comp (R := 0) hU p hfin
  simpa only [sub_zero, max_eq_left ENNReal.toReal_nonneg] using h


theorem tendsto_toReal_edist_of_tendsto_toReal_edist_of_tendsto_edist_zero
    {X : ℕ → Type*} [∀ n, PseudoEMetricSpace (X n)] {p x v : ∀ n, X n} {R : ℝ}
    (hpxfin : ∀ n, edist (p n) (x n) ≠ ⊤) (hxvfin : ∀ n, edist (x n) (v n) ≠ ⊤)
    (hpx : Tendsto (fun n => (edist (p n) (x n)).toReal) atTop (𝓝 R))
    (hxv : Tendsto (fun n => edist (x n) (v n)) atTop (𝓝 0)) :
    Tendsto (fun n => (edist (p n) (v n)).toReal) atTop (𝓝 R) := by
  have hfinite' (n) : edist (p n) (v n) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hpxfin n, hxvfin n⟩)
      (edist_triangle (p n) (x n) (v n))
  have hbound (n) : |(edist (p n) (v n)).toReal - (edist (p n) (x n)).toReal| ≤
      (edist (x n) (v n)).toReal := by
    have h := abs_toReal_edist_sub_le_of_edist_ne_top
      (x := v n) (y := x n) (p := p n)
      (by simpa only [edist_comm] using hfinite' n) (by simpa only [edist_comm] using hpxfin n)
    simpa only [edist_comm (v n) (p n), edist_comm (x n) (p n),
      edist_comm (v n) (x n)] using h
  have hxv0 : Tendsto (fun n => (edist (x n) (v n)).toReal) atTop (𝓝 0) := by
    have ht := (ENNReal.continuousAt_toReal (show (0 : ℝ≥0∞) ≠ ⊤ by simp)).tendsto.comp hxv
    change Tendsto (fun n => (edist (x n) (v n)).toReal) atTop
      (𝓝 (ENNReal.toReal 0)) at ht
    simpa using ht
  have habs : Tendsto (fun n => |(edist (p n) (v n)).toReal -
      (edist (p n) (x n)).toReal|) atTop (𝓝 0) :=
    squeeze_zero (fun n => abs_nonneg _) hbound hxv0
  have hneg : Tendsto (fun n => -|(edist (p n) (v n)).toReal -
      (edist (p n) (x n)).toReal|) atTop (𝓝 0) := by
    simpa only [neg_zero] using habs.neg
  have hdiff : Tendsto (fun n => (edist (p n) (v n)).toReal -
      (edist (p n) (x n)).toReal) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hneg habs
      (fun n => neg_abs_le _) (fun n => le_abs_self _)
  simpa only [sub_add_cancel, zero_add] using hdiff.add hpx

end EMetric

end

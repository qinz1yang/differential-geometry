module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal Topology

namespace DifferentialGeometry

theorem biLipschitzOn_of_quasiIsometry_geodesic
    {X Y : Type*} (dX : X → X → ℝ≥0∞) (dY : Y → Y → ℝ≥0∞)
    (hY_self : ∀ y : Y, dY y y = 0)
    (hY_tri : ∀ x y z : Y, dY x z ≤ dY x y + dY y z)
    (g : Y → X) {p : X} {y : Y} (hy : g y = p)
    {A B delta : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hdelta : 0 < delta) (hdelta_one : delta < 1)
    (gamma : ℝ → Y)
    (hcenter : dY y (gamma 0) ≤ ENNReal.ofReal B)
    (hsegment : ∀ s ∈ Icc (-A) A, ∀ r ∈ Icc (-A) A,
      dY (gamma s) (gamma r) = ENNReal.ofReal |s - r|)
    (hcmp : ∀ z w : Y, dY y z ≤ ENNReal.ofReal (A + B) →
      dY y w ≤ ENNReal.ofReal (A + B) →
      dX (g z) (g w) ≤ ENNReal.ofReal (1 + delta) * dY z w ∧
      dY z w ≤ ENNReal.ofReal (1 + delta) * dX (g z) (g w)) :
    dX p (g (gamma 0)) ≤ ENNReal.ofReal ((1 + delta) * B) ∧
      ∀ s ∈ Icc (-A) A, ∀ r ∈ Icc (-A) A,
        ENNReal.ofReal ((1 - delta) * |s - r|) ≤
          dX (g (gamma s)) (g (gamma r)) ∧
        dX (g (gamma s)) (g (gamma r)) ≤
          ENNReal.ofReal ((1 + delta) * |s - r|) := by
  let L : ℝ := 1 + delta
  have hLpos : 0 < L := add_pos zero_lt_one hdelta
  have hLone : 1 ≤ L := le_add_of_nonneg_right hdelta.le
  have hb : ∀ s ∈ Icc (-A) A, dY y (gamma s) ≤ ENNReal.ofReal (A + B) := by
    intro s hs
    calc
      dY y (gamma s) ≤ dY y (gamma 0) + dY (gamma 0) (gamma s) :=
        hY_tri y (gamma 0) (gamma s)
      _ ≤ ENNReal.ofReal B + ENNReal.ofReal A := by
        apply add_le_add hcenter
        rw [hsegment 0 ⟨neg_nonpos.mpr hA.le, hA.le⟩ s hs]
        simp only [zero_sub, abs_neg]
        exact ENNReal.ofReal_le_ofReal (abs_le.mpr hs)
      _ = ENNReal.ofReal (A + B) := by
        rw [← ENNReal.ofReal_add hB hA.le, add_comm]
  have hbase : dY y y ≤ ENNReal.ofReal (A + B) := by
    rw [hY_self]
    exact bot_le
  have hcenter' : dX p (g (gamma 0)) ≤ ENNReal.ofReal (L * B) := by
    have hc := (hcmp y (gamma 0) hbase (hb 0 ⟨neg_nonpos.mpr hA.le, hA.le⟩)).1
    rw [hy] at hc
    calc
      dX p (g (gamma 0)) ≤ ENNReal.ofReal L * dY y (gamma 0) := hc
      _ ≤ ENNReal.ofReal L * ENNReal.ofReal B :=
        mul_le_mul_right hcenter (ENNReal.ofReal L)
      _ = ENNReal.ofReal (L * B) := (ENNReal.ofReal_mul hLpos.le).symm
  refine ⟨by simpa only [L] using hcenter', ?_⟩
  intro s hs r hr
  have hpair := hcmp (gamma s) (gamma r) (hb s hs) (hb r hr)
  have hseg := hsegment s hs r hr
  have hupper : dX (g (gamma s)) (g (gamma r)) ≤
      ENNReal.ofReal (L * |s - r|) := by
    calc
      dX (g (gamma s)) (g (gamma r)) ≤
          ENNReal.ofReal L * dY (gamma s) (gamma r) := hpair.1
      _ = ENNReal.ofReal L * ENNReal.ofReal |s - r| := by rw [hseg]
      _ = ENNReal.ofReal (L * |s - r|) := (ENNReal.ofReal_mul hLpos.le).symm
  have hfinite : dX (g (gamma s)) (g (gamma r)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper
  have hreal : |s - r| ≤ L * (dX (g (gamma s)) (g (gamma r))).toReal := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite) hpair.2
    rw [hseg, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hLpos.le] at h
    exact h
  have hfactor : (1 - delta) * L ≤ 1 := by
    dsimp only [L]
    nlinarith [sq_nonneg delta]
  have hlower : (1 - delta) * |s - r| ≤
      (dX (g (gamma s)) (g (gamma r))).toReal := by
    calc
      (1 - delta) * |s - r| ≤ (1 - delta) * (L *
          (dX (g (gamma s)) (g (gamma r))).toReal) :=
        mul_le_mul_of_nonneg_left hreal (sub_nonneg.mpr hdelta_one.le)
      _ = ((1 - delta) * L) *
          (dX (g (gamma s)) (g (gamma r))).toReal := by ring
      _ ≤ 1 * (dX (g (gamma s)) (g (gamma r))).toReal :=
        mul_le_mul_of_nonneg_right hfactor ENNReal.toReal_nonneg
      _ = _ := one_mul _
  refine ⟨?_, by simpa only [L] using hupper⟩
  exact (ENNReal.ofReal_le_ofReal hlower).trans_eq (ENNReal.ofReal_toReal hfinite)

end DifferentialGeometry

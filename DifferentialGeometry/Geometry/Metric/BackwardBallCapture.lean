module

public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.EMetricSpace.Basic
public import Mathlib.Tactic.CategoryTheory.Map

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped ENNReal

namespace DifferentialGeometry.Geometry.Metric

structure BackwardMetricFamily (X : Type*) (δ ℓ : ℝ) where
  d : ℝ → X → X → ℝ≥0∞
  self : ∀ t x, d t x x = 0
  symm : ∀ t x y, d t x y = d t y x
  triangle : ∀ t x y z, d t x z ≤ d t x y + d t y z
  map : ℝ → ℝ → X → X
  map_self : ∀ s, map s s = id
  distortion : ∀ t s u v, t ≤ s →
    d t (map t s u) (map t s v) ≤ ENNReal.ofReal (Real.exp (δ * (s - t))) * d s u v
  capture : ∀ t s u z, t ≤ s → d t (map t s u) z <
      ENNReal.ofReal (Real.exp (δ * (s - t)) * ℓ) →
    ∃ u', d s u u' < ENNReal.ofReal ℓ ∧ map t s u' = z

theorem edist_le_add_of_backward_ball_capture {X : Type*} {δ ℓ D L ρ r : ℝ}
    (F : BackwardMetricFamily X δ ℓ) (hδ : 0 ≤ δ) {t σ : ℝ} (htσ : t ≤ σ)
    {p x y z : X}
    (hrel : ∀ w, F.d σ w y ≤ ENNReal.ofReal ρ →
      F.d t (F.map t σ p) (F.map t σ w) ≤ ENNReal.ofReal (D + L))
    (hx : F.d σ x y < ENNReal.ofReal r)
    (hrad : r + Real.exp (δ * (σ - t)) * ℓ ≤ ρ)
    (hz : F.d t (F.map t σ x) z < ENNReal.ofReal ℓ) :
    F.d t (F.map t σ p) z ≤ ENNReal.ofReal (D + L) := by
  have hℓ : 0 < ℓ := by
    by_contra h
    rw [not_lt] at h
    rw [ENNReal.ofReal_of_nonpos h] at hz
    exact ENNReal.not_lt_zero hz
  have hr : 0 < r := by
    by_contra h
    rw [not_lt] at h
    rw [ENNReal.ofReal_of_nonpos h] at hx
    exact ENNReal.not_lt_zero hx
  have hExp1 : 1 ≤ Real.exp (δ * (σ - t)) :=
    Real.one_le_exp (mul_nonneg hδ (sub_nonneg.mpr htσ))
  have hℓExp : ℓ ≤ Real.exp (δ * (σ - t)) * ℓ := by
    nlinarith [Real.exp_pos (δ * (σ - t))]
  have hlt : F.d t (F.map t σ x) z <
      ENNReal.ofReal (Real.exp (δ * (σ - t)) * ℓ) :=
    hz.trans_le (ENNReal.ofReal_le_ofReal hℓExp)
  obtain ⟨w, hw, hwz⟩ := F.capture t σ x z htσ hlt
  have hwx : F.d σ w x < ENNReal.ofReal ℓ := by
    rwa [F.symm σ x w] at hw
  have hwy : F.d σ w y ≤ ENNReal.ofReal ρ := by
    have htri : F.d σ w y ≤ F.d σ w x + F.d σ x y := F.triangle σ w x y
    have hsum : ENNReal.ofReal ℓ + ENNReal.ofReal r = ENNReal.ofReal (ℓ + r) :=
      (ENNReal.ofReal_add hℓ.le hr.le).symm
    have hlt : ENNReal.ofReal ℓ + ENNReal.ofReal r ≤ ENNReal.ofReal ρ := by
      rw [hsum]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact htri.trans ((add_le_add hwx.le hx.le).trans hlt)
  have h1 : F.d t (F.map t σ p) (F.map t σ w) ≤ ENNReal.ofReal (D + L) := hrel w hwy
  have h2 : F.d t (F.map t σ w) z = 0 := by
    rw [hwz, F.self]
  calc F.d t (F.map t σ p) z
      ≤ F.d t (F.map t σ p) (F.map t σ w) + F.d t (F.map t σ w) z :=
        F.triangle t _ _ _
    _ ≤ ENNReal.ofReal (D + L) + 0 := by rw [h2]; exact add_le_add h1 le_rfl
    _ = ENNReal.ofReal (D + L) := add_zero _

end DifferentialGeometry.Geometry.Metric

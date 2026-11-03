module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Basic.ENNReal.Basic

@[expose] public section

noncomputable section

open scoped ENNReal

namespace DifferentialGeometry.Geometry.Metric

theorem le_max_of_level_set_local_bound {X : Type*} [TopologicalSpace X]
    (d : X → X → ℝ≥0∞) (hself : ∀ x, d x x = 0)
    (hsymm : ∀ x y, d x y = d y x) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    {p : X} {ρ q K : ℝ} (hρ : 0 < ρ)
    (hconn : IsPathConnected {y | d p y < ENNReal.ofReal ρ})
    {f : X → ℝ} (hf : ContinuousOn f {y | d p y < ENNReal.ofReal ρ})
    (hp : f p ≤ q)
    (hlevel : ∀ y, d p y < ENNReal.ofReal ρ → f y = q →
      ∀ z, d y z < ENNReal.ofReal (2 * ρ) → f z ≤ K * q) :
    ∀ z, d p z < ENNReal.ofReal ρ → f z ≤ max q (K * q) := by
  intro z hz
  rcases le_or_gt (f z) q with hzq | hzq
  · exact hzq.trans (le_max_left _ _)
  have hpre : IsPreconnected {y | d p y < ENNReal.ofReal ρ} :=
    hconn.isConnected.isPreconnected
  have hpmem : p ∈ {y | d p y < ENNReal.ofReal ρ} := by
    change d p p < ENNReal.ofReal ρ
    rw [hself]
    exact ENNReal.ofReal_pos.mpr hρ
  obtain ⟨y, hy, hyq⟩ :=
    hpre.intermediate_value hpmem hz hf ⟨hp, hzq.le⟩
  have hzy : d y z < ENNReal.ofReal (2 * ρ) := by
    calc
      d y z ≤ d y p + d p z := htri y p z
      _ = d p y + d p z := by rw [hsymm y p]
      _ < ENNReal.ofReal ρ + ENNReal.ofReal ρ := ENNReal.add_lt_add hy hz
      _ = ENNReal.ofReal (2 * ρ) := by
        rw [two_mul, ENNReal.ofReal_add hρ.le hρ.le]
  exact (hlevel y hy hyq z hzy).trans (le_max_right _ _)

end DifferentialGeometry.Geometry.Metric

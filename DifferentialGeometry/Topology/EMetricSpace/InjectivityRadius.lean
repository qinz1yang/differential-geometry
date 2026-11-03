module

public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Set.Operations
public import Mathlib.Topology.EMetricSpace.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped ENNReal

namespace DifferentialGeometry

def radialInjRadiusSet {E M : Type*} [NormedAddCommGroup E] (f : E → M) : Set ℝ≥0∞ :=
  {r | InjOn f (Metric.eball (0 : E) r)}

def radialInjRadius {E M : Type*} [NormedAddCommGroup E] (f : E → M) : ℝ≥0∞ :=
  sSup (radialInjRadiusSet f)

theorem mem_radialInjRadiusSet_iff {E M : Type*} [NormedAddCommGroup E] {f : E → M}
    {r : ℝ≥0∞} :
    r ∈ radialInjRadiusSet f ↔ InjOn f (Metric.eball (0 : E) r) := Iff.rfl

theorem radialInjRadiusSet_downward_closed {E M : Type*} [NormedAddCommGroup E] {f : E → M}
    {r r' : ℝ≥0∞} (h : r' ≤ r) (hr : r ∈ radialInjRadiusSet f) :
    r' ∈ radialInjRadiusSet f :=
  hr.mono (Metric.eball_subset_eball h)

theorem zero_mem_radialInjRadiusSet {E M : Type*} [NormedAddCommGroup E] (f : E → M) :
    (0 : ℝ≥0∞) ∈ radialInjRadiusSet f := by
  classical
  rw [mem_radialInjRadiusSet_iff, Metric.eball_zero]
  exact Set.injOn_empty _

theorem le_radialInjRadius {E M : Type*} [NormedAddCommGroup E] {f : E → M}
    {r : ℝ≥0∞} (hr : r ∈ radialInjRadiusSet f) :
    r ≤ radialInjRadius f :=
  le_sSup hr

theorem injOn_eball_of_lt_radialInjRadius {E M : Type*} [NormedAddCommGroup E] {f : E → M}
    {r : ℝ≥0∞} (hr : r < radialInjRadius f) :
    InjOn f (Metric.eball (0 : E) r) := by
  classical
  rcases lt_sSup_iff.mp hr with ⟨r', hr'_mem, hr_lt_r'⟩
  exact hr'_mem.mono (Metric.eball_subset_eball hr_lt_r'.le)

end DifferentialGeometry

end

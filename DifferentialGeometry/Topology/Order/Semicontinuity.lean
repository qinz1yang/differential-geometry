module

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Order.LeftRight
public import Mathlib.Topology.Order.WithTop
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Lift

@[expose] public section

open Set Filter
open scoped Topology

namespace WithTop

theorem lowerSemicontinuousAt_of_continuousWithinAt_Iic_of_monotone_add
    {α : Type*} [TopologicalSpace α] [LinearOrder α]
    {f : α → WithTop ℝ} {g : α → ℝ} {a : α}
    (hmono : Monotone (fun x => f x + (g x : WithTop ℝ)))
    (hleft : ContinuousWithinAt f (Iic a) a) (hg : ContinuousAt g a) :
    LowerSemicontinuousAt f a := by
  intro y hy
  have hleft' := hleft.lowerSemicontinuousWithinAt y hy
  have hyTop : y ≠ ⊤ := ne_top_of_lt hy
  lift y to ℝ using hyTop with y hyval
  obtain ⟨z, hyz, hzf⟩ := exists_between hy
  have hzTop : z ≠ ⊤ := ne_top_of_lt hzf
  lift z to ℝ using hzTop with z hzval
  have hyz' : y < z := WithTop.coe_lt_coe.mp hyz
  have hnear : ∀ᶠ x in 𝓝 a, g x < g a + (z - y) :=
    hg.eventually_lt_const (by linarith)
  have hright : ∀ᶠ x in 𝓝[≥] a, (y : WithTop ℝ) < f x := by
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hax
    by_cases hfx : f x = ⊤
    · rw [hfx]
      exact WithTop.coe_lt_top y
    · lift f x to ℝ using hfx with m hm
      have hbound := hmono hax
      change f a + (g a : WithTop ℝ) ≤ f x + (g x : WithTop ℝ) at hbound
      rw [← hm] at hbound
      by_contra hnot
      have hmy : m ≤ y := WithTop.coe_le_coe.mp (not_lt.mp hnot)
      have hzm : m + g x < z + g a := by linarith
      have hmid : (m : WithTop ℝ) + (g x : WithTop ℝ) <
          (z : WithTop ℝ) + (g a : WithTop ℝ) := by
        simpa only [← WithTop.coe_add] using WithTop.coe_lt_coe.mpr hzm
      have hlast : (z : WithTop ℝ) + (g a : WithTop ℝ) < f a + (g a : WithTop ℝ) := by
        exact WithTop.add_lt_add_right WithTop.coe_ne_top hzf
      exact (not_lt_of_ge hbound) (hmid.trans hlast)
  rw [← nhdsLE_sup_nhdsGE a]
  exact Filter.eventually_sup.mpr ⟨hleft', hright⟩

end WithTop

variable {X K : Type*} [TopologicalSpace X] [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] {f g : X → K} {x : X}

theorem LowerSemicontinuousAt.mul_continuousAt_of_pos
    (hf : LowerSemicontinuousAt f x) (hg : ContinuousAt g x) (hpos : 0 < g x) :
    LowerSemicontinuousAt (fun y => f y * g y) x := by
  intro a ha
  obtain ⟨c, hac, hcf⟩ := exists_between ((div_lt_iff₀ hpos).mpr ha)
  have hacg : a < c * g x := (div_lt_iff₀ hpos).mp hac
  have hcg : ContinuousAt (fun y => c * g y) x := continuousAt_const.mul hg
  filter_upwards [hf c hcf, hg.eventually (Ioi_mem_nhds hpos),
    hcg.eventually (Ioi_mem_nhds hacg)] with y hfy hgy hcy
  exact hcy.trans (mul_lt_mul_of_pos_right hfy hgy)

namespace DifferentialGeometry.Topology

theorem lowerSemicontinuous_positive_affine_map
    {X : Type*} [TopologicalSpace X]
    (f : X → WithTop ℝ) (hf : LowerSemicontinuous f)
    (c d : X → ℝ) (hc : Continuous c) (hd : Continuous d) (hcpos : ∀ x, 0 < c x) :
    LowerSemicontinuous (fun x => WithTop.map (fun y : ℝ => c x * y + d x) (f x)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro bound
  cases bound using WithTop.recTopCoe with
  | top => simpa only [Iic_top, preimage_univ] using isClosed_univ
  | coe bound =>
    have hepi : IsClosed {z : X × WithTop ℝ | f z.1 ≤ z.2} :=
      lowerSemicontinuous_iff_isClosed_epigraph.mp hf
    have hbound : Continuous (fun x => (bound - d x) / c x) :=
      (continuous_const.sub hd).div hc (fun x => (hcpos x).ne')
    convert hepi.preimage (continuous_id.prodMk (WithTop.continuous_coe.comp hbound)) using 1
    ext x
    change WithTop.map (fun y : ℝ => c x * y + d x) (f x) ≤ (bound : WithTop ℝ) ↔
      f x ≤ (((bound - d x) / c x : ℝ) : WithTop ℝ)
    cases f x using WithTop.recTopCoe with
    | top => simp only [WithTop.map_top, WithTop.not_top_le_coe]
    | coe y =>
      simp only [WithTop.map_coe, WithTop.coe_le_coe]
      rw [le_div_iff₀ (hcpos x)]
      constructor <;> intro h <;> nlinarith only [h]

end DifferentialGeometry.Topology

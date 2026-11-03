module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

noncomputable section

open Function ContinuousMap

namespace Function

theorem Periodic.uniformContinuous {Y : Type*} [UniformSpace Y] {f : ℝ → Y} {c : ℝ}
    (hc : c ≠ 0) (hf : Continuous f) (hp : Periodic f c) : UniformContinuous f := by
  let g : ℝ → Y := fun t => f (c * t)
  have hg : Continuous g := hf.comp (continuous_const.mul continuous_id)
  have hgp : Periodic g 1 := by
    intro t
    change f (c * (t + 1)) = f (c * t)
    rw [show c * (t + 1) = c * t + c by ring]
    exact hp (c * t)
  have hgu : UniformContinuous g := by
    let gbar : C(UnitAddCircle, Y) := ⟨hgp.lift, hg.quotient_liftOn' _⟩
    have hbar := CompactSpace.uniformContinuous_of_continuous gbar.continuous
    exact hbar.comp (AddSubgroup.zmultiples (1 : ℝ)).normedMk.uniformContinuous
  have hscale : UniformContinuous (fun t : ℝ => t / c) := by
    simpa only [div_eq_mul_inv, mul_comm] using
      (Real.uniformContinuous_const_mul (x := c⁻¹))
  have hcomp : UniformContinuous (fun t : ℝ => g (t / c)) := hgu.comp hscale
  convert hcomp using 1
  ext t
  change f t = f (c * (t / c))
  rw [mul_div_cancel₀ t hc]

end Function

end

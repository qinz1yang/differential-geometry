module

public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Topology.Order.Compact
public import DifferentialGeometry.Topology.Compactness.PeriodicImage

@[expose] public section

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Function.Periodic.deriv {f : ℝ → E} {c : ℝ} (hf : Function.Periodic f c) :
    Function.Periodic (_root_.deriv f) c := by
  intro x
  rw [← deriv_comp_add_const]
  exact congrArg (fun g : ℝ → E => _root_.deriv g x) (funext hf)

namespace DifferentialGeometry.Analysis.Parabolic

theorem isCompact_image_firstJet_of_periodic
    {u : ℝ → ℝ → E} {s v : ℝ}
    (hper : ∀ x t, u (x + 1) t = u x t)
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc s v))
    (hDu : ContinuousOn (fun p : ℝ × ℝ => deriv (fun y => u y p.2) p.1)
      (Icc 0 1 ×ˢ Icc s v)) :
    IsCompact ((fun p : ℝ × ℝ => (p.2, u p.1 p.2, deriv (fun y => u y p.2) p.1)) ''
      (univ ×ˢ Icc s v)) := by
  exact DifferentialGeometry.Topology.isCompact_image_of_periodic
    (Φ := fun x t => (t, u x t, deriv (fun y => u y t) x))
    (fun x t => by
      rw [hper,
        (show Function.Periodic (fun z => u z t) 1 from fun z => hper z t).deriv x])
    (continuousOn_snd.prodMk (hu.prodMk hDu))

end DifferentialGeometry.Analysis.Parabolic

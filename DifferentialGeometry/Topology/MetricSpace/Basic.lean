module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.Topology

theorem isOpen_sep_of {V S : Set ℂ} (hV : IsOpen V) (hVB : V ⊆ Metric.ball 0 1)
    (hS : IsOpen (Metric.ball 0 1 ∩ S)) : IsOpen (V ∩ S) := by
  have e : V ∩ S = V ∩ (Metric.ball 0 1 ∩ S) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, hVB h1, h2⟩
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
  rw [e]
  exact hV.inter hS

theorem isOpen_ball_inter_inter {S T : Set ℂ} (hS : IsOpen (Metric.ball (0 : ℂ) 1 ∩ S))
    (hT : IsOpen (Metric.ball (0 : ℂ) 1 ∩ T)) : IsOpen (Metric.ball (0 : ℂ) 1 ∩ (S ∩ T)) := by
  have e : Metric.ball (0 : ℂ) 1 ∩ (S ∩ T) =
      (Metric.ball (0 : ℂ) 1 ∩ S) ∩ (Metric.ball (0 : ℂ) 1 ∩ T) := by
    ext z
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h1, h3⟩
    · rintro ⟨⟨h1, h2⟩, -, h3⟩; exact ⟨h1, h2, h3⟩
  rw [e]
  exact hS.inter hT

theorem isOpen_ball_inter_of {S : Set ℂ} (hS : IsOpen S) : IsOpen (Metric.ball (0 : ℂ) 1 ∩ S) :=
  Metric.isOpen_ball.inter hS

end DifferentialGeometry.Topology

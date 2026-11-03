module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.Basic

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

theorem continuous_quasilinearSecondOrderMap
    {X T H0 H1 H2 : Type*}
    [TopologicalSpace X] [TopologicalSpace T]
    [NormedAddCommGroup H0] [NormedSpace ℝ H0]
    [NormedAddCommGroup H1] [NormedSpace ℝ H1]
    [NormedAddCommGroup H2] [NormedSpace ℝ H2]
    (c : H1 → C(T, ℝ)) (hc : Continuous c)
    (R : ℝ → H2 → H1 → H0)
    (hR : Continuous fun p : ℝ × H2 × H1 => R p.1 p.2.1 p.2.2)
    (mul : C(T, ℝ) → H0 → H0)
    (hmul : Continuous fun p : C(T, ℝ) × H0 => mul p.1 p.2)
    (D : X → H1) (hD : Continuous D)
    (Q : X → H0) (hQ : Continuous Q)
    (t : X → ℝ) (ht : Continuous t)
    (u : X → H2) (hu : Continuous u) :
    Continuous fun x => mul (c (D x)) (Q x) + R (t x) (u x) (D x) := by
  have hterm : Continuous fun x => mul (c (D x)) (Q x) :=
    hmul.comp ((hc.comp hD).prodMk hQ)
  have hreact : Continuous fun x => R (t x) (u x) (D x) :=
    hR.comp (ht.prodMk (hu.prodMk hD))
  exact hterm.add hreact

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

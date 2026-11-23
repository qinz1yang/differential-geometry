module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

open Filter Set
open scoped Topology

structure AdmissiblePinchingFunction (Phi : Real → Real) : Prop where
  contDiff : ContDiff Real 1 Phi
  pos : ∀ s : Real, 0 < Phi s
  mono : Monotone Phi
  quotientAntitoneOn : AntitoneOn (fun s : Real => Phi s / s) (Set.Ioi 0)
  quotientTendsto : Tendsto (fun s : Real => Phi s / s) atTop (nhds 0)

def rescalePinchingFunction (Q : Real) (Phi : Real → Real) : Real → Real :=
  fun u => Q⁻¹ * Phi (Q * u)

end DifferentialGeometry.Analysis

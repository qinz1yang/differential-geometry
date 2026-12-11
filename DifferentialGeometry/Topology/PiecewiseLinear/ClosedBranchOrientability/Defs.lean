/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuan Liao
-/
module

public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.Basic

@[expose] public section

namespace DifferentialGeometry.Topology.PiecewiseLinear

structure SheetExchangeData (E : Type*) where
  u : E → E
  g : loopCircle → E
  α : ℝ
  β : ℝ
  γ : ℝ
  δ : ℝ

namespace SheetExchangeData

variable {E : Type*}

def FirstLtSecond (d : SheetExchangeData E) : Prop := d.α < d.β

def SecondLtThird (d : SheetExchangeData E) : Prop := d.β < d.γ

def ThirdLtFourth (d : SheetExchangeData E) : Prop := d.γ < d.δ

def FourthLtFirstAddOne (d : SheetExchangeData E) : Prop := d.δ < d.α + 1

def FirstMapsToSecondOrFourth (d : SheetExchangeData E) : Prop :=
  d.u (d.g (d.α : loopCircle)) = d.g (d.β : loopCircle) ∨
    d.u (d.g (d.α : loopCircle)) = d.g (d.δ : loopCircle)

def SecondMapsToFirstOrThird (d : SheetExchangeData E) : Prop :=
  d.u (d.g (d.β : loopCircle)) = d.g (d.α : loopCircle) ∨
    d.u (d.g (d.β : loopCircle)) = d.g (d.γ : loopCircle)

def ThirdMapsToSecondOrFourth (d : SheetExchangeData E) : Prop :=
  d.u (d.g (d.γ : loopCircle)) = d.g (d.β : loopCircle) ∨
    d.u (d.g (d.γ : loopCircle)) = d.g (d.δ : loopCircle)

def FourthMapsToFirstOrThird (d : SheetExchangeData E) : Prop :=
  d.u (d.g (d.δ : loopCircle)) = d.g (d.α : loopCircle) ∨
    d.u (d.g (d.δ : loopCircle)) = d.g (d.γ : loopCircle)

def FirstImageNeThirdImage (d : SheetExchangeData E) : Prop :=
  d.u (d.g (d.α : loopCircle)) ≠ d.u (d.g (d.γ : loopCircle))

def SecondImageNeFourthImage (d : SheetExchangeData E) : Prop :=
  d.u (d.g (d.β : loopCircle)) ≠ d.u (d.g (d.δ : loopCircle))

end SheetExchangeData

end DifferentialGeometry.Topology.PiecewiseLinear

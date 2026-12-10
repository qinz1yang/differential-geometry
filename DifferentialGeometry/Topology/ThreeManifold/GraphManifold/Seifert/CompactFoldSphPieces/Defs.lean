module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldSphCornerThree
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldSphCornerTwo
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldSphGerms

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex Set Filter
open scoped ComplexConjugate ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactShape



variable {σ : CompactShape}

def sphScale (σ : CompactShape) : ℝ :=
  σ.sphTau 0 * σ.sphTau 1 * σ.sphTau 2 *
    (Real.sin σ.θ₁ * Real.sin σ.θ₂ * Real.sin σ.θ₃) / 16

def sphLensWidth (σ : CompactShape) : ℝ := σ.sphScale / 16

def sphSwitchTop (σ : CompactShape) : ℝ := σ.sphScale / 8

def sphCornerShrink (σ : CompactShape) : ℝ := σ.sphScale / 256

def sphCornerRad (σ : CompactShape) (j : Fin 3) : ℝ :=
  (σ.sphTau j - σ.sphCornerShrink) / (1 + σ.sphTau j * σ.sphCornerShrink)

def sphInnerScale (σ : CompactShape) : ℝ := min (σ.sphTau 0) (σ.sphTau 1)

def sphGermRadius (σ : CompactShape) : ℝ := σ.sphInnerScale / 8

def sphBlendStart (σ : CompactShape) : ℝ := 3 * σ.sphInnerScale / 8

def sphBlendEnd (σ : CompactShape) : ℝ := σ.sphInnerScale / 2

def sphOuterGermRadius (σ : CompactShape) : ℝ := σ.sphTau 2 / 20

def sphOuterBlendStart (σ : CompactShape) : ℝ := σ.sphTau 2 / 10

def sphOuterBlendEnd (σ : CompactShape) : ℝ := σ.sphTau 2 / 5

def sphCoreCenter (σ : CompactShape) : ℂ := (σ.sphTau 1 : ℂ) + ((σ.sphScale / 2 : ℝ) : ℂ) * I

def sphCoreRadius (σ : CompactShape) : ℝ := σ.sphScale / 2 - σ.sphLensWidth / 2

def sphCoreMargin (σ : CompactShape) : ℝ := σ.sphLensWidth / 8

def sphFoldCornerOne (σ : CompactShape) : ℂ → ℂ :=
  σ.sphCornerOne σ.sphBlendStart σ.sphBlendEnd σ.sphLensWidth σ.sphSwitchTop

def sphFoldCornerTwo (σ : CompactShape) : ℂ → ℂ :=
  σ.sphCornerTwo σ.sphBlendStart σ.sphBlendEnd σ.sphLensWidth σ.sphSwitchTop

def sphFoldCornerThree (σ : CompactShape) : ℂ → ℂ :=
  σ.sphCornerThree σ.sphOuterBlendStart σ.sphOuterBlendEnd 1 σ.sphCornerShrink

def sphFoldBlend (σ : CompactShape) : ℂ → ℝ := σ.sphBlendThree 1 σ.sphCornerShrink

def sphPreFold (σ : CompactShape) (z : ℂ) : ℂ :=
  if ‖σ.rotOne z‖ < σ.sphGermRadius then σ.sphApexOne z
  else if ‖σ.rotTwo z‖ < σ.sphGermRadius then σ.sphApexTwo z
  else if ‖z‖ < σ.sphOuterGermRadius then DifferentialGeometry.Geometry.Euclidean.compactOuterGerm σ.p₃ z
  else if ‖σ.rotOne z‖ < σ.sphCornerRad 0 then σ.sphFoldCornerOne z
  else if ‖σ.rotTwo z‖ < σ.sphCornerRad 1 then σ.sphFoldCornerTwo z
  else if |σ.sphSideTwo z| < σ.sphLensWidth then σ.sphBridgeTwo z
  else σ.sphFoldCornerThree z

def sphInCore (σ : CompactShape) (z : ℂ) : Prop :=
  ‖σ.rotTwo z - σ.sphCoreCenter‖ < σ.sphCoreRadius - σ.sphCoreMargin



end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactShape

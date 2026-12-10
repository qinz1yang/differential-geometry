module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldHypCorners

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex Set Filter
open scoped ComplexConjugate ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert



structure HypLayout where
  g : ℝ
  a : ℝ
  b : ℝ
  e : ℝ
  β : ℝ
  β' : ℝ
  g₃ : ℝ
  a₃ : ℝ
  b₃ : ℝ

variable (σ : CompactShape)

def hypPreFold (L : HypLayout) (z : ℂ) : ℂ :=
  if CompactFoldHypRadii.hd σ 0 z < L.g then 3 / 2 + σ.rotOne z ^ σ.p₁ / 2
  else if CompactFoldHypRadii.hd σ 1 z < L.g then -(3 / 2) + σ.rotTwo z ^ σ.p₂ / 2
  else if ‖z‖ < L.g₃ then DifferentialGeometry.Geometry.Euclidean.compactOuterGerm σ.p₃ z
  else if CompactFoldHypRadii.canon σ 0 z < -L.e then cornerOne σ L.a L.b L.β L.β' z
  else if CompactFoldHypRadii.canon σ 1 z < -L.e then cornerTwo σ L.a L.b L.β L.β' z
  else if |lensCoord σ z| < L.β then CompactFoldHypBridges.bridgeTwo σ z
  else cornerThree σ L.a₃ L.b₃ 1 L.e z



end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

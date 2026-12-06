/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.PiecewiseAffine
public import DifferentialGeometry.Topology.PiecewiseLinear.Polyhedron

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

def blockBox (r tlo : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | |p.1| ≤ r ∧ |p.2.1| ≤ r ∧ p.2.2 ∈ Icc tlo r}

def blockHalfPlane (tlo : ℝ) : Set (ℝ × ℝ) :=
  {p | tlo = 0 → 0 ≤ p.2}

section Ambient

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

def chartBlock (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) (r tlo : ℝ) : Set M :=
  ec.source ∩ ⇑ec ⁻¹' (⇑A ⁻¹' blockBox r tlo)

noncomputable def innerChartBlock (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) (r tlo : ℝ) : Set M :=
  chartBlock ec A (r / 2) (tlo / 2)

noncomputable def blockSheetProjA (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) (f : EuclideanSpace ℝ (Fin 2) → M) :
    EuclideanSpace ℝ (Fin 2) → ℝ × ℝ :=
  fun x => ((A (ec (f x))).2.1, (A (ec (f x))).2.2)

noncomputable def blockSheetProjB (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) (f : EuclideanSpace ℝ (Fin 2) → M) :
    EuclideanSpace ℝ (Fin 2) → ℝ × ℝ :=
  fun x => ((A (ec (f x))).1, (A (ec (f x))).2.2)

structure StableCrossingBlockData (M : Type u) [TopologicalSpace M] where
  f : EuclideanSpace ℝ (Fin 2) → M
  S : Set (EuclideanSpace ℝ (Fin 2))
  ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))
  ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ
  BdM : Set M
  A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ
  r : ℝ
  tlo : ℝ
  sheetA : Set (EuclideanSpace ℝ (Fin 2))
  sheetB : Set (EuclideanSpace ℝ (Fin 2))
  a : ℝ × ℝ → ℝ
  b : ℝ × ℝ → ℝ
  La : ℝ
  Lb : ℝ
  η : ℝ

namespace StableCrossingBlockData

variable {M : Type u} [TopologicalSpace M]

def radiusPositive (d : StableCrossingBlockData M) : Prop := 0 < d.r

def marginPositive (d : StableCrossingBlockData M) : Prop := 0 < d.η

def lipschitzConstantANonneg (d : StableCrossingBlockData M) : Prop := 0 ≤ d.La

def lipschitzConstantBNonneg (d : StableCrossingBlockData M) : Prop := 0 ≤ d.Lb

def lipschitzProductLe (d : StableCrossingBlockData M) : Prop := d.La * d.Lb ≤ 1 - d.η

def isCompactClosureChartBlock (d : StableCrossingBlockData M) : Prop :=
  IsCompact (closure (chartBlock d.ec d.A d.r d.tlo))

def closureChartBlockSubsetSource (d : StableCrossingBlockData M) : Prop :=
  closure (chartBlock d.ec d.A d.r d.tlo) ⊆ d.ec.source

def boundaryCase (d : StableCrossingBlockData M) : Prop :=
  (d.tlo = -d.r ∧ Disjoint (chartBlock d.ec d.A d.r d.tlo) d.BdM) ∨
    (d.tlo = 0 ∧ (∀ z, (d.A z).2.2 = d.ℓ z) ∧
      ∀ x ∈ d.sheetA ∪ d.sheetB, (x ∈ frontier d.S ↔ (d.A (d.ec (d.f x))).2.2 = 0))

def interPreimageChartBlock (d : StableCrossingBlockData M) : Prop :=
  d.S ∩ d.f ⁻¹' chartBlock d.ec d.A d.r d.tlo = d.sheetA ∪ d.sheetB

def disjointSheets (d : StableCrossingBlockData M) : Prop := Disjoint d.sheetA d.sheetB

def sheetAGraph (d : StableCrossingBlockData M) : Prop :=
  ∀ x ∈ d.sheetA, (d.A (d.ec (d.f x))).1 = d.a ((d.A (d.ec (d.f x))).2.1, (d.A (d.ec (d.f x))).2.2)

def sheetBGraph (d : StableCrossingBlockData M) : Prop :=
  ∀ x ∈ d.sheetB, (d.A (d.ec (d.f x))).2.1 = d.b ((d.A (d.ec (d.f x))).1, (d.A (d.ec (d.f x))).2.2)

def sheetAIsPLHomeomorphOn (d : StableCrossingBlockData M) : Prop :=
  IsPLHomeomorphOn (blockSheetProjA d.ec d.A d.f) d.sheetA (blockSheetProjA d.ec d.A d.f '' d.sheetA)

def sheetBIsPLHomeomorphOn (d : StableCrossingBlockData M) : Prop :=
  IsPLHomeomorphOn (blockSheetProjB d.ec d.A d.f) d.sheetB (blockSheetProjB d.ec d.A d.f '' d.sheetB)

def sheetAMemNhds (d : StableCrossingBlockData M) : Prop :=
  ∀ x ∈ d.sheetA, d.f x ∈ innerChartBlock d.ec d.A d.r d.tlo → d.sheetA ∈ 𝓝[d.S] x ∧
    blockSheetProjA d.ec d.A d.f '' d.sheetA ∈ 𝓝[blockHalfPlane d.tlo] (blockSheetProjA d.ec d.A d.f x)

def sheetBMemNhds (d : StableCrossingBlockData M) : Prop :=
  ∀ x ∈ d.sheetB, d.f x ∈ innerChartBlock d.ec d.A d.r d.tlo → d.sheetB ∈ 𝓝[d.S] x ∧
    blockSheetProjB d.ec d.A d.f '' d.sheetB ∈ 𝓝[blockHalfPlane d.tlo] (blockSheetProjB d.ec d.A d.f x)

def sheetALipschitz (d : StableCrossingBlockData M) : Prop :=
  ∀ v v' t : ℝ, |d.a (v, t) - d.a (v', t)| ≤ d.La * |v - v'|

def sheetBLipschitz (d : StableCrossingBlockData M) : Prop :=
  ∀ u u' t : ℝ, |d.b (u, t) - d.b (u', t)| ≤ d.Lb * |u - u'|

def sheetAPiecewiseAffine (d : StableCrossingBlockData M) : Prop := IsPiecewiseAffineOn d.a univ

def sheetBPiecewiseAffine (d : StableCrossingBlockData M) : Prop := IsPiecewiseAffineOn d.b univ

end StableCrossingBlockData

end Ambient

end DifferentialGeometry.Topology.PiecewiseLinear

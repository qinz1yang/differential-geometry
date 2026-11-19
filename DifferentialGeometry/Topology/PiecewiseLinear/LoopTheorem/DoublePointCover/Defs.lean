/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Topology.SeparatedMap

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

structure DoublePointSheets {X Y : Type*} (f : X → Y) (P : Set X) (y : Y) where
  a : X
  b : X
  A : Set X
  B : Set X

namespace DoublePointSheets

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {f : X → Y} {P : Set X} {y : Y}

def memA (d : DoublePointSheets f P y) : Prop :=
  d.a ∈ d.A

def memB (d : DoublePointSheets f P y) : Prop :=
  d.b ∈ d.B

def mapsToA (d : DoublePointSheets f P y) : Prop :=
  f d.a = y

def mapsToB (d : DoublePointSheets f P y) : Prop :=
  f d.b = y

def subsetA (d : DoublePointSheets f P y) : Prop :=
  d.A ⊆ P

def subsetB (d : DoublePointSheets f P y) : Prop :=
  d.B ⊆ P

def disjointSheets (d : DoublePointSheets f P y) : Prop :=
  Disjoint d.A d.B

def nhdsA (d : DoublePointSheets f P y) : Prop :=
  d.A ∈ nhdsWithin d.a P

def nhdsB (d : DoublePointSheets f P y) : Prop :=
  d.B ∈ nhdsWithin d.b P

def embeddingA (d : DoublePointSheets f P y) : Prop :=
  IsEmbedding (d.A.domRestrict f)

def embeddingB (d : DoublePointSheets f P y) : Prop :=
  IsEmbedding (d.B.domRestrict f)

def coverNear (d : DoublePointSheets f P y) : Prop :=
  ∀ᶠ z in nhds y, P ∩ f ⁻¹' {z} ⊆ d.A ∪ d.B

end DoublePointSheets

def HasDoublePointSheetsAt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (P : Set X) (y : Y) : Prop :=
  ∃ (a b : X) (A B : Set X),
    (⟨a, b, A, B⟩ : DoublePointSheets f P y).memA ∧
      (⟨a, b, A, B⟩ : DoublePointSheets f P y).memB ∧
      (⟨a, b, A, B⟩ : DoublePointSheets f P y).mapsToA ∧
      (⟨a, b, A, B⟩ : DoublePointSheets f P y).mapsToB ∧
      (⟨a, b, A, B⟩ : DoublePointSheets f P y).subsetA ∧
      (⟨a, b, A, B⟩ : DoublePointSheets f P y).subsetB ∧
      (⟨a, b, A, B⟩ : DoublePointSheets f P y).disjointSheets ∧
      (⟨a, b, A, B⟩ : DoublePointSheets f P y).nhdsA ∧
      (⟨a, b, A, B⟩ : DoublePointSheets f P y).nhdsB ∧
      (⟨a, b, A, B⟩ : DoublePointSheets f P y).embeddingA ∧
      (⟨a, b, A, B⟩ : DoublePointSheets f P y).embeddingB ∧
      (⟨a, b, A, B⟩ : DoublePointSheets f P y).coverNear

theorem hasDoublePointSheetsAt_iff_exists_sheets
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {P : Set X} {y : Y} :
    HasDoublePointSheetsAt f P y ↔
      ∃ d : DoublePointSheets f P y,
        d.memA ∧ d.memB ∧ d.mapsToA ∧ d.mapsToB ∧ d.subsetA ∧ d.subsetB ∧
          d.disjointSheets ∧ d.nhdsA ∧ d.nhdsB ∧ d.embeddingA ∧ d.embeddingB ∧
            d.coverNear := by
  constructor
  · rintro ⟨a, b, A, B, hmemA, hmemB, hmapsToA, hmapsToB, hsubsetA, hsubsetB, hdisjointSheets,
      hnhdsA, hnhdsB, hembeddingA, hembeddingB, hcoverNear⟩
    exact ⟨⟨a, b, A, B⟩, hmemA, hmemB, hmapsToA, hmapsToB, hsubsetA, hsubsetB, hdisjointSheets,
      hnhdsA, hnhdsB, hembeddingA, hembeddingB, hcoverNear⟩
  · rintro ⟨d, hmemA, hmemB, hmapsToA, hmapsToB, hsubsetA, hsubsetB, hdisjointSheets,
      hnhdsA, hnhdsB, hembeddingA, hembeddingB, hcoverNear⟩
    exact ⟨d.a, d.b, d.A, d.B, hmemA, hmemB, hmapsToA, hmapsToB, hsubsetA, hsubsetB,
      hdisjointSheets, hnhdsA, hnhdsB, hembeddingA, hembeddingB, hcoverNear⟩

end DifferentialGeometry.Topology.PiecewiseLinear

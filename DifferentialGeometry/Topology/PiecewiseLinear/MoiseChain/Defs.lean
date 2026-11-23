/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Connected.Separation
public import DifferentialGeometry.Topology.Connected.TwoSided
public import DifferentialGeometry.Topology.PiecewiseLinear.CombinatorialSolidTorus
public import DifferentialGeometry.Topology.PiecewiseLinear.ComponentComplex
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalDiagram
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.LemmaThree
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldApproximation
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedralGraph
public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.Basic
public import DifferentialGeometry.Topology.PiecewiseLinear.Combinatorial
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSimplicialApproximationTopology

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace PLGraphEmbeddingApproximation

namespace Component

abbrev facesFinite (T : Geometry.SimplicialComplex ℝ E3) : Prop :=
  T.faces.Finite

abbrev isSubdivision (L L' : Geometry.SimplicialComplex ℝ E3) : Prop :=
  IsSubdivision L' L

abbrev facesSubset (T L' : Geometry.SimplicialComplex ℝ E3) : Prop :=
  L'.faces ⊆ T.faces

abbrev isManifold (T : Geometry.SimplicialComplex ℝ E3) : Prop :=
  IsCombinatorialManifoldWithBoundary 3 T

abbrev space_mem_nhdsSet (X : Set E3) (T : Geometry.SimplicialComplex ℝ E3) : Prop :=
  T.space ∈ nhdsSet X

abbrev derivedIsManifold (T L' : Geometry.SimplicialComplex ℝ E3) : Prop :=
  IsCombinatorialManifoldWithBoundary 3 (derivedNeighborhood T L')

abbrev derivedSpace_mem_nhdsSet (X : Set E3)
    (T L' : Geometry.SimplicialComplex ℝ E3) : Prop :=
  (derivedNeighborhood T L').space ∈ nhdsSet X

abbrev derivedSpace_subset (U : Set E3) (T L' : Geometry.SimplicialComplex ℝ E3) : Prop :=
  (derivedNeighborhood T L').space ⊆ U

abbrev isPLHomeomorphOn (T L' : Geometry.SimplicialComplex ℝ E3) (f : E3 → E3) : Prop :=
  IsPLHomeomorphOn f (derivedNeighborhood T L').space
    (f '' (derivedNeighborhood T L').space)

abbrev image_mem_nhdsSet (X : Set E3) (h : E3 → E3)
    (T L' : Geometry.SimplicialComplex ℝ E3) (f : E3 → E3) : Prop :=
  f '' (derivedNeighborhood T L').space ∈ nhdsSet (h '' X)

abbrev dist_lt (h : E3 → E3) (ε : ℝ)
    (T L' : Geometry.SimplicialComplex ℝ E3) (f : E3 → E3) : Prop :=
  ∀ x ∈ (derivedNeighborhood T L').space, dist (f x) (h x) < ε

abbrev mapConclusion (X : Set E3) (h : E3 → E3) (ε : ℝ)
    (T L' : Geometry.SimplicialComplex ℝ E3) (f : E3 → E3) : Prop :=
  isPLHomeomorphOn T L' f ∧
    image_mem_nhdsSet X h T L' f ∧
    dist_lt h ε T L' f

end Component

abbrev conclusion (L : Geometry.SimplicialComplex ℝ E3) (U : Set E3) (h : E3 → E3)
    (ε : ℝ) (T L' : Geometry.SimplicialComplex ℝ E3) : Prop :=
  Component.facesFinite T ∧
    Component.isSubdivision L L' ∧
    Component.facesSubset T L' ∧
    Component.isManifold T ∧
    Component.space_mem_nhdsSet L.space T ∧
    Component.derivedIsManifold T L' ∧
    Component.derivedSpace_mem_nhdsSet L.space T L' ∧
    Component.derivedSpace_subset U T L' ∧
    ∃ f : E3 → E3, Component.mapConclusion L.space h ε T L' f

theorem facesFinite {L : Geometry.SimplicialComplex ℝ E3} {U : Set E3} {h : E3 → E3}
    {ε : ℝ} {T L' : Geometry.SimplicialComplex ℝ E3}
    (hconcl : conclusion L U h ε T L') : Component.facesFinite T :=
  hconcl.1

theorem isSubdivision {L : Geometry.SimplicialComplex ℝ E3} {U : Set E3} {h : E3 → E3}
    {ε : ℝ} {T L' : Geometry.SimplicialComplex ℝ E3}
    (hconcl : conclusion L U h ε T L') : Component.isSubdivision L L' :=
  hconcl.2.1

theorem facesSubset {L : Geometry.SimplicialComplex ℝ E3} {U : Set E3} {h : E3 → E3}
    {ε : ℝ} {T L' : Geometry.SimplicialComplex ℝ E3}
    (hconcl : conclusion L U h ε T L') : Component.facesSubset T L' :=
  hconcl.2.2.1

theorem isManifold {L : Geometry.SimplicialComplex ℝ E3} {U : Set E3} {h : E3 → E3}
    {ε : ℝ} {T L' : Geometry.SimplicialComplex ℝ E3}
    (hconcl : conclusion L U h ε T L') : Component.isManifold T :=
  hconcl.2.2.2.1

theorem space_mem_nhdsSet {L : Geometry.SimplicialComplex ℝ E3} {U : Set E3} {h : E3 → E3}
    {ε : ℝ} {T L' : Geometry.SimplicialComplex ℝ E3}
    (hconcl : conclusion L U h ε T L') : Component.space_mem_nhdsSet L.space T :=
  hconcl.2.2.2.2.1

theorem derivedIsManifold {L : Geometry.SimplicialComplex ℝ E3} {U : Set E3} {h : E3 → E3}
    {ε : ℝ} {T L' : Geometry.SimplicialComplex ℝ E3}
    (hconcl : conclusion L U h ε T L') : Component.derivedIsManifold T L' :=
  hconcl.2.2.2.2.2.1

theorem derivedSpace_mem_nhdsSet {L : Geometry.SimplicialComplex ℝ E3} {U : Set E3}
    {h : E3 → E3} {ε : ℝ} {T L' : Geometry.SimplicialComplex ℝ E3}
    (hconcl : conclusion L U h ε T L') : Component.derivedSpace_mem_nhdsSet L.space T L' :=
  hconcl.2.2.2.2.2.2.1

theorem derivedSpace_subset {L : Geometry.SimplicialComplex ℝ E3} {U : Set E3} {h : E3 → E3}
    {ε : ℝ} {T L' : Geometry.SimplicialComplex ℝ E3}
    (hconcl : conclusion L U h ε T L') : Component.derivedSpace_subset U T L' :=
  hconcl.2.2.2.2.2.2.2.1

theorem exists_map {L : Geometry.SimplicialComplex ℝ E3} {U : Set E3} {h : E3 → E3}
    {ε : ℝ} {T L' : Geometry.SimplicialComplex ℝ E3}
    (hconcl : conclusion L U h ε T L') :
    ∃ f : E3 → E3, Component.mapConclusion L.space h ε T L' f :=
  hconcl.2.2.2.2.2.2.2.2

theorem map_isPLHomeomorphOn {L : Geometry.SimplicialComplex ℝ E3} {h : E3 → E3} {ε : ℝ}
    {T L' : Geometry.SimplicialComplex ℝ E3} {f : E3 → E3}
    (hmap : Component.mapConclusion L.space h ε T L' f) :
    Component.isPLHomeomorphOn T L' f :=
  hmap.1

theorem map_image_mem_nhdsSet {L : Geometry.SimplicialComplex ℝ E3} {h : E3 → E3} {ε : ℝ}
    {T L' : Geometry.SimplicialComplex ℝ E3} {f : E3 → E3}
    (hmap : Component.mapConclusion L.space h ε T L' f) :
    Component.image_mem_nhdsSet L.space h T L' f :=
  hmap.2.1

theorem map_dist_lt {L : Geometry.SimplicialComplex ℝ E3} {h : E3 → E3} {ε : ℝ}
    {T L' : Geometry.SimplicialComplex ℝ E3} {f : E3 → E3}
    (hmap : Component.mapConclusion L.space h ε T L' f) : Component.dist_lt h ε T L' f :=
  hmap.2.2

structure Data (L : Geometry.SimplicialComplex ℝ E3) (U : Set E3) (h : E3 → E3) (ε : ℝ) where
  T : Geometry.SimplicialComplex ℝ E3
  L' : Geometry.SimplicialComplex ℝ E3

namespace Data

def properties {L : Geometry.SimplicialComplex ℝ E3} {U : Set E3} {h : E3 → E3} {ε : ℝ}
    (d : Data L U h ε) : Prop :=
  conclusion L U h ε d.T d.L'

theorem facesFinite {L : Geometry.SimplicialComplex ℝ E3} {U : Set E3} {h : E3 → E3}
    {ε : ℝ} (d : Data L U h ε) (hd : d.properties) : Component.facesFinite d.T :=
  PLGraphEmbeddingApproximation.facesFinite hd

theorem isSubdivision {L : Geometry.SimplicialComplex ℝ E3} {U : Set E3} {h : E3 → E3}
    {ε : ℝ} (d : Data L U h ε) (hd : d.properties) :
    Component.isSubdivision L d.L' :=
  PLGraphEmbeddingApproximation.isSubdivision hd

theorem facesSubset {L : Geometry.SimplicialComplex ℝ E3} {U : Set E3} {h : E3 → E3}
    {ε : ℝ} (d : Data L U h ε) (hd : d.properties) :
    Component.facesSubset d.T d.L' :=
  PLGraphEmbeddingApproximation.facesSubset hd

theorem isManifold {L : Geometry.SimplicialComplex ℝ E3} {U : Set E3} {h : E3 → E3}
    {ε : ℝ} (d : Data L U h ε) (hd : d.properties) : Component.isManifold d.T :=
  PLGraphEmbeddingApproximation.isManifold hd

theorem space_mem_nhdsSet {L : Geometry.SimplicialComplex ℝ E3} {U : Set E3} {h : E3 → E3}
    {ε : ℝ} (d : Data L U h ε) (hd : d.properties) :
    Component.space_mem_nhdsSet L.space d.T :=
  PLGraphEmbeddingApproximation.space_mem_nhdsSet hd

theorem derivedIsManifold {L : Geometry.SimplicialComplex ℝ E3} {U : Set E3} {h : E3 → E3}
    {ε : ℝ} (d : Data L U h ε) (hd : d.properties) :
    Component.derivedIsManifold d.T d.L' :=
  PLGraphEmbeddingApproximation.derivedIsManifold hd

theorem derivedSpace_mem_nhdsSet {L : Geometry.SimplicialComplex ℝ E3} {U : Set E3}
    {h : E3 → E3} {ε : ℝ} (d : Data L U h ε) (hd : d.properties) :
    Component.derivedSpace_mem_nhdsSet L.space d.T d.L' :=
  PLGraphEmbeddingApproximation.derivedSpace_mem_nhdsSet hd

theorem derivedSpace_subset {L : Geometry.SimplicialComplex ℝ E3} {U : Set E3} {h : E3 → E3}
    {ε : ℝ} (d : Data L U h ε) (hd : d.properties) :
    Component.derivedSpace_subset U d.T d.L' :=
  PLGraphEmbeddingApproximation.derivedSpace_subset hd

theorem exists_map {L : Geometry.SimplicialComplex ℝ E3} {U : Set E3} {h : E3 → E3}
    {ε : ℝ} (d : Data L U h ε) (hd : d.properties) :
    ∃ f : E3 → E3, Component.mapConclusion L.space h ε d.T d.L' f :=
  PLGraphEmbeddingApproximation.exists_map hd

end Data

theorem exists_conclusion_iff_exists_data {L : Geometry.SimplicialComplex ℝ E3} {U : Set E3}
    {h : E3 → E3} {ε : ℝ} :
    (∃ T L' : Geometry.SimplicialComplex ℝ E3, conclusion L U h ε T L') ↔
      ∃ d : Data L U h ε, d.properties := by
  constructor
  · rintro ⟨T, L', hconcl⟩
    exact ⟨⟨T, L'⟩, hconcl⟩
  · rintro ⟨⟨T, L'⟩, hconcl⟩
    exact ⟨T, L', hconcl⟩

end PLGraphEmbeddingApproximation

def IsPLAnnulusWithEnds (X J₀ J₁ : Set E3) : Prop :=
  ∃ (J : Set E3) (ρ : E3 × ℝ → E3), IsPLSphere 1 J ∧
    IsPLHomeomorphOn ρ (J ×ˢ Icc (0 : ℝ) 1) X ∧
    J₀ = ρ '' (J ×ˢ {(0 : ℝ)}) ∧ J₁ = ρ '' (J ×ˢ {(1 : ℝ)})

namespace SeparationPreservingAnnularSplit

namespace Component

abbrev closed (M C' : Set E3) : Prop :=
  IsClosed (((↑) : M → E3) ⁻¹' C')

abbrev subset (M C' : Set E3) : Prop :=
  C' ⊆ M

abbrev separates (M H K C' : Set E3) : Prop :=
  Separates (((↑) : M → E3) ⁻¹' C') (((↑) : M → E3) ⁻¹' H) (((↑) : M → E3) ⁻¹' K)

abbrev unchanged (C C' Ω : Set E3) : Prop :=
  C' \ Ω = C \ Ω

abbrev containsRight (D₂ C' : Set E3) : Prop :=
  D₂ ⊆ C'

abbrev annulus (A₁ : Set E3) (r : (Fin 3 → ℝ) → E3) (J₁ : Set E3) : Prop :=
  IsPLAnnulusWithEnds A₁ (r '' stdSimplexBoundary 2) J₁

abbrev annulusSubset (A₁ D₁ Ω : Set E3) : Prop :=
  A₁ ⊆ D₁ ∩ Ω

abbrev annulusInter (A₁ Δ : Set E3) (r : (Fin 3 → ℝ) → E3) : Prop :=
  A₁ ∩ Δ = r '' stdSimplexBoundary 2

abbrev replacementHomeomorph (r' : (Fin 3 → ℝ) → E3) (Δ₁ : Set E3) : Prop :=
  IsPLHomeomorphOn r' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ₁

abbrev replacementBoundary (J₁ : Set E3) (r' : (Fin 3 → ℝ) → E3) : Prop :=
  J₁ = r' '' stdSimplexBoundary 2

abbrev replacementSubset (Δ₁ Ω : Set E3) : Prop :=
  Δ₁ ⊆ Ω

abbrev replacementInter (Δ₁ C J₁ : Set E3) : Prop :=
  Δ₁ ∩ C = J₁

abbrev replacement (C' C A₁ J₁ Δ₁ : Set E3) (r : (Fin 3 → ℝ) → E3) : Prop :=
  C' = (C \ (A₁ \ (r '' stdSimplexBoundary 2 ∪ J₁))) ∪ Δ₁

end Component

abbrev conclusion (M H K C Δ D₁ D₂ Ω : Set E3) (r : (Fin 3 → ℝ) → E3)
    (C' A₁ Δ₁ J₁ : Set E3) (r' : (Fin 3 → ℝ) → E3) : Prop :=
  Component.closed M C' ∧
    Component.subset M C' ∧
    Component.separates M H K C' ∧
    Component.unchanged C C' Ω ∧
    Component.containsRight D₂ C' ∧
    Component.annulus A₁ r J₁ ∧
    Component.annulusSubset A₁ D₁ Ω ∧
    Component.annulusInter A₁ Δ r ∧
    Component.replacementHomeomorph r' Δ₁ ∧
    Component.replacementBoundary J₁ r' ∧
    Component.replacementSubset Δ₁ Ω ∧
    Component.replacementInter Δ₁ C J₁ ∧
    Component.replacement C' C A₁ J₁ Δ₁ r

theorem closed {M H K C Δ D₁ D₂ Ω : Set E3} {r : (Fin 3 → ℝ) → E3}
    {C' A₁ Δ₁ J₁ : Set E3} {r' : (Fin 3 → ℝ) → E3}
    (hconcl : conclusion M H K C Δ D₁ D₂ Ω r C' A₁ Δ₁ J₁ r') :
    Component.closed M C' :=
  hconcl.1

theorem subset {M H K C Δ D₁ D₂ Ω : Set E3} {r : (Fin 3 → ℝ) → E3}
    {C' A₁ Δ₁ J₁ : Set E3} {r' : (Fin 3 → ℝ) → E3}
    (hconcl : conclusion M H K C Δ D₁ D₂ Ω r C' A₁ Δ₁ J₁ r') :
    Component.subset M C' :=
  hconcl.2.1

theorem separates {M H K C Δ D₁ D₂ Ω : Set E3} {r : (Fin 3 → ℝ) → E3}
    {C' A₁ Δ₁ J₁ : Set E3} {r' : (Fin 3 → ℝ) → E3}
    (hconcl : conclusion M H K C Δ D₁ D₂ Ω r C' A₁ Δ₁ J₁ r') :
    Component.separates M H K C' :=
  hconcl.2.2.1

theorem unchanged {M H K C Δ D₁ D₂ Ω : Set E3} {r : (Fin 3 → ℝ) → E3}
    {C' A₁ Δ₁ J₁ : Set E3} {r' : (Fin 3 → ℝ) → E3}
    (hconcl : conclusion M H K C Δ D₁ D₂ Ω r C' A₁ Δ₁ J₁ r') :
    Component.unchanged C C' Ω :=
  hconcl.2.2.2.1

theorem containsRight {M H K C Δ D₁ D₂ Ω : Set E3} {r : (Fin 3 → ℝ) → E3}
    {C' A₁ Δ₁ J₁ : Set E3} {r' : (Fin 3 → ℝ) → E3}
    (hconcl : conclusion M H K C Δ D₁ D₂ Ω r C' A₁ Δ₁ J₁ r') :
    Component.containsRight D₂ C' :=
  hconcl.2.2.2.2.1

theorem annulus {M H K C Δ D₁ D₂ Ω : Set E3} {r : (Fin 3 → ℝ) → E3}
    {C' A₁ Δ₁ J₁ : Set E3} {r' : (Fin 3 → ℝ) → E3}
    (hconcl : conclusion M H K C Δ D₁ D₂ Ω r C' A₁ Δ₁ J₁ r') :
    Component.annulus A₁ r J₁ :=
  hconcl.2.2.2.2.2.1

theorem annulusSubset {M H K C Δ D₁ D₂ Ω : Set E3} {r : (Fin 3 → ℝ) → E3}
    {C' A₁ Δ₁ J₁ : Set E3} {r' : (Fin 3 → ℝ) → E3}
    (hconcl : conclusion M H K C Δ D₁ D₂ Ω r C' A₁ Δ₁ J₁ r') :
    Component.annulusSubset A₁ D₁ Ω :=
  hconcl.2.2.2.2.2.2.1

theorem annulusInter {M H K C Δ D₁ D₂ Ω : Set E3} {r : (Fin 3 → ℝ) → E3}
    {C' A₁ Δ₁ J₁ : Set E3} {r' : (Fin 3 → ℝ) → E3}
    (hconcl : conclusion M H K C Δ D₁ D₂ Ω r C' A₁ Δ₁ J₁ r') :
    Component.annulusInter A₁ Δ r :=
  hconcl.2.2.2.2.2.2.2.1

theorem replacementHomeomorph {M H K C Δ D₁ D₂ Ω : Set E3}
    {r : (Fin 3 → ℝ) → E3} {C' A₁ Δ₁ J₁ : Set E3}
    {r' : (Fin 3 → ℝ) → E3}
    (hconcl : conclusion M H K C Δ D₁ D₂ Ω r C' A₁ Δ₁ J₁ r') :
    Component.replacementHomeomorph r' Δ₁ :=
  hconcl.2.2.2.2.2.2.2.2.1

theorem replacementBoundary {M H K C Δ D₁ D₂ Ω : Set E3}
    {r : (Fin 3 → ℝ) → E3} {C' A₁ Δ₁ J₁ : Set E3}
    {r' : (Fin 3 → ℝ) → E3}
    (hconcl : conclusion M H K C Δ D₁ D₂ Ω r C' A₁ Δ₁ J₁ r') :
    Component.replacementBoundary J₁ r' :=
  hconcl.2.2.2.2.2.2.2.2.2.1

theorem replacementSubset {M H K C Δ D₁ D₂ Ω : Set E3}
    {r : (Fin 3 → ℝ) → E3} {C' A₁ Δ₁ J₁ : Set E3}
    {r' : (Fin 3 → ℝ) → E3}
    (hconcl : conclusion M H K C Δ D₁ D₂ Ω r C' A₁ Δ₁ J₁ r') :
    Component.replacementSubset Δ₁ Ω :=
  hconcl.2.2.2.2.2.2.2.2.2.2.1

theorem replacementInter {M H K C Δ D₁ D₂ Ω : Set E3}
    {r : (Fin 3 → ℝ) → E3} {C' A₁ Δ₁ J₁ : Set E3}
    {r' : (Fin 3 → ℝ) → E3}
    (hconcl : conclusion M H K C Δ D₁ D₂ Ω r C' A₁ Δ₁ J₁ r') :
    Component.replacementInter Δ₁ C J₁ :=
  hconcl.2.2.2.2.2.2.2.2.2.2.2.1

theorem replacement {M H K C Δ D₁ D₂ Ω : Set E3} {r : (Fin 3 → ℝ) → E3}
    {C' A₁ Δ₁ J₁ : Set E3} {r' : (Fin 3 → ℝ) → E3}
    (hconcl : conclusion M H K C Δ D₁ D₂ Ω r C' A₁ Δ₁ J₁ r') :
    Component.replacement C' C A₁ J₁ Δ₁ r :=
  hconcl.2.2.2.2.2.2.2.2.2.2.2.2

structure Data (M H K C Δ D₁ D₂ Ω : Set E3) (r : (Fin 3 → ℝ) → E3) where
  C' : Set E3
  A₁ : Set E3
  Δ₁ : Set E3
  J₁ : Set E3
  r' : (Fin 3 → ℝ) → E3

namespace Data

def properties {M H K C Δ D₁ D₂ Ω : Set E3} {r : (Fin 3 → ℝ) → E3}
    (d : Data M H K C Δ D₁ D₂ Ω r) : Prop :=
  conclusion M H K C Δ D₁ D₂ Ω r d.C' d.A₁ d.Δ₁ d.J₁ d.r'

theorem closed {M H K C Δ D₁ D₂ Ω : Set E3} {r : (Fin 3 → ℝ) → E3}
    (d : Data M H K C Δ D₁ D₂ Ω r) (hd : d.properties) :
    Component.closed M d.C' :=
  SeparationPreservingAnnularSplit.closed hd

theorem subset {M H K C Δ D₁ D₂ Ω : Set E3} {r : (Fin 3 → ℝ) → E3}
    (d : Data M H K C Δ D₁ D₂ Ω r) (hd : d.properties) :
    Component.subset M d.C' :=
  SeparationPreservingAnnularSplit.subset hd

theorem separates {M H K C Δ D₁ D₂ Ω : Set E3} {r : (Fin 3 → ℝ) → E3}
    (d : Data M H K C Δ D₁ D₂ Ω r) (hd : d.properties) :
    Component.separates M H K d.C' :=
  SeparationPreservingAnnularSplit.separates hd

theorem unchanged {M H K C Δ D₁ D₂ Ω : Set E3} {r : (Fin 3 → ℝ) → E3}
    (d : Data M H K C Δ D₁ D₂ Ω r) (hd : d.properties) :
    Component.unchanged C d.C' Ω :=
  SeparationPreservingAnnularSplit.unchanged hd

theorem containsRight {M H K C Δ D₁ D₂ Ω : Set E3} {r : (Fin 3 → ℝ) → E3}
    (d : Data M H K C Δ D₁ D₂ Ω r) (hd : d.properties) :
    Component.containsRight D₂ d.C' :=
  SeparationPreservingAnnularSplit.containsRight hd

theorem annulus {M H K C Δ D₁ D₂ Ω : Set E3} {r : (Fin 3 → ℝ) → E3}
    (d : Data M H K C Δ D₁ D₂ Ω r) (hd : d.properties) :
    Component.annulus d.A₁ r d.J₁ :=
  SeparationPreservingAnnularSplit.annulus hd

theorem annulusSubset {M H K C Δ D₁ D₂ Ω : Set E3} {r : (Fin 3 → ℝ) → E3}
    (d : Data M H K C Δ D₁ D₂ Ω r) (hd : d.properties) :
    Component.annulusSubset d.A₁ D₁ Ω :=
  SeparationPreservingAnnularSplit.annulusSubset hd

theorem annulusInter {M H K C Δ D₁ D₂ Ω : Set E3} {r : (Fin 3 → ℝ) → E3}
    (d : Data M H K C Δ D₁ D₂ Ω r) (hd : d.properties) :
    Component.annulusInter d.A₁ Δ r :=
  SeparationPreservingAnnularSplit.annulusInter hd

theorem replacementHomeomorph {M H K C Δ D₁ D₂ Ω : Set E3}
    {r : (Fin 3 → ℝ) → E3}
    (d : Data M H K C Δ D₁ D₂ Ω r) (hd : d.properties) :
    Component.replacementHomeomorph d.r' d.Δ₁ :=
  SeparationPreservingAnnularSplit.replacementHomeomorph hd

theorem replacementBoundary {M H K C Δ D₁ D₂ Ω : Set E3}
    {r : (Fin 3 → ℝ) → E3}
    (d : Data M H K C Δ D₁ D₂ Ω r) (hd : d.properties) :
    Component.replacementBoundary d.J₁ d.r' :=
  SeparationPreservingAnnularSplit.replacementBoundary hd

theorem replacementSubset {M H K C Δ D₁ D₂ Ω : Set E3}
    {r : (Fin 3 → ℝ) → E3}
    (d : Data M H K C Δ D₁ D₂ Ω r) (hd : d.properties) :
    Component.replacementSubset d.Δ₁ Ω :=
  SeparationPreservingAnnularSplit.replacementSubset hd

theorem replacementInter {M H K C Δ D₁ D₂ Ω : Set E3}
    {r : (Fin 3 → ℝ) → E3}
    (d : Data M H K C Δ D₁ D₂ Ω r) (hd : d.properties) :
    Component.replacementInter d.Δ₁ C d.J₁ :=
  SeparationPreservingAnnularSplit.replacementInter hd

theorem replacement {M H K C Δ D₁ D₂ Ω : Set E3} {r : (Fin 3 → ℝ) → E3}
    (d : Data M H K C Δ D₁ D₂ Ω r) (hd : d.properties) :
    Component.replacement d.C' C d.A₁ d.J₁ d.Δ₁ r :=
  SeparationPreservingAnnularSplit.replacement hd

end Data

theorem exists_conclusion_iff_exists_data {M H K C Δ D₁ D₂ Ω : Set E3}
    {r : (Fin 3 → ℝ) → E3} :
    (∃ (C' A₁ Δ₁ J₁ : Set E3) (r' : (Fin 3 → ℝ) → E3),
      conclusion M H K C Δ D₁ D₂ Ω r C' A₁ Δ₁ J₁ r') ↔
      ∃ d : Data M H K C Δ D₁ D₂ Ω r, d.properties := by
  constructor
  · rintro ⟨C', A₁, Δ₁, J₁, r', hconcl⟩
    exact ⟨⟨C', A₁, Δ₁, J₁, r'⟩, hconcl⟩
  · rintro ⟨⟨C', A₁, Δ₁, J₁, r'⟩, hconcl⟩
    exact ⟨C', A₁, Δ₁, J₁, r', hconcl⟩

end SeparationPreservingAnnularSplit

end DifferentialGeometry.Topology.PiecewiseLinear

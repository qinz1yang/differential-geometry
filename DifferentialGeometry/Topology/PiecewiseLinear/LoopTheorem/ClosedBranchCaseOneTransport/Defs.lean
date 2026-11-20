/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.Polyhedron
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldWithBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalDiagram
public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhood
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.NormalCell
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SingularCell
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchCarrier
public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.Basic
public import Mathlib.Topology.UnitInterval

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

namespace NormalSingularCellData

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

def branchCarrierEqZero (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch}
    {a : EuclideanSpace ℝ (Fin 2)} {e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ)} : Prop :=
  ∀ᶠ z in 𝓝 (⇑D a), z ∈ hD.singularSet.branchCarrier c ↔ (e z).2 = 0

structure MarkedCrossingChartData (hD : NormalSingularCellData D BdM B)
    (c : hD.singularSet.Branch) (J : Set (EuclideanSpace ℝ (Fin 2)))
    (τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (a : EuclideanSpace ℝ (Fin 2)) (e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ)) where
  Pa : Set (EuclideanSpace ℝ (Fin 2))
  Pb : Set (EuclideanSpace ℝ (Fin 2))

namespace MarkedCrossingChartData

variable {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}
  {J : Set (EuclideanSpace ℝ (Fin 2))}
  {τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
  {ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
  {a : EuclideanSpace ℝ (Fin 2)} {e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ)}

def memSource (d : MarkedCrossingChartData hD c J τ ρ a e) : Prop := a ∈ d.Pa

def memTarget (d : MarkedCrossingChartData hD c J τ ρ a e) : Prop := τ a ∈ d.Pb

def disjointSource (d : MarkedCrossingChartData hD c J τ ρ a e) : Prop := Disjoint d.Pa d.Pb

def sourceSubsetDomain (d : MarkedCrossingChartData hD c J τ ρ a e) : Prop := d.Pa ⊆ D.domain

def targetSubsetDomain (d : MarkedCrossingChartData hD c J τ ρ a e) : Prop := d.Pb ⊆ D.domain

def sourceMemNhds (d : MarkedCrossingChartData hD c J τ ρ a e) : Prop := d.Pa ∈ 𝓝 a

def targetMemNhds (d : MarkedCrossingChartData hD c J τ ρ a e) : Prop := d.Pb ∈ 𝓝 (τ a)

def injOnSource (d : MarkedCrossingChartData hD c J τ ρ a e) : Prop := InjOn (⇑D) d.Pa

def injOnTarget (d : MarkedCrossingChartData hD c J τ ρ a e) : Prop := InjOn (⇑D) d.Pb

def mapsToSource (d : MarkedCrossingChartData hD c J τ ρ a e) : Prop := MapsTo (⇑D) d.Pa e.source

def mapsToTarget (d : MarkedCrossingChartData hD c J τ ρ a e) : Prop := MapsTo (⇑D) d.Pb e.source

def sourceImageEqZero (d : MarkedCrossingChartData hD c J τ ρ a e) : Prop :=
  ∀ᶠ z in 𝓝 (⇑D a), z ∈ ⇑D '' d.Pa ↔ (e z).2.2 = 0

def targetImageEqZero (d : MarkedCrossingChartData hD c J τ ρ a e) : Prop :=
  ∀ᶠ z in 𝓝 (⇑D a), z ∈ ⇑D '' d.Pb ↔ (e z).2.1 = 0

def sourceSign (d : MarkedCrossingChartData hD c J τ ρ a e) : Prop :=
  ∀ x ∈ d.Pa, 0 < (e (⇑D x)).2.1 ↔ ∃ s ∈ Ioc (0 : ℝ) 1, ∃ w ∈ J, x = ρ (w, s)

def targetSign (d : MarkedCrossingChartData hD c J τ ρ a e) : Prop :=
  ∀ x ∈ d.Pb, 0 < (e (⇑D x)).2.2 ↔ ∃ s ∈ Ioc (0 : ℝ) 1, ∃ w ∈ J, x = ρ (w, s)

abbrev properties (d : MarkedCrossingChartData hD c J τ ρ a e) : Prop :=
  d.memSource ∧ d.memTarget ∧ d.disjointSource ∧ d.sourceSubsetDomain ∧
    d.targetSubsetDomain ∧ d.sourceMemNhds ∧ d.targetMemNhds ∧ d.injOnSource ∧
    d.injOnTarget ∧ d.mapsToSource ∧ d.mapsToTarget ∧ d.sourceImageEqZero ∧
    d.targetImageEqZero ∧ branchCarrierEqZero hD (c := c) (a := a) (e := e) ∧
    d.sourceSign ∧ d.targetSign

theorem memSource_of_properties (d : MarkedCrossingChartData hD c J τ ρ a e)
    (h : d.properties) : a ∈ d.Pa := h.1

theorem memTarget_of_properties (d : MarkedCrossingChartData hD c J τ ρ a e)
    (h : d.properties) : τ a ∈ d.Pb := h.2.1

theorem disjointSource_of_properties (d : MarkedCrossingChartData hD c J τ ρ a e)
    (h : d.properties) : Disjoint d.Pa d.Pb := h.2.2.1

theorem sourceSubsetDomain_of_properties (d : MarkedCrossingChartData hD c J τ ρ a e)
    (h : d.properties) : d.Pa ⊆ D.domain := h.2.2.2.1

theorem targetSubsetDomain_of_properties (d : MarkedCrossingChartData hD c J τ ρ a e)
    (h : d.properties) : d.Pb ⊆ D.domain := h.2.2.2.2.1

theorem sourceMemNhds_of_properties (d : MarkedCrossingChartData hD c J τ ρ a e)
    (h : d.properties) : d.Pa ∈ 𝓝 a := h.2.2.2.2.2.1

theorem targetMemNhds_of_properties (d : MarkedCrossingChartData hD c J τ ρ a e)
    (h : d.properties) : d.Pb ∈ 𝓝 (τ a) := h.2.2.2.2.2.2.1

theorem injOnSource_of_properties (d : MarkedCrossingChartData hD c J τ ρ a e)
    (h : d.properties) : InjOn (⇑D) d.Pa := h.2.2.2.2.2.2.2.1

theorem injOnTarget_of_properties (d : MarkedCrossingChartData hD c J τ ρ a e)
    (h : d.properties) : InjOn (⇑D) d.Pb := h.2.2.2.2.2.2.2.2.1

theorem mapsToSource_of_properties (d : MarkedCrossingChartData hD c J τ ρ a e)
    (h : d.properties) : MapsTo (⇑D) d.Pa e.source := h.2.2.2.2.2.2.2.2.2.1

theorem mapsToTarget_of_properties (d : MarkedCrossingChartData hD c J τ ρ a e)
    (h : d.properties) : MapsTo (⇑D) d.Pb e.source := h.2.2.2.2.2.2.2.2.2.2.1

theorem sourceImageEqZero_of_properties (d : MarkedCrossingChartData hD c J τ ρ a e)
    (h : d.properties) :
    ∀ᶠ z in 𝓝 (⇑D a), z ∈ ⇑D '' d.Pa ↔ (e z).2.2 = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.1

theorem targetImageEqZero_of_properties (d : MarkedCrossingChartData hD c J τ ρ a e)
    (h : d.properties) :
    ∀ᶠ z in 𝓝 (⇑D a), z ∈ ⇑D '' d.Pb ↔ (e z).2.1 = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem branchCarrierEqZero_of_properties (d : MarkedCrossingChartData hD c J τ ρ a e)
    (h : d.properties) :
    branchCarrierEqZero hD (c := c) (a := a) (e := e) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem sourceSign_of_properties (d : MarkedCrossingChartData hD c J τ ρ a e)
    (h : d.properties) :
    ∀ x ∈ d.Pa, 0 < (e (⇑D x)).2.1 ↔ ∃ s ∈ Ioc (0 : ℝ) 1, ∃ w ∈ J, x = ρ (w, s) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem targetSign_of_properties (d : MarkedCrossingChartData hD c J τ ρ a e)
    (h : d.properties) :
    ∀ x ∈ d.Pb, 0 < (e (⇑D x)).2.2 ↔ ∃ s ∈ Ioc (0 : ℝ) 1, ∃ w ∈ J, x = ρ (w, s) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end MarkedCrossingChartData

end NormalSingularCellData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure SourceTrackedBranchTubeData {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {D : SingularTwoCell M} {BdM B : Set M}
    (hD : NormalSingularCellData D BdM B) (c : hD.singularSet.Branch) (ι : M → E)
    (L : Geometry.SimplicialComplex ℝ E) (J : Set (EuclideanSpace ℝ (Fin 2)))
    (ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)) where
  N : Geometry.SimplicialComplex ℝ E
  Pc : Geometry.SimplicialComplex ℝ V
  φ : V × ℝ → E
  u : V → V
  r : Fin 4 → V
  R : Geometry.SimplicialComplex ℝ E
  Lc : Geometry.SimplicialComplex ℝ E
  g : loopCircle → V
  v : Fin 4 → ℝ
  e : loopCircle ≃ₜ (hD.singularSet.branchComplex c).space
  a : Fin 4 → C(unitInterval, EuclideanSpace ℝ (Fin 2))
  s : Fin 4 → C(unitInterval, ℝ)

namespace SourceTrackedBranchTubeData

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M} {hD : NormalSingularCellData D BdM B}
  {c : hD.singularSet.Branch} {ι : M → E} {L : Geometry.SimplicialComplex ℝ E}
  {J : Set (EuclideanSpace ℝ (Fin 2))}
  {ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}

def isPLBall (d : SourceTrackedBranchTubeData (E := E) (V := V) hD c ι L J ρ) : Prop := IsPLBall 2 d.Pc.space

def isManifold (d : SourceTrackedBranchTubeData (E := E) (V := V) hD c ι L J ρ) : Prop :=
  IsCombinatorialManifoldWithBoundary 3 d.N

def isCylindrical (d : SourceTrackedBranchTubeData (E := E) (V := V) hD c ι L J ρ) : Prop :=
  IsCylindricalDiagram d.φ d.Pc.space d.N.space

def isEndMap (d : SourceTrackedBranchTubeData (E := E) (V := V) hD c ι L J ρ) : Prop :=
  IsPLHomeomorphOn d.u d.Pc.space d.Pc.space

def seam (d : SourceTrackedBranchTubeData (E := E) (V := V) hD c ι L J ρ) : Prop :=
  ∀ x ∈ d.Pc.space, d.φ (x, 0) = d.φ (d.u x, 1)

def mapsTo (d : SourceTrackedBranchTubeData (E := E) (V := V) hD c ι L J ρ) : Prop :=
  MapsTo d.u (Set.range d.r) (Set.range d.r)

open Classical in
abbrev derived (d : SourceTrackedBranchTubeData (E := E) (V := V) hD c ι L J ρ) : Prop :=
  d.R.faces.Finite ∧ IsSubdivision d.R L ∧ d.N = derivedNeighborhood d.R d.Lc

open Classical in
abbrev cyclic (d : SourceTrackedBranchTubeData (E := E) (V := V) hD c ι L J ρ) : Prop :=
  Continuous d.g ∧ BijOn d.g univ (boundaryComplex 2 d.Pc).space ∧
    d.v 0 < d.v 1 ∧ d.v 1 < d.v 2 ∧ d.v 2 < d.v 3 ∧ d.v 3 < d.v 0 + 1 ∧
      ∀ i, d.r i = d.g ((d.v i : ℝ) : loopCircle)

def realisation (d : SourceTrackedBranchTubeData (E := E) (V := V) hD c ι L J ρ) : Prop :=
  (∀ (i : Fin 4) (t : unitInterval), d.a i t ∈ J) ∧
    (∀ (i : Fin 4) (t : unitInterval), d.s i t ∈ Icc (-1 : ℝ) 1) ∧
    (∀ (i : Fin 4) (t : unitInterval), d.s i t ≠ 0) ∧
    (∀ (i : Fin 4) (t : unitInterval), ⇑D (d.a i t) =
      (hD.singularSet.branchPieceIn c).map ↑(d.e ((t : ℝ) : loopCircle))) ∧
    (∀ (i : Fin 4) (t : unitInterval), t = 0 ∨ t = 1 →
      d.φ (d.r i, (t : ℝ)) = ι (⇑D (ρ (d.a i t, d.s i t)))) ∧
    (∀ i j : Fin 4, d.a i 0 = d.a j 0 → (0 < d.s i 0 ↔ 0 < d.s j 0) → i = j) ∧
    d.a 0 0 = d.a 2 0 ∧ d.a 1 0 = d.a 3 0 ∧ d.a 0 0 ≠ d.a 1 0

abbrev properties (d : SourceTrackedBranchTubeData (E := E) (V := V) hD c ι L J ρ) : Prop :=
  d.isPLBall ∧ d.isManifold ∧ d.isCylindrical ∧ d.isEndMap ∧ d.seam ∧ d.mapsTo ∧
    d.derived ∧ d.cyclic ∧ d.realisation

theorem derived_facesFinite (d : SourceTrackedBranchTubeData (E := E) (V := V) hD c ι L J ρ)
    (h : d.derived) : d.R.faces.Finite := h.1

theorem derived_isSubdivision (d : SourceTrackedBranchTubeData (E := E) (V := V) hD c ι L J ρ)
    (h : d.derived) : IsSubdivision d.R L := h.2.1

open Classical in
theorem derived_neighborhood_eq (d : SourceTrackedBranchTubeData (E := E) (V := V) hD c ι L J ρ)
    (h : d.derived) : d.N = derivedNeighborhood d.R d.Lc := h.2.2

theorem cyclic_continuous (d : SourceTrackedBranchTubeData (E := E) (V := V) hD c ι L J ρ)
    (h : d.cyclic) : Continuous d.g := h.1

open Classical in
theorem cyclic_bijOn (d : SourceTrackedBranchTubeData (E := E) (V := V) hD c ι L J ρ)
    (h : d.cyclic) : BijOn d.g univ (boundaryComplex 2 d.Pc).space := h.2.1

theorem cyclic_v01 (d : SourceTrackedBranchTubeData (E := E) (V := V) hD c ι L J ρ)
    (h : d.cyclic) : d.v 0 < d.v 1 := h.2.2.1

theorem cyclic_v12 (d : SourceTrackedBranchTubeData (E := E) (V := V) hD c ι L J ρ)
    (h : d.cyclic) : d.v 1 < d.v 2 := h.2.2.2.1

theorem cyclic_v23 (d : SourceTrackedBranchTubeData (E := E) (V := V) hD c ι L J ρ)
    (h : d.cyclic) : d.v 2 < d.v 3 := h.2.2.2.2.1

theorem cyclic_v30 (d : SourceTrackedBranchTubeData (E := E) (V := V) hD c ι L J ρ)
    (h : d.cyclic) : d.v 3 < d.v 0 + 1 := h.2.2.2.2.2.1

theorem cyclic_r (d : SourceTrackedBranchTubeData (E := E) (V := V) hD c ι L J ρ)
    (h : d.cyclic) (i : Fin 4) : d.r i = d.g ((d.v i : ℝ) : loopCircle) :=
  h.2.2.2.2.2.2 i

theorem realisation_mem_J (d : SourceTrackedBranchTubeData (E := E) (V := V) hD c ι L J ρ)
    (h : d.realisation) (i : Fin 4) (t : unitInterval) : d.a i t ∈ J := h.1 i t

theorem realisation_mem_Icc (d : SourceTrackedBranchTubeData (E := E) (V := V) hD c ι L J ρ)
    (h : d.realisation) (i : Fin 4) (t : unitInterval) : d.s i t ∈ Icc (-1 : ℝ) 1 :=
  h.2.1 i t

theorem realisation_ne_zero (d : SourceTrackedBranchTubeData (E := E) (V := V) hD c ι L J ρ)
    (h : d.realisation) (i : Fin 4) (t : unitInterval) : d.s i t ≠ 0 := h.2.2.1 i t

theorem realisation_base (d : SourceTrackedBranchTubeData (E := E) (V := V) hD c ι L J ρ)
    (h : d.realisation) (i : Fin 4) (t : unitInterval) : ⇑D (d.a i t) =
      (hD.singularSet.branchPieceIn c).map ↑(d.e ((t : ℝ) : loopCircle)) :=
  h.2.2.2.1 i t

theorem realisation_endpoint (d : SourceTrackedBranchTubeData (E := E) (V := V) hD c ι L J ρ)
    (h : d.realisation) (i : Fin 4) (t : unitInterval) (ht : t = 0 ∨ t = 1) :
    d.φ (d.r i, (t : ℝ)) = ι (⇑D (ρ (d.a i t, d.s i t))) :=
  h.2.2.2.2.1 i t ht

theorem realisation_label_injective (d : SourceTrackedBranchTubeData (E := E) (V := V) hD c ι L J ρ)
    (h : d.realisation) (i j : Fin 4) (ha : d.a i 0 = d.a j 0)
    (hs : 0 < d.s i 0 ↔ 0 < d.s j 0) : i = j :=
  h.2.2.2.2.2.1 i j ha hs

theorem realisation_a02 (d : SourceTrackedBranchTubeData (E := E) (V := V) hD c ι L J ρ)
    (h : d.realisation) : d.a 0 0 = d.a 2 0 := h.2.2.2.2.2.2.1

theorem realisation_a13 (d : SourceTrackedBranchTubeData (E := E) (V := V) hD c ι L J ρ)
    (h : d.realisation) : d.a 1 0 = d.a 3 0 := h.2.2.2.2.2.2.2.1

theorem realisation_a01_ne (d : SourceTrackedBranchTubeData (E := E) (V := V) hD c ι L J ρ)
    (h : d.realisation) : d.a 0 0 ≠ d.a 1 0 := h.2.2.2.2.2.2.2.2

end SourceTrackedBranchTubeData

end DifferentialGeometry.Topology.PiecewiseLinear

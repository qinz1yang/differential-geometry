/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryBranchDescent
public import DifferentialGeometry.Topology.Combinatorics.WellFoundedDescent
public import DifferentialGeometry.Topology.PiecewiseLinear.SpanningDiskCompression
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceEssentialDisk
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.EmbeddedDisk
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SphereNeighborhood
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CoverReduction
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.MoiseChainPL
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.EmbeddedDiskOfDoubleCell
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ProjectedCellInDouble
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheoremLocalModels

@[expose] public section

section
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u v

namespace NormalSingularSetTriangulation

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM : Set M}

theorem nonempty_branch_of_complexity_ne_zero (T : NormalSingularSetTriangulation D BdM)
    (h : T.complexity ≠ 0) : Nonempty T.Branch := by
  rw [← not_isEmpty_iff]
  intro hempty
  let _ : Finite T.Branch := T.finite_branch
  have hclosed : T.closedBranchCount = 0 :=
    Finite.card_eq_zero_iff.mpr (Subtype.isEmpty_of_false fun c _ => hempty.false c)
  have hboundary : T.boundaryBranchCount = 0 :=
    Finite.card_eq_zero_iff.mpr (Subtype.isEmpty_of_false fun c _ => hempty.false c)
  exact h (Nat.add_eq_zero_iff.mpr ⟨hclosed, hboundary⟩)

end NormalSingularSetTriangulation

namespace NormalSingularCellData

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

theorem doublePointSet_eq_empty_of_complexity_eq_zero (hD : NormalSingularCellData D BdM B)
    (h : hD.singularSet.complexity = 0) : doublePointSet D D.domain = ∅ :=
  (doublePointSet_eq_empty_iff_injOn D D.domain).mpr (hD.complexity_eq_zero_iff.mp h)

theorem exists_complexity_eq_zero_of_descendingSurgery_of_motive
    (motive : ∀ D₀ : SingularTwoCell M, NormalSingularCellData D₀ BdM B → Prop)
    (step : ∀ (D₀ : SingularTwoCell M) (hD₀ : NormalSingularCellData D₀ BdM B),
      hD₀.singularSet.complexity ≠ 0 → motive D₀ hD₀ →
      ∃ S : hD₀.DescendingSurgery, motive S.cell S.normal)
    (hD : NormalSingularCellData D BdM B) (hmotive : motive D hD) :
    ∃ (D' : SingularTwoCell M) (hD' : NormalSingularCellData D' BdM B),
      hD'.singularSet.complexity = 0 ∧ D'.IsNonsingular ∧
      doublePointSet D' D'.domain = ∅ ∧ motive D' hD' := by
  let State := (D : SingularTwoCell M) × NormalSingularCellData D BdM B
  let measure : State → ℕ := fun p => p.2.singularSet.complexity
  obtain ⟨⟨D', hD'⟩, hzero, hmotive'⟩ :=
    Combinatorics.exists_measure_eq_zero_of_step measure (fun p => motive p.1 p.2)
      (fun p hne hp => by
        obtain ⟨S, hSmotive⟩ := step p.1 p.2 hne hp
        exact ⟨⟨S.cell, S.normal⟩, S.complexity_lt, hSmotive⟩)
      ⟨D, hD⟩ hmotive
  exact ⟨D', hD', hzero, hD'.complexity_eq_zero_iff.mp hzero,
    hD'.doublePointSet_eq_empty_of_complexity_eq_zero hzero, hmotive'⟩

theorem exists_complexity_eq_zero_of_descendingSurgery {X : Type v} [TopologicalSpace X]
    [PathConnectedSpace X] {x : X} {N : Subgroup (FundamentalGroup X x)} {ρ : X → M}
    (step : ∀ (D₀ : SingularTwoCell M) (hD₀ : NormalSingularCellData D₀ BdM B),
      hD₀.singularSet.complexity ≠ 0 →
      (∃ (e : loopCircle ≃ₜ frontier D₀.domain) (δ : freeLoop X),
        (∀ θ, ρ (δ θ) = D₀ (e θ)) ∧ ¬loopClassMeets δ x N) →
      ∃ (S : hD₀.DescendingSurgery) (e : loopCircle ≃ₜ frontier S.cell.domain)
        (δ : freeLoop X), (∀ θ, ρ (δ θ) = S.cell (e θ)) ∧ ¬loopClassMeets δ x N)
    (hD : NormalSingularCellData D BdM B)
    (hloop : ∃ (e : loopCircle ≃ₜ frontier D.domain) (δ : freeLoop X),
      (∀ θ, ρ (δ θ) = D (e θ)) ∧ ¬loopClassMeets δ x N) :
    ∃ (D' : SingularTwoCell M) (hD' : NormalSingularCellData D' BdM B),
      hD'.singularSet.complexity = 0 ∧
      ∃ (e : loopCircle ≃ₜ frontier D'.domain) (δ : freeLoop X),
        (∀ θ, ρ (δ θ) = D' (e θ)) ∧ ¬loopClassMeets δ x N := by
  obtain ⟨D', hD', hzero, -, -, hD'loop⟩ :=
    exists_complexity_eq_zero_of_descendingSurgery_of_motive
      (fun D₀ _ => ∃ (e : loopCircle ≃ₜ frontier D₀.domain) (δ : freeLoop X),
        (∀ θ, ρ (δ θ) = D₀ (e θ)) ∧ ¬loopClassMeets δ x N)
      (fun D₀ hD₀ hne hD₀loop => by
        obtain ⟨S, e, δ, hδ, hδN⟩ := step D₀ hD₀ hne hD₀loop
        exact ⟨S, e, δ, hδ, hδN⟩)
      hD hloop
  exact ⟨D', hD', hzero, hD'loop⟩

theorem exists_isNonsingular_of_descendingSurgery {X : Type v} [TopologicalSpace X]
    [PathConnectedSpace X] {x : X} {N : Subgroup (FundamentalGroup X x)} {ρ : X → M}
    (step : ∀ (D₀ : SingularTwoCell M) (hD₀ : NormalSingularCellData D₀ BdM B),
      hD₀.singularSet.complexity ≠ 0 →
      (∃ (e : loopCircle ≃ₜ frontier D₀.domain) (δ : freeLoop X),
        (∀ θ, ρ (δ θ) = D₀ (e θ)) ∧ ¬loopClassMeets δ x N) →
      ∃ (S : hD₀.DescendingSurgery) (e : loopCircle ≃ₜ frontier S.cell.domain)
        (δ : freeLoop X), (∀ θ, ρ (δ θ) = S.cell (e θ)) ∧ ¬loopClassMeets δ x N)
    (hD : NormalSingularCellData D BdM B)
    (hloop : ∃ (e : loopCircle ≃ₜ frontier D.domain) (δ : freeLoop X),
      (∀ θ, ρ (δ θ) = D (e θ)) ∧ ¬loopClassMeets δ x N) :
    ∃ (D' : SingularTwoCell M) (hD' : NormalSingularCellData D' BdM B),
      hD'.singularSet.complexity = 0 ∧ D'.IsNonsingular ∧
      doublePointSet D' D'.domain = ∅ ∧
      ∃ (e : loopCircle ≃ₜ frontier D'.domain) (δ : freeLoop X),
        (∀ θ, ρ (δ θ) = D' (e θ)) ∧ ¬loopClassMeets δ x N := by
  obtain ⟨D', hD', hzero, hD'loop⟩ :=
    exists_complexity_eq_zero_of_descendingSurgery step hD hloop
  exact ⟨D', hD', hzero, hD'.complexity_eq_zero_iff.mp hzero,
    hD'.doublePointSet_eq_empty_of_complexity_eq_zero hzero, hD'loop⟩

end NormalSingularCellData

end DifferentialGeometry.Topology.PiecewiseLinear
end

section
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem IsSphericalShell.exists_compression_of_essential_disk
    {X B₀ B₁ : Set (EuclideanSpace ℝ (Fin 3))} (hX : IsSphericalShell X B₀ B₁)
    (S : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite S.faces]
    (hS : IsCombinatorialManifold 2 S) (hconn : IsConnected S.space)
    (hsep : Separates S.space B₀ B₁) {D U : Set (EuclideanSpace ℝ (Fin 3))}
    {r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hmeet : D ∩ S.space = r '' stdSimplexBoundary 2)
    (hnon : ¬ (⟨Set.inclusion (hmeet.symm.subset.trans inter_subset_right),
      continuous_inclusion _⟩ : C(r '' stdSimplexBoundary 2, S.space)).Nullhomotopic)
    (hDX : D ⊆ interior X) (hU : IsOpen U) (hDU : D ⊆ U) :
    ∃ (N W D₀ D₁ : Set (EuclideanSpace ℝ (Fin 3)))
      (f : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3))
      (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
      (r₀ r₁ : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
      IsPLBall 3 N ∧ N ⊆ U ∧ N ⊆ interior X ∧ D ⊆ N ∧ D \ S.space ⊆ interior N ∧
      D ∩ frontier N = r '' stdSimplexBoundary 2 ∧ N ∈ 𝓝ˢ[S.space ∪ D] D ∧
      IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) N ∧
      (∀ x ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3), f (x, 0) = r x) ∧
      S.space ∩ N = W ∧ W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1) ∧
      IsPolyhedron W ∧ W ∈ 𝓝ˢ[S.space] (r '' stdSimplexBoundary 2) ∧
      IsPLHomeomorphOn ρ ((r '' stdSimplexBoundary 2) ×ˢ Icc (-1 : ℝ) 1) W ∧
      (∀ x ∈ r '' stdSimplexBoundary 2, ρ (x, 0) = x) ∧
      (∀ x ∈ stdSimplexBoundary 2, ∀ t ∈ Icc (-1 : ℝ) 1, ρ (r x, t) = f (x, t)) ∧
      IsPLHomeomorphOn r₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀ ∧
      IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁ ∧ Disjoint D₀ D₁ ∧
      frontier N = W ∪ D₀ ∪ D₁ ∧
      W ∩ D₀ = r₀ '' stdSimplexBoundary 2 ∧ W ∩ D₁ = r₁ '' stdSimplexBoundary 2 ∧
      r₀ '' stdSimplexBoundary 2 = ρ '' ((r '' stdSimplexBoundary 2) ×ˢ {(-1 : ℝ)}) ∧
      r₁ '' stdSimplexBoundary 2 = ρ '' ((r '' stdSimplexBoundary 2) ×ˢ {(1 : ℝ)}) ∧
      ∃ (P : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) (hPfin : P.faces.Finite),
        letI := hPfin.to_subtype
        let C := closure (S.space \ W) ∪ D₀ ∪ D₁
        IsCombinatorialManifold 2 P ∧ IsConnected P.space ∧ IsOrientable 2 P ∧
        IsTwoSided P.space ∧ P.space ⊆ C ∧ P.space ⊆ interior X ∧ Separates P.space B₀ B₁ ∧
        Homology.bettiOne P.space < Homology.bettiOne S.space ∧
        ∀ x ∈ P.space, connectedComponentIn C x = P.space := by
  obtain ⟨N, W, D₀, D₁, f, ρ, r₀, r₁, hN, hNU, hDN, hinside, hproper, hNnear,
    hf, hzero, hwall, hW, hWpoly, hWnear, hρ, hρzero, hcompatible,
    hr₀, hr₁, hdis, hfront, hmeet₀, hmeet₁, hbd₀, hbd₁⟩ :=
    hS.exists_compression_neighborhood_of_spanning_disk S hconn (by simp) hr hmeet
      (hU.inter isOpen_interior) (fun x hx => ⟨hDU hx, hDX hx⟩)
  have hNX : N ⊆ interior X := hNU.trans inter_subset_right
  refine ⟨N, W, D₀, D₁, f, ρ, r₀, r₁, hN, hNU.trans inter_subset_left, hNX, hDN,
    hinside, hproper, hNnear, hf, hzero, hwall, hW, hWpoly, hWnear, hρ, hρzero,
    hcompatible, hr₀, hr₁, hdis, hfront, hmeet₀, hmeet₁, hbd₀, hbd₁, ?_⟩
  exact hX.exists_separating_component_bettiOne_lt_of_spanning_disk S hS hconn hsep
    hr hmeet hnon hρ hρzero hN hwall hNX hr₀ hr₁ hdis hfront hmeet₀ hmeet₁ hbd₀ hbd₁

open Classical in
theorem IsSphericalShell.exists_separating_component_bettiOne_lt_of_loop_theorem
    (h252 : OrientableLoopTheorem) {X B₀ B₁ : Set (EuclideanSpace ℝ (Fin 3))}
    (hX : IsSphericalShell X B₀ B₁)
    (S : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite S.faces]
    (hS : IsCombinatorialManifold 2 S) (hconn : IsConnected S.space)
    (hnot : ¬ IsPLSphere 2 S.space) (hsep : Separates S.space B₀ B₁) :
    ∃ (P : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) (hPfin : P.faces.Finite),
      letI := hPfin.to_subtype
      IsCombinatorialManifold 2 P ∧ IsConnected P.space ∧ IsOrientable 2 P ∧
      IsTwoSided P.space ∧ P.space ⊆ interior X ∧ Separates P.space B₀ B₁ ∧
      Homology.bettiOne P.space < Homology.bettiOne S.space := by
  let _ : SimplyConnectedSpace (interior X) := hX.simplyConnectedSpace_interior
  have hSX := hX.subset_interior_of_separates hconn.isPreconnected hsep
  obtain ⟨D, r, hr, hDX, hmeet, _, hnon⟩ :=
    IsCombinatorialManifold.exists_essential_disk_in_neighborhood_of_loop_theorem
      h252 S hS (by simp) hconn hnot isOpen_interior hSX
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, P, hPfin, hP, hPc, hPo, hPt, _, hPX, hPsep, hβ, _⟩ :=
    hX.exists_compression_of_essential_disk S hS hconn hsep hr hmeet hnon hDX
      isOpen_interior hDX
  exact ⟨P, hPfin, hP, hPc, hPo, hPt, hPX, hPsep, hβ⟩

theorem spherical_shell_contains_separating_pl_sphere_of_orientable_loop_theorem (h252 : OrientableLoopTheorem) : SphericalShellContainsSeparatingPLSphere := by
  intro X B₀ B₁ hX
  obtain ⟨S, hSfin, hS, hSc, _, _, hSX, hsep, hmin⟩ :=
    hX.exists_connected_separating_surface_bettiOne_min
  let _ : Finite S.faces := hSfin.to_subtype
  have hsphere : IsPLSphere 2 S.space := by
    by_contra hnot
    obtain ⟨P, hPfin, hP, hPc, _, _, _, hPsep, hβ⟩ :=
      IsSphericalShell.exists_separating_component_bettiOne_lt_of_loop_theorem
        h252 hX S hS hSc hnot hsep
    exact (not_lt_of_ge (hmin P hPfin hP hPc hPsep)) hβ
  exact ⟨S.space, hsphere, hSX, hsep⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end

section
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u v

open Classical in
theorem exists_nonsingular_two_cell_of_sphere_boundary_map
    {X : Type u} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M BdM B : Set E} (ι : X → E)
    (hB : IsPLSphere 2 B) (hBBdM : B ⊆ BdM) {k : ℕ}
    (D : Fin k → Set E) (q : Fin k → (Fin 3 → ℝ) → E)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B)
    (hdisj : Pairwise (Function.onFun Disjoint D))
    [PathConnectedSpace (sphereWithDiskInteriorsRemoved B D)]
    (P₀ : sphereWithDiskInteriorsRemoved B D)
    (N : Subgroup (FundamentalGroup (sphereWithDiskInteriorsRemoved B D) P₀))
    [N.Normal]
    (L : freeLoop (sphereWithDiskInteriorsRemoved B D))
    (hL : ¬loopClassMeets L P₀ N)
    (hpush : ∀ (Δ : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ →
        Δ ⊆ BdM →
        ∃ D₁ : SingularTwoCell X,
          D₁.IsNonsingular ∧
          ι '' (D₁ '' D₁.domain) ⊆ M ∧
          Set.range (fun x => ι (D₁.boundary x)) = r '' stdSimplexBoundary 2 ∧
          ι '' (D₁ '' D₁.domain) ∩ BdM = r '' stdSimplexBoundary 2) :
    ∃ (D₁ : SingularTwoCell X)
        (L₁ : freeLoop (sphereWithDiskInteriorsRemoved B D)),
      D₁.IsNonsingular ∧
      ι '' (D₁ '' D₁.domain) ⊆ M ∧
      Set.range (fun x => ι (D₁.boundary x)) =
        Set.range (fun θ => (L₁ θ : E)) ∧
      ι '' (D₁ '' D₁.domain) ∩ BdM =
        Set.range (fun θ => (L₁ θ : E)) ∧
      ¬loopClassMeets L₁ P₀ N := by
  have hNne : N ≠ ⊤ := by
    intro hN
    apply hL
    apply (loopClassMeets_iff_carrier_subset L P₀ N).2
    intro g hg
    rw [hN]
    exact Subgroup.mem_top g
  have hi : ∃ i, ¬loopClassMeets (sphereBoundaryLoop q hB hq hDB hdisj i) P₀ N := by
    by_contra hi
    have hall : ∀ i,
        loopClassMeets (sphereBoundaryLoop q hB hq hDB hdisj i) P₀ N := by
      intro i
      by_contra hmeet
      exact hi ⟨i, hmeet⟩
    exact hNne (eq_top_of_boundaryLoops_mem_normal hB D q hq hDB hdisj P₀ N hall)
  obtain ⟨i, hi⟩ := hi
  obtain ⟨D₁, hD₁, hD₁M, hD₁boundary, hD₁intersection⟩ :=
    hpush (D i) (q i) (hq i) ((hDB i).trans hBBdM)
  let L₁ := sphereBoundaryLoop q hB hq hDB hdisj i
  have hL₁range : Set.range (fun θ => (L₁ θ : E)) =
      q i '' stdSimplexBoundary 2 :=
    sphereBoundaryLoop_range q hB hq hDB hdisj i
  refine ⟨D₁, L₁, hD₁, hD₁M, ?_, ?_, hi⟩
  · exact hD₁boundary.trans hL₁range.symm
  · exact hD₁intersection.trans hL₁range.symm

open Classical in
theorem exists_nonsingular_two_cell_of_sphere_boundary_double
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    {B : Set E} (hB : IsPLSphere 2 B)
    (hBBdM : B ⊆ (boundaryComplex 3 K).space) {k : ℕ}
    (D : Fin k → Set E) (q : Fin k → (Fin 3 → ℝ) → E)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B)
    (hdisj : Pairwise (Function.onFun Disjoint D))
    [PathConnectedSpace (sphereWithDiskInteriorsRemoved B D)]
    (P₀ : sphereWithDiskInteriorsRemoved B D)
    (N : Subgroup (FundamentalGroup (sphereWithDiskInteriorsRemoved B D) P₀))
    [N.Normal]
    (L : freeLoop (sphereWithDiskInteriorsRemoved B D))
    (hL : ¬loopClassMeets L P₀ N) :
    let _ := combinatorialChartedSpace (double 3 K)
      (isCombinatorialManifold_double_succ_succ K (n := 1) hK)
    (∀ (Δ : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ →
        Δ ⊆ (boundaryComplex 3 K).space →
        ∃ D₁ : SingularTwoCell (double 3 K).space,
          D₁.IsNonsingular ∧
          (fun z : (double 3 K).space => glueSnd E E z) '' (D₁ '' D₁.domain) ⊆ K.space ∧
          Set.range (fun x => glueSnd E E (D₁.boundary x)) =
            r '' stdSimplexBoundary 2 ∧
          (fun z : (double 3 K).space => glueSnd E E z) '' (D₁ '' D₁.domain) ∩
              (boundaryComplex 3 K).space = r '' stdSimplexBoundary 2) →
      ∃ (D₁ : SingularTwoCell (double 3 K).space)
          (L₁ : freeLoop (sphereWithDiskInteriorsRemoved B D)),
        D₁.IsNonsingular ∧
        (fun z : (double 3 K).space => glueSnd E E z) '' (D₁ '' D₁.domain) ⊆ K.space ∧
        Set.range (fun x => glueSnd E E (D₁.boundary x)) =
          Set.range (fun θ => (L₁ θ : E)) ∧
        (fun z : (double 3 K).space => glueSnd E E z) '' (D₁ '' D₁.domain) ∩
            (boundaryComplex 3 K).space = Set.range (fun θ => (L₁ θ : E)) ∧
        ¬loopClassMeets L₁ P₀ N := by
  dsimp only
  intro hpush
  let _ := combinatorialChartedSpace (double 3 K)
    (isCombinatorialManifold_double_succ_succ K (n := 1) hK)
  exact exists_nonsingular_two_cell_of_sphere_boundary_map
    (M := K.space) (BdM := (boundaryComplex 3 K).space)
    (X := (double 3 K).space)
    (fun z : (double 3 K).space => glueSnd E E z)
    hB hBBdM D q hq hDB hdisj P₀ N L hL hpush

open Classical in
theorem exists_nonsingular_two_cell_of_sphere_boundary
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E)
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) K.space]
    {B : Set E} (hB : IsPLSphere 2 B)
    (hBBdM : B ⊆ (boundaryComplex 3 K).space) {k : ℕ}
    (D : Fin k → Set E) (q : Fin k → (Fin 3 → ℝ) → E)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B)
    (hdisj : Pairwise (Function.onFun Disjoint D))
    [PathConnectedSpace (sphereWithDiskInteriorsRemoved B D)]
    (P₀ : sphereWithDiskInteriorsRemoved B D)
    (N : Subgroup (FundamentalGroup (sphereWithDiskInteriorsRemoved B D) P₀))
    [N.Normal]
    (L : freeLoop (sphereWithDiskInteriorsRemoved B D))
    (hL : ¬loopClassMeets L P₀ N)
    (hpush : ∀ (Δ : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ →
        Δ ⊆ (boundaryComplex 3 K).space →
        ∃ D₁ : SingularTwoCell K.space,
          D₁.IsNonsingular ∧
          Subtype.val '' (D₁ '' D₁.domain) ⊆ K.space ∧
          Set.range (fun x => (D₁.boundary x : E)) = r '' stdSimplexBoundary 2 ∧
          Subtype.val '' (D₁ '' D₁.domain) ∩ (boundaryComplex 3 K).space =
            r '' stdSimplexBoundary 2) :
    ∃ (D₁ : SingularTwoCell K.space)
        (L₁ : freeLoop (sphereWithDiskInteriorsRemoved B D)),
      D₁.IsNonsingular ∧
      Subtype.val '' (D₁ '' D₁.domain) ⊆ K.space ∧
      Set.range (fun x => (D₁.boundary x : E)) =
        Set.range (fun θ => (L₁ θ : E)) ∧
      Subtype.val '' (D₁ '' D₁.domain) ∩ (boundaryComplex 3 K).space =
        Set.range (fun θ => (L₁ θ : E)) ∧
      ¬loopClassMeets L₁ P₀ N :=
  exists_nonsingular_two_cell_of_sphere_boundary_map
    (M := K.space) (BdM := (boundaryComplex 3 K).space)
    (ι := (Subtype.val : K.space → E)) hB hBBdM D q hq hDB hdisj P₀ N L hL hpush

open Classical in
theorem exists_isPLHomeomorphOn_boundaryLoop_of_sphere_disks
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    {B V : Set E} (hB : IsPLSphere 2 B)
    (hBBdM : B ⊆ (boundaryComplex 3 K).space) {k : ℕ}
    (D : Fin k → Set E) (q : Fin k → (Fin 3 → ℝ) → E)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B) (hdisj : Pairwise (Function.onFun Disjoint D))
    (hV : V = sphereWithDiskInteriorsRemoved B D) [PathConnectedSpace V]
    (P₀ : V) (N : Subgroup (FundamentalGroup V P₀)) [N.Normal] (hN : N ≠ ⊤) :
    ∃ (g : (Fin 3 → ℝ) → E) (γ : freeLoop V),
      IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (g '' Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) ∧
      MapsTo g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) K.space ∧
      Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ∩ g ⁻¹' (boundaryComplex 3 K).space = stdSimplexBoundary 2 ∧
      g '' Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ∩ (boundaryComplex 3 K).space = g '' stdSimplexBoundary 2 ∧
      range (fun θ => (γ θ : E)) = g '' stdSimplexBoundary 2 ∧ ¬loopClassMeets γ P₀ N := by
  subst V
  have hi : ∃ i, ¬loopClassMeets (sphereBoundaryLoop q hB hq hDB hdisj i) P₀ N := by
    by_contra hnot
    apply hN
    apply eq_top_of_boundaryLoops_mem_normal hB D q hq hDB hdisj P₀ N
    intro i
    by_contra hi
    exact hnot ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hi
  have hboundary : IsPolyhedron (stdSimplexBoundary 2) := by
    have h := (isPLSphere_simplexBoundary_std 1).isPolyhedron
    rwa [simplexBoundary_stdVertices_space] at h
  have hmap : MapsTo (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) K.space :=
    (hq i).bijOn.mapsTo.mono_right
      ((hDB i).trans (hBBdM.trans (boundaryComplex_space_subset 3 K)))
  have hbdmap : MapsTo (q i) (stdSimplexBoundary 2) (boundaryComplex 3 K).space :=
    fun _ hx => hBBdM (hDB i ((hq i).bijOn.mapsTo hx.1))
  obtain ⟨g, hg, hgmap, hfix, hpre, htrace⟩ :=
    hK.exists_isPLHomeomorphOn_eqOn_preimage_boundary K (isPLBall_stdSimplex 2).isPolyhedron
      hboundary (fun _ hx => hx.1) (hq i).isPiecewiseAffineOn (hq i).bijOn.injOn hmap hbdmap
  refine ⟨g, sphereBoundaryLoop q hB hq hDB hdisj i, hg, hgmap, hpre,
    htrace.trans hfix.image_eq.symm, ?_, hi⟩
  exact (sphereBoundaryLoop_range q hB hq hDB hdisj i).trans hfix.image_eq.symm

namespace NormalSystem

open Classical in
theorem exists_isPLHomeomorphOn_boundaryLoop_of_isPLSphere_boundaryComponent
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : NormalSystem E) (hB : IsPLSphere 2 S.boundaryComponent) :
    ∃ (g : (Fin 3 → ℝ) → E) (γ : freeLoop S.boundaryNeighborhoodSpace)
      (r : Path S.basepoint (γ 0)),
      IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (g '' Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) ∧
      MapsTo g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) S.manifoldComplex.space ∧
      Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ∩ g ⁻¹' S.boundaryComplex.space = stdSimplexBoundary 2 ∧
      g '' Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ∩ S.boundaryComplex.space = g '' stdSimplexBoundary 2 ∧
      range (fun θ => (γ θ : E)) = g '' stdSimplexBoundary 2 ∧
      ¬conjugacyClassMeets (normalSystemLoopConjugacyClass S.basepoint γ r) S.normalSubgroup := by
  let _ : Finite S.manifoldComplex.faces := S.manifoldComplex_faces_finite.to_subtype
  let _ : PathConnectedSpace S.boundaryNeighborhoodSpace :=
    S.boundaryNeighborhoodPathConnectedSpace
  let _ : S.normalSubgroup.Normal := S.normal
  obtain ⟨k, D, q, hq, hDB, hdisj, heq, -, -⟩ :=
    S.exists_sphereWithDiskInteriorsRemoved_eq_boundaryNeighborhood hB
  have hN : S.normalSubgroup ≠ ⊤ := by
    intro heqN
    apply S.loopClass_avoids_normal
    apply (conjugacyClassMeets_iff_carrier_subset _ S.normalSubgroup).mpr
    rw [heqN]
    exact subset_univ _
  have hBBdM : S.boundaryComponent ⊆ S.boundaryComplex.space :=
    connectedComponentIn_subset _ _
  obtain ⟨g, γ, hg, hgmap, hpre, htrace, hrange, havoid⟩ :=
    exists_isPLHomeomorphOn_boundaryLoop_of_sphere_disks
      (V := S.boundaryNeighborhoodSpace) S.manifoldComplex S.isManifold
      hB hBBdM D q hq hDB hdisj heq.symm S.basepoint S.normalSubgroup hN
  let r : Path S.basepoint (γ 0) := PathConnectedSpace.somePath _ _
  refine ⟨g, γ, r, hg, hgmap, hpre, htrace, hrange, ?_⟩
  have hclass := DifferentialGeometry.Topology.LoopSpace.conjugacyClass_eq_mk_loopRepresentativeAlong r ⟨γ, rfl⟩
  change ¬conjugacyClassMeets (DifferentialGeometry.Topology.LoopSpace.conjugacyClass γ S.basepoint) S.normalSubgroup at havoid
  rwa [hclass] at havoid

open Classical in
theorem nonempty_embeddedDisk_of_isPLSphere_boundaryComponent
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : NormalSystem E) (hB : IsPLSphere 2 S.boundaryComponent) : Nonempty (EmbeddedDisk S) := by
  obtain ⟨g, γ, r, hg, hgmap, -, htrace, hrange, havoid⟩ :=
    S.exists_isPLHomeomorphOn_boundaryLoop_of_isPLSphere_boundaryComponent hB
  obtain ⟨T, hT, hcard, -, -, -⟩ := exists_affineIndependent_openSimplex_subset
    (n := 1) (by simp) (0 : EuclideanSpace ℝ (Fin 2)) Filter.univ_mem
  let P := convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))
  have hP : IsPLBall 2 P := isPLBall_convexHull_of_affineIndependent T hT hcard
  obtain ⟨p, hp⟩ := hP
  let f := g ∘ Function.invFunOn p (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
  have hf : IsPLHomeomorphOn f P (g '' Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) := hp.symm.trans hg
  have hfront : p '' stdSimplexBoundary 2 = frontier P :=
    hp.image_stdSimplexBoundary
  have hboundary : f '' frontier P = g '' stdSimplexBoundary 2 := by
    rw [← hfront, image_image]
    apply EqOn.image_eq
    intro x hx
    exact congrArg g (hp.bijOn.invOn_invFunOn.1 hx.1)
  have hPL : IsPLHomeomorphOn f P (f '' P) := hf.image_eq.symm ▸ hf
  have hinter : f '' P ∩ S.boundaryComplex.space = f '' frontier P := by
    rw [hf.image_eq, hboundary]
    exact htrace
  have hfrontP : frontier P ⊆ P :=
    (show IsPLBall 2 P from ⟨p, hp⟩).isPolyhedron.isClosed.frontier_subset
  have hpre : P ∩ f ⁻¹' S.boundaryComplex.space = frontier P := by
    apply Subset.antisymm
    · rintro x ⟨hxP, hfx⟩
      obtain ⟨y, hy, hfy⟩ := hinter.subset ⟨mem_image_of_mem f hxP, hfx⟩
      exact (hf.bijOn.injOn (hfrontP hy) hxP hfy) ▸ hy
    · intro x hx
      exact ⟨hfrontP hx, (hinter.symm.subset (mem_image_of_mem f hx)).2⟩
  exact ⟨
    { domain := P
      isPLBall_domain := ⟨p, hp⟩
      map := f
      isPLHomeomorphOn := hPL
      mapsTo := hgmap.comp hp.symm.bijOn.mapsTo
      boundaryLoop := γ
      boundary_range := hrange.trans hboundary.symm
      boundary_preimage := hpre
      connector := r
      loopClass_avoids_normal := havoid }⟩

open Classical in
theorem exists_isPLHomeomorphOn_boundaryLoop_of_comap_of_isPLSphere
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (S : NormalSystem E) (hB : IsPLSphere 2 S.boundaryComponent)
    (hSK : S.manifoldComplex.space ⊆ K.space)
    (hBK : S.boundaryNeighborhood.space ⊆ (PiecewiseLinear.boundaryComplex 3 K).space)
    {V : Set E} (β : C(S.boundaryNeighborhoodSpace, V))
    (hβ : ∀ x, (β x : E) = (x : E)) {y : V} (hb : β S.basepoint = y)
    (N : Subgroup (FundamentalGroup V y)) [N.Normal]
    (hN : S.normalSubgroup = N.comap (FundamentalGroup.mapOfEq β hb)) :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → E)
      (γ : freeLoop V) (r : Path y (γ 0)),
      IsPLBall 2 P ∧ IsPLHomeomorphOn f P (f '' P) ∧ MapsTo f P K.space ∧
      P ∩ f ⁻¹' (PiecewiseLinear.boundaryComplex 3 K).space = frontier P ∧
      f '' P ∩ (PiecewiseLinear.boundaryComplex 3 K).space = f '' frontier P ∧
      range (fun θ => (γ θ : E)) = f '' frontier P ∧
      ¬conjugacyClassMeets (normalSystemLoopConjugacyClass y γ r) N := by
  let A := Classical.choice (S.nonempty_embeddedDisk_of_isPLSphere_boundaryComponent hB)
  obtain ⟨γ, r, hrange, havoid⟩ := A.exists_boundaryLoop_of_comap β hβ hb N hN
  have hpre := A.preimage_boundaryComplex_eq K hK hSK hBK
  refine ⟨A.domain, A.map, γ, r, A.isPLBall_domain, A.isPLHomeomorphOn,
    A.mapsTo.mono_right hSK, hpre, ?_, hrange, havoid⟩
  rw [← image_inter_preimage, hpre]

end NormalSystem

end DifferentialGeometry.Topology.PiecewiseLinear
end

section
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open CategoryTheory in
theorem fundamentalGroupChangeBasepoint_loopRepresentativeAlong
    {X : Type*} [TopologicalSpace X] {x y z : X}
    (β : Path x y) (q : Path y z) (γ : basedCircleLoop z) :
    fundamentalGroupChangeBasepoint β (loopRepresentativeAlong q γ) =
      loopRepresentativeAlong (β.trans q) γ := by
  let b : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := ⟦β⟧
  let c : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk z := ⟦q⟧
  let g : FundamentalGroup X z := basedCircleFundamentalGroupClass γ
  apply CategoryTheory.End.ext
  change (b ≫ ((c ≫ g.asHom) ≫ Groupoid.inv c)) ≫ Groupoid.inv b =
    ((b ≫ c) ≫ g.asHom) ≫ Groupoid.inv (b ≫ c)
  simp [Category.assoc]

open Classical in
theorem normalSystemLoopConjugacyClass_comap_changeBasepoint_iff
    {X : Type*} [TopologicalSpace X] {x y : X}
    (β : Path x y) (γ : freeLoop X) (q : Path y (γ 0))
    (N : Subgroup (FundamentalGroup X x)) [N.Normal] :
    conjugacyClassMeets (normalSystemLoopConjugacyClass y γ q)
        (N.comap (fundamentalGroupChangeBasepoint β).toMonoidHom) ↔
      conjugacyClassMeets (normalSystemLoopConjugacyClass x γ (β.trans q)) N := by
  constructor
  · intro h
    have hmem := (conjugacyClassMeets_iff_carrier_subset _
      (N.comap (fundamentalGroupChangeBasepoint β).toMonoidHom)).mp h
        (ConjClasses.mem_carrier_iff_mk_eq.mpr rfl)
    change fundamentalGroupChangeBasepoint β (loopRepresentativeAlong q ⟨γ, rfl⟩) ∈ N at hmem
    rw [fundamentalGroupChangeBasepoint_loopRepresentativeAlong] at hmem
    exact ⟨_, ConjClasses.mem_carrier_iff_mk_eq.mpr rfl, hmem⟩
  · intro h
    have hmem := (conjugacyClassMeets_iff_carrier_subset _ N).mp h
      (ConjClasses.mem_carrier_iff_mk_eq.mpr rfl)
    refine ⟨loopRepresentativeAlong q ⟨γ, rfl⟩,
      ConjClasses.mem_carrier_iff_mk_eq.mpr rfl, ?_⟩
    change fundamentalGroupChangeBasepoint β (loopRepresentativeAlong q ⟨γ, rfl⟩) ∈ N
    rw [fundamentalGroupChangeBasepoint_loopRepresentativeAlong]
    exact hmem

namespace NormalSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
noncomputable def atBoundaryLoop (S : NormalSystem E) : NormalSystem E := by
  let _ : S.normalSubgroup.Normal := S.normal
  refine { S with
    basepoint := S.boundaryLoop 0
    connector := Path.refl _
    normalSubgroup := S.normalSubgroup.comap
      (fundamentalGroupChangeBasepoint S.connector).toMonoidHom
    normal := inferInstance
    loopClass_avoids_normal := ?_ }
  intro h
  have h' := (normalSystemLoopConjugacyClass_comap_changeBasepoint_iff
    S.connector S.boundaryLoop (Path.refl _) S.normalSubgroup).mp h
  rw [S.loopConjugacyClass_eq_of_connector] at h'
  exact S.loopClass_avoids_normal h'

@[simp]
theorem atBoundaryLoop_basepoint (S : NormalSystem E) :
    S.atBoundaryLoop.basepoint = S.atBoundaryLoop.boundaryLoop 0 :=
  rfl

@[simp]
theorem atBoundaryLoop_sourceComplex (S : NormalSystem E) :
    S.atBoundaryLoop.sourceComplex = S.sourceComplex :=
  rfl

@[simp]
theorem atBoundaryLoop_singularMap (S : NormalSystem E) :
    S.atBoundaryLoop.singularMap = S.singularMap :=
  rfl

@[simp]
theorem atBoundaryLoop_complexity (S : NormalSystem E) :
    S.atBoundaryLoop.complexity = S.complexity :=
  rfl

@[simp]
theorem atBoundaryLoop_boundaryComplex (S : NormalSystem E) :
    S.atBoundaryLoop.boundaryComplex = S.boundaryComplex :=
  rfl

@[simp]
theorem atBoundaryLoop_normalSubgroup (S : NormalSystem E) :
    S.atBoundaryLoop.normalSubgroup = S.normalSubgroup.comap
      (fundamentalGroupChangeBasepoint S.connector).toMonoidHom :=
  rfl

open Classical in
noncomputable def NonsingularCell.ofAtBoundaryLoop {S : NormalSystem E}
    (D : NonsingularCell S.atBoundaryLoop) : NonsingularCell S := by
  let _ : S.normalSubgroup.Normal := S.normal
  refine { D with
    connector := S.connector.trans D.connector
    loopClass_avoids_normal := ?_ }
  intro h
  apply D.loopClass_avoids_normal
  exact (normalSystemLoopConjugacyClass_comap_changeBasepoint_iff
    S.connector D.boundaryLoop D.connector S.normalSubgroup).mpr h

@[simp]
theorem NonsingularCell.ofAtBoundaryLoop_sourceComplex {S : NormalSystem E}
    (D : NonsingularCell S.atBoundaryLoop) : D.ofAtBoundaryLoop.sourceComplex = D.sourceComplex :=
  rfl

@[simp]
theorem NonsingularCell.ofAtBoundaryLoop_vertexMap {S : NormalSystem E}
    (D : NonsingularCell S.atBoundaryLoop) : D.ofAtBoundaryLoop.vertexMap = D.vertexMap :=
  rfl

@[simp]
theorem NonsingularCell.ofAtBoundaryLoop_boundaryLoop {S : NormalSystem E}
    (D : NonsingularCell S.atBoundaryLoop) : D.ofAtBoundaryLoop.boundaryLoop = D.boundaryLoop :=
  rfl

open Classical in
noncomputable def EmbeddedDisk.ofAtBoundaryLoop {S : NormalSystem E}
    (D : EmbeddedDisk S.atBoundaryLoop) : EmbeddedDisk S := by
  let _ : S.normalSubgroup.Normal := S.normal
  refine { D with
    connector := S.connector.trans D.connector
    loopClass_avoids_normal := ?_ }
  intro h
  apply D.loopClass_avoids_normal
  exact (normalSystemLoopConjugacyClass_comap_changeBasepoint_iff
    S.connector D.boundaryLoop D.connector S.normalSubgroup).mpr h

@[simp]
theorem EmbeddedDisk.ofAtBoundaryLoop_domain {S : NormalSystem E}
    (D : EmbeddedDisk S.atBoundaryLoop) : D.ofAtBoundaryLoop.domain = D.domain :=
  rfl

@[simp]
theorem EmbeddedDisk.ofAtBoundaryLoop_map {S : NormalSystem E}
    (D : EmbeddedDisk S.atBoundaryLoop) : D.ofAtBoundaryLoop.map = D.map :=
  rfl

@[simp]
theorem EmbeddedDisk.ofAtBoundaryLoop_boundaryLoop {S : NormalSystem E}
    (D : EmbeddedDisk S.atBoundaryLoop) :
    D.ofAtBoundaryLoop.boundaryLoop = D.boundaryLoop :=
  rfl

theorem nonempty_embeddedDisk_of_atBoundaryLoop {S : NormalSystem E}
    (h : Nonempty (EmbeddedDisk S.atBoundaryLoop)) : Nonempty (EmbeddedDisk S) :=
  h.map EmbeddedDisk.ofAtBoundaryLoop

theorem nonempty_nonsingularCell_of_atBoundaryLoop {S : NormalSystem E}
    (h : Nonempty (NonsingularCell S.atBoundaryLoop)) : Nonempty (NonsingularCell S) :=
  h.map NonsingularCell.ofAtBoundaryLoop

end NormalSystem

end DifferentialGeometry.Topology.PiecewiseLinear
end

section
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_embeddedDisk_of_stallings_induction
    (lemmaTwo :
      ∀ {M M' : ℕ} {S : NormalSystem (EuclideanSpace ℝ (Fin M))}
        {T : NormalSystem (EuclideanSpace ℝ (Fin M'))},
        NormalSystem.DoubleCoverReduction S T →
        T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
          frontier T.sourceComplex.space →
        T.basepoint = T.boundaryLoop 0 →
        Nonempty (NormalSystem.EmbeddedDisk T) → Nonempty (NormalSystem.EmbeddedDisk S))
    {N : ℕ} (S : NormalSystem (EuclideanSpace ℝ (Fin N)))
    (hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space) :
    Nonempty (NormalSystem.EmbeddedDisk S) := by
  have inductionStatement :
      ∀ k : ℕ, ∀ (M : ℕ) (R : NormalSystem (EuclideanSpace ℝ (Fin M))),
        R.complexity = k →
        R.sourceComplex.space ∩ R.singularMap ⁻¹' R.boundaryComplex.space =
          frontier R.sourceComplex.space →
        R.basepoint = R.boundaryLoop 0 → Nonempty (NormalSystem.EmbeddedDisk R) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k inductionHypothesis =>
        intro M R hcomplexity hproperR hbaseR
        by_cases sphereBoundary : IsPLSphere 2 R.boundaryComponent
        · exact R.nonempty_embeddedDisk_of_isPLSphere_boundaryComponent sphereBoundary
        · obtain ⟨M', T, ⟨reduction⟩, hbaseT, hproperT⟩ :=
            R.exists_doubleCoverReduction_of_boundaryComponent_not_isPLSphere
              hproperR hbaseR sphereBoundary
          refine lemmaTwo reduction hproperT hbaseT ?_
          exact inductionHypothesis T.complexity
            (by simpa only [hcomplexity] using reduction.complexity_lt) M' T rfl hproperT hbaseT
  exact NormalSystem.nonempty_embeddedDisk_of_atBoundaryLoop
    (inductionStatement S.atBoundaryLoop.complexity N S.atBoundaryLoop rfl hproper rfl)

theorem exists_embeddedDisk_of_stallings_induction_general
    (lemmaTwo :
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        {M : ℕ} {S : NormalSystem F} {T : NormalSystem (EuclideanSpace ℝ (Fin M))},
        NormalSystem.DoubleCoverReduction S T →
        T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
          frontier T.sourceComplex.space →
        T.basepoint = T.boundaryLoop 0 →
        Nonempty (NormalSystem.EmbeddedDisk T) → Nonempty (NormalSystem.EmbeddedDisk S))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : NormalSystem E)
    (hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space) :
    Nonempty (NormalSystem.EmbeddedDisk S) := by
  have normalised : ∀ R : NormalSystem E,
      R.sourceComplex.space ∩ R.singularMap ⁻¹' R.boundaryComplex.space =
        frontier R.sourceComplex.space →
      R.basepoint = R.boundaryLoop 0 → Nonempty (NormalSystem.EmbeddedDisk R) := by
    intro R hproperR hbaseR
    by_cases sphereBoundary : IsPLSphere 2 R.boundaryComponent
    · exact R.nonempty_embeddedDisk_of_isPLSphere_boundaryComponent sphereBoundary
    · obtain ⟨M, T, ⟨reduction⟩, hbaseT, hproperT⟩ :=
        R.exists_doubleCoverReduction_of_boundaryComponent_not_isPLSphere
          hproperR hbaseR sphereBoundary
      exact lemmaTwo reduction hproperT hbaseT
        (exists_embeddedDisk_of_stallings_induction
          (fun reduction' hproper' hbase' hdisk' => lemmaTwo reduction' hproper' hbase' hdisk')
          T hproperT)
  exact NormalSystem.nonempty_embeddedDisk_of_atBoundaryLoop
    (normalised S.atBoundaryLoop hproper rfl)

theorem nonempty_embeddedDisk_of_lemmaTwo_of_properness
    (lemmaTwo :
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        {M : ℕ} {S : NormalSystem F} {T : NormalSystem (EuclideanSpace ℝ (Fin M))},
        NormalSystem.DoubleCoverReduction S T →
        T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
          frontier T.sourceComplex.space →
        T.basepoint = T.boundaryLoop 0 →
        Nonempty (NormalSystem.EmbeddedDisk T) → Nonempty (NormalSystem.EmbeddedDisk S))
    (properness :
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        (S : NormalSystem F),
        S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
          frontier S.sourceComplex.space) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (S : NormalSystem E), Nonempty (NormalSystem.EmbeddedDisk S) :=
  fun S => exists_embeddedDisk_of_stallings_induction_general
    (fun reduction hproper' hbase' hdisk' => lemmaTwo reduction hproper' hbase' hdisk')
    S (properness S)

theorem orientable_loop_theorem_of_lemma_two
    (lemmaTwo :
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        {M : ℕ} {S : NormalSystem F} {T : NormalSystem (EuclideanSpace ℝ (Fin M))},
        NormalSystem.DoubleCoverReduction S T →
        T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
          frontier T.sourceComplex.space →
        T.basepoint = T.boundaryLoop 0 →
        Nonempty (NormalSystem.EmbeddedDisk T) → Nonempty (NormalSystem.EmbeddedDisk S)) :
    OrientableLoopTheorem :=
  orientable_loop_theorem_of_normal_system_disk fun S hproper =>
    exists_embeddedDisk_of_stallings_induction_general lemmaTwo S hproper

end DifferentialGeometry.Topology.PiecewiseLinear
end

section
namespace DifferentialGeometry.Topology.PiecewiseLinear

def LemmaTwoStatement : Prop :=
  ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {M : ℕ} {S : NormalSystem F} {T : NormalSystem (EuclideanSpace ℝ (Fin M))},
    NormalSystem.DoubleCoverReduction S T →
    T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
      frontier T.sourceComplex.space →
    T.basepoint = T.boundaryLoop 0 →
    Nonempty (NormalSystem.EmbeddedDisk T) → Nonempty (NormalSystem.EmbeddedDisk S)

theorem spherical_shell_contains_separating_pl_sphere_of_lemma_two (lemmaTwo : LemmaTwoStatement) : SphericalShellContainsSeparatingPLSphere :=
  spherical_shell_contains_separating_pl_sphere_of_orientable_loop_theorem (orientable_loop_theorem_of_lemma_two lemmaTwo)

end DifferentialGeometry.Topology.PiecewiseLinear
end

section
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
def GeneralPositionInDoubleStatement : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : NormalSystem E),
    let K := S.manifoldComplex
    letI : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
    letI := combinatorialChartedSpace (double 3 K)
      (isCombinatorialManifold_double_succ_succ K S.isManifold)
    let ι := simplicialMap K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id)
    let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
    let Bd := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹'
      (ι '' (PiecewiseLinear.boundaryComplex 3 K).space)
    let B := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹'
      (ι '' S.boundaryNeighborhood.space)
    ∀ (G : SingularTwoCell (double 3 K).space)
      (β : ContinuousMap loopCircle (frontier G.domain))
      (γ : freeLoop S.boundaryNeighborhoodSpace),
      (∀ x ∈ G.domain, ∃ U ∈ 𝓝[G.domain] x, Set.InjOn G U) →
      (∀ y, (G.domain ∩ G ⁻¹' {y}).encard ≤ 2) →
      Set.range G.boundary ⊆ B →
      G '' G.domain ∩ Bd = Set.range G.boundary →
      MapsTo G G.domain C →
      G.domain ∩ G ⁻¹' Bd = frontier G.domain →
      Function.Surjective β →
      (∀ θ, ((G (β θ) : (double 3 K).space) : E × E × ℝ) = ι (γ θ)) →
      ¬loopClassMeets γ S.basepoint S.normalSubgroup →
      ∃ (A : SingularTwoCell (double 3 K).space) (_ : NormalSingularCellData A Bd B),
        A.domain = G.domain ∧ MapsTo A A.domain C ∧
        (∀ z ∈ Set.range A.boundary, B ∈ 𝓝[Bd] z) ∧
        ∃ (c : loopCircle ≃ₜ frontier A.domain) (δ : freeLoop S.boundaryNeighborhoodSpace),
          (∀ θ, ((A (c θ) : (double 3 K).space) : E × E × ℝ) = ι (δ θ)) ∧
            ¬loopClassMeets δ S.basepoint S.normalSubgroup

open Classical in
def DescentStepStatement : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : NormalSystem E),
    let K := S.manifoldComplex
    letI : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
    letI := combinatorialChartedSpace (double 3 K)
      (isCombinatorialManifold_double_succ_succ K S.isManifold)
    let ι := simplicialMap K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id)
    let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
    let Bd := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹'
      (ι '' (PiecewiseLinear.boundaryComplex 3 K).space)
    let B := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹'
      (ι '' S.boundaryNeighborhood.space)
    ∀ (D₀ : SingularTwoCell (double 3 K).space) (hD₀ : NormalSingularCellData D₀ Bd B),
      hD₀.singularSet.complexity ≠ 0 →
      MapsTo D₀ D₀.domain C →
      (∀ z ∈ Set.range D₀.boundary, B ∈ 𝓝[Bd] z) →
      (∃ (c : loopCircle ≃ₜ frontier D₀.domain) (δ : freeLoop S.boundaryNeighborhoodSpace),
        (∀ θ, ((D₀ (c θ) : (double 3 K).space) : E × E × ℝ) = ι (δ θ)) ∧
          ¬loopClassMeets δ S.basepoint S.normalSubgroup) →
      ∃ Sg : hD₀.DescendingSurgery,
        MapsTo Sg.cell Sg.cell.domain C ∧
        (∀ z ∈ Set.range Sg.cell.boundary, B ∈ 𝓝[Bd] z) ∧
        ∃ (c : loopCircle ≃ₜ frontier Sg.cell.domain)
          (δ : freeLoop S.boundaryNeighborhoodSpace),
          (∀ θ, ((Sg.cell (c θ) : (double 3 K).space) : E × E × ℝ) = ι (δ θ)) ∧
            ¬loopClassMeets δ S.basepoint S.normalSubgroup

theorem lemmaTwoStatement_of_generalPosition_of_descentStep
    (generalPosition : GeneralPositionInDoubleStatement)
    (descentStep : DescentStepStatement) :
    LemmaTwoStatement := by
  classical
  intro F _ _ _ M S T R _ _ hdisk
  obtain ⟨D⟩ := hdisk
  let K := S.manifoldComplex
  let _ : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
  let _ := combinatorialChartedSpace (double 3 K)
    (isCombinatorialManifold_double_succ_succ K S.isManifold)
  let ι := simplicialMap K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id)
  let C := ((↑) : (double 3 K).space → F × F × ℝ) ⁻¹' (ι '' K.space)
  let Bd := ((↑) : (double 3 K).space → F × F × ℝ) ⁻¹'
    (ι '' (PiecewiseLinear.boundaryComplex 3 K).space)
  let B := ((↑) : (double 3 K).space → F × F × ℝ) ⁻¹'
    (ι '' S.boundaryNeighborhood.space)
  obtain ⟨G, γ, q, β, -, -, -, hmapC, hproperC, hloc, hcard, havoid, hβsurj, hβ⟩ :=
    R.toDoubleCoverDiagram.exists_projected_singular_two_cell_with_boundaryLoop_lift D
  have hfrontC : frontier C = Bd := by
    have hC : C = ((↑) : (double 3 K).space → F × F × ℝ) ⁻¹'
        (glued₂ K (PiecewiseLinear.boundaryComplex 3 K) id).space := by
      rw [glued₂_space]
    rw [hC]
    exact frontier_preimage_glued₂_space_in_double K S.isManifold
  have havoidγ : ¬loopClassMeets γ S.basepoint S.normalSubgroup := by
    have h := havoid
    rw [normalSystemLoopConjugacyClass_eq_conjugacyClass γ q] at h
    exact h
  have hBsub : Set.range G.boundary ⊆ B := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨θ, rfl⟩ := hβsurj x
    exact ⟨(γ θ : F), (γ θ).2, (hβ θ).symm⟩
  have hproperBd : G.domain ∩ G ⁻¹' Bd = frontier G.domain := by
    rw [← hfrontC]
    exact hproperC
  have hinterBd : G '' G.domain ∩ Bd = Set.range G.boundary := by
    rw [← image_inter_preimage, hproperBd]
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ => ⟨⟨x, hx⟩, hxy⟩, fun ⟨x, hxy⟩ => ⟨x, x.2, hxy⟩⟩
  obtain ⟨A, hA, -, hAside, hAbuffer, hAloop⟩ :=
    generalPosition S G β γ (Covering.isLocallyInjective_domRestrict_iff.mp hloc) hcard
      hBsub hinterBd hmapC hproperBd hβsurj hβ havoidγ
  obtain ⟨A', hA', -, hnonsingular, -, hside, -, hloop⟩ :=
    NormalSingularCellData.exists_complexity_eq_zero_of_descendingSurgery_of_motive
      (fun A₀ _ => MapsTo A₀ A₀.domain C ∧
        (∀ z ∈ Set.range A₀.boundary, B ∈ 𝓝[Bd] z) ∧
        ∃ (c : loopCircle ≃ₜ frontier A₀.domain) (δ : freeLoop S.boundaryNeighborhoodSpace),
          (∀ θ, ((A₀ (c θ) : (double 3 K).space) : F × F × ℝ) = ι (δ θ)) ∧
            ¬loopClassMeets δ S.basepoint S.normalSubgroup)
      (fun A₀ hA₀ hcomplexity hmotive =>
        descentStep S A₀ hA₀ hcomplexity hmotive.1 hmotive.2.1 hmotive.2.2)
      hA ⟨hAside, hAbuffer, hAloop⟩
  refine S.exists_embeddedDisk_of_nonsingular_two_cell_in_double A' hnonsingular ?_
    hA'.image_inter_boundary hloop
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact hside hx

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

def LemmaTwoBufferedStatement : Prop :=
  ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {M : ℕ} {S : NormalSystem F} {T : NormalSystem (EuclideanSpace ℝ (Fin M))}
    (R : NormalSystem.DoubleCoverReduction S T),
    T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
      frontier T.sourceComplex.space →
    T.basepoint = T.boundaryLoop 0 →
    (∀ x ∈ T.boundaryNeighborhood.space,
      S.boundaryNeighborhood.space ∈ 𝓝[S.boundaryComplex.space] (R.projection x)) →
    Nonempty (NormalSystem.EmbeddedDisk T) → Nonempty (NormalSystem.EmbeddedDisk S)

theorem lemmaTwoBufferedStatement_of_lemmaTwoStatement (lemmaTwo : LemmaTwoStatement) :
    LemmaTwoBufferedStatement :=
  fun R hproper hbase _ hdisk => lemmaTwo R hproper hbase hdisk

theorem exists_embeddedDisk_of_stallings_induction_buffered
    (lemmaTwo :
      ∀ {M M' : ℕ} {S : NormalSystem (EuclideanSpace ℝ (Fin M))}
        {T : NormalSystem (EuclideanSpace ℝ (Fin M'))}
        (R : NormalSystem.DoubleCoverReduction S T),
        T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
          frontier T.sourceComplex.space →
        T.basepoint = T.boundaryLoop 0 →
        (∀ x ∈ T.boundaryNeighborhood.space,
          S.boundaryNeighborhood.space ∈ 𝓝[S.boundaryComplex.space] (R.projection x)) →
        Nonempty (NormalSystem.EmbeddedDisk T) → Nonempty (NormalSystem.EmbeddedDisk S))
    {N : ℕ} (S : NormalSystem (EuclideanSpace ℝ (Fin N)))
    (hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space) :
    Nonempty (NormalSystem.EmbeddedDisk S) := by
  have inductionStatement :
      ∀ k : ℕ, ∀ (M : ℕ) (R : NormalSystem (EuclideanSpace ℝ (Fin M))),
        R.complexity = k →
        R.sourceComplex.space ∩ R.singularMap ⁻¹' R.boundaryComplex.space =
          frontier R.sourceComplex.space →
        R.basepoint = R.boundaryLoop 0 → Nonempty (NormalSystem.EmbeddedDisk R) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k inductionHypothesis =>
        intro M R hcomplexity hproperR hbaseR
        by_cases sphereBoundary : IsPLSphere 2 R.boundaryComponent
        · exact R.nonempty_embeddedDisk_of_isPLSphere_boundaryComponent sphereBoundary
        · obtain ⟨M', T, reduction, hbaseT, hproperT, hbufferT⟩ :=
            R.exists_doubleCoverReduction_boundary_mem_nhdsWithin_of_not_isPLSphere
              hproperR hbaseR sphereBoundary
          refine lemmaTwo reduction hproperT hbaseT hbufferT ?_
          exact inductionHypothesis T.complexity
            (by simpa only [hcomplexity] using reduction.complexity_lt) M' T rfl hproperT hbaseT
  exact NormalSystem.nonempty_embeddedDisk_of_atBoundaryLoop
    (inductionStatement S.atBoundaryLoop.complexity N S.atBoundaryLoop rfl hproper rfl)

theorem exists_embeddedDisk_of_stallings_induction_general_buffered
    (lemmaTwo : LemmaTwoBufferedStatement)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : NormalSystem E)
    (hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space) :
    Nonempty (NormalSystem.EmbeddedDisk S) := by
  have normalised : ∀ R : NormalSystem E,
      R.sourceComplex.space ∩ R.singularMap ⁻¹' R.boundaryComplex.space =
        frontier R.sourceComplex.space →
      R.basepoint = R.boundaryLoop 0 → Nonempty (NormalSystem.EmbeddedDisk R) := by
    intro R hproperR hbaseR
    by_cases sphereBoundary : IsPLSphere 2 R.boundaryComponent
    · exact R.nonempty_embeddedDisk_of_isPLSphere_boundaryComponent sphereBoundary
    · obtain ⟨M, T, reduction, hbaseT, hproperT, hbufferT⟩ :=
        R.exists_doubleCoverReduction_boundary_mem_nhdsWithin_of_not_isPLSphere
          hproperR hbaseR sphereBoundary
      exact lemmaTwo reduction hproperT hbaseT hbufferT
        (exists_embeddedDisk_of_stallings_induction_buffered
          (fun reduction' hproper' hbase' hbuffer' hdisk' =>
            lemmaTwo reduction' hproper' hbase' hbuffer' hdisk')
          T hproperT)
  exact NormalSystem.nonempty_embeddedDisk_of_atBoundaryLoop
    (normalised S.atBoundaryLoop hproper rfl)

theorem orientable_loop_theorem_of_lemma_two_buffered (lemmaTwo : LemmaTwoBufferedStatement) : OrientableLoopTheorem :=
  orientable_loop_theorem_of_normal_system_disk fun S hproper =>
    exists_embeddedDisk_of_stallings_induction_general_buffered lemmaTwo S hproper

theorem spherical_shell_contains_separating_pl_sphere_of_lemma_two_buffered (lemmaTwo : LemmaTwoBufferedStatement) : SphericalShellContainsSeparatingPLSphere :=
  spherical_shell_contains_separating_pl_sphere_of_orientable_loop_theorem (orientable_loop_theorem_of_lemma_two_buffered lemmaTwo)

open Classical in
def GeneralPositionInDoubleBufferedStatement : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : NormalSystem E),
    let K := S.manifoldComplex
    letI : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
    letI := combinatorialChartedSpace (double 3 K)
      (isCombinatorialManifold_double_succ_succ K S.isManifold)
    let ι := simplicialMap K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id)
    let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
    let Bd := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹'
      (ι '' (PiecewiseLinear.boundaryComplex 3 K).space)
    let B := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹'
      (ι '' S.boundaryNeighborhood.space)
    ∀ (G : SingularTwoCell (double 3 K).space)
      (β : ContinuousMap loopCircle (frontier G.domain))
      (γ : freeLoop S.boundaryNeighborhoodSpace),
      (∀ x ∈ G.domain, ∃ U ∈ 𝓝[G.domain] x, Set.InjOn G U) →
      (∀ y, (G.domain ∩ G ⁻¹' {y}).encard ≤ 2) →
      Set.range G.boundary ⊆ B →
      (∀ z ∈ Set.range G.boundary, B ∈ 𝓝[Bd] z) →
      G '' G.domain ∩ Bd = Set.range G.boundary →
      MapsTo G G.domain C →
      G.domain ∩ G ⁻¹' Bd = frontier G.domain →
      Function.Surjective β →
      (∀ θ, ((G (β θ) : (double 3 K).space) : E × E × ℝ) = ι (γ θ)) →
      ¬loopClassMeets γ S.basepoint S.normalSubgroup →
      ∃ (A : SingularTwoCell (double 3 K).space) (_ : NormalSingularCellData A Bd B),
        A.domain = G.domain ∧ MapsTo A A.domain C ∧
        (∀ z ∈ Set.range A.boundary, B ∈ 𝓝[Bd] z) ∧
        ∃ (c : loopCircle ≃ₜ frontier A.domain) (δ : freeLoop S.boundaryNeighborhoodSpace),
          (∀ θ, ((A (c θ) : (double 3 K).space) : E × E × ℝ) = ι (δ θ)) ∧
            ¬loopClassMeets δ S.basepoint S.normalSubgroup

theorem generalPositionInDoubleBufferedStatement_of_generalPositionInDoubleStatement
    (generalPosition : GeneralPositionInDoubleStatement) :
    GeneralPositionInDoubleBufferedStatement :=
  fun S G β γ hinj hfiber hsubset _ hinter hside hproper hsurj hparam havoid =>
    generalPosition S G β γ hinj hfiber hsubset hinter hside hproper hsurj hparam havoid

theorem lemmaTwoBufferedStatement_of_generalPosition_of_descentStep
    (generalPosition : GeneralPositionInDoubleBufferedStatement)
    (descentStep : DescentStepStatement) :
    LemmaTwoBufferedStatement := by
  classical
  intro F _ _ _ M S T R _ _ hbuffer hdisk
  obtain ⟨D⟩ := hdisk
  let K := S.manifoldComplex
  let _ : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
  let _ := combinatorialChartedSpace (double 3 K)
    (isCombinatorialManifold_double_succ_succ K S.isManifold)
  let ι := simplicialMap K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id)
  let C := ((↑) : (double 3 K).space → F × F × ℝ) ⁻¹' (ι '' K.space)
  let Bd := ((↑) : (double 3 K).space → F × F × ℝ) ⁻¹'
    (ι '' (PiecewiseLinear.boundaryComplex 3 K).space)
  let B := ((↑) : (double 3 K).space → F × F × ℝ) ⁻¹'
    (ι '' S.boundaryNeighborhood.space)
  let π : (double 3 K).space → F := fun x => glueSnd F F (x : F × F × ℝ)
  obtain ⟨G, γ, q, β, -, hγ, -, hmapC, hproperC, hloc, hcard, havoid, hβsurj, hβ⟩ :=
    R.toDoubleCoverDiagram.exists_projected_singular_two_cell_with_boundaryLoop_lift D
  have hfrontC : frontier C = Bd := by
    have hC : C = ((↑) : (double 3 K).space → F × F × ℝ) ⁻¹'
        (glued₂ K (PiecewiseLinear.boundaryComplex 3 K) id).space := by
      rw [glued₂_space]
    rw [hC]
    exact frontier_preimage_glued₂_space_in_double K S.isManifold
  have havoidγ : ¬loopClassMeets γ S.basepoint S.normalSubgroup := by
    have h := havoid
    rw [normalSystemLoopConjugacyClass_eq_conjugacyClass γ q] at h
    exact h
  have hBsub : Set.range G.boundary ⊆ B := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨θ, rfl⟩ := hβsurj x
    exact ⟨(γ θ : F), (γ θ).2, (hβ θ).symm⟩
  have hproperBd : G.domain ∩ G ⁻¹' Bd = frontier G.domain := by
    rw [← hfrontC]
    exact hproperC
  have hinterBd : G '' G.domain ∩ Bd = Set.range G.boundary := by
    rw [← image_inter_preimage, hproperBd]
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ => ⟨⟨x, hx⟩, hxy⟩, fun ⟨x, hxy⟩ => ⟨x, x.2, hxy⟩⟩
  have hπcont : Continuous π := continuous_glueSnd.comp continuous_subtype_val
  have hπι : ∀ x ∈ K.space, glueSnd F F (ι x) = x := fun x hx =>
    glueSnd_simplicialMap K (PiecewiseLinear.boundaryComplex 3 K) id hx
  have hγK : ∀ θ, (γ θ : F) ∈ K.space := fun θ =>
    PiecewiseLinear.boundaryComplex_space_subset 3 K
      (derivedNeighborhood_space_subset S.boundaryComplex S.loopComplex (γ θ).property)
  have hγproj : ∀ θ, (γ θ : F) = R.projection (D.boundaryLoop θ) := by
    intro θ
    rw [hγ]
    exact R.boundaryMap_eq (D.boundaryLoop θ)
  have hbufferBd : ∀ z ∈ Set.range G.boundary, B ∈ 𝓝[Bd] z := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨θ, rfl⟩ := hβsurj x
    have hval : ((G.boundary (β θ) : (double 3 K).space) : F × F × ℝ) = ι (γ θ) := hβ θ
    have hz : π (G.boundary (β θ)) = (γ θ : F) := by
      change glueSnd F F ((G.boundary (β θ) : (double 3 K).space) : F × F × ℝ) = (γ θ : F)
      rw [hval]
      exact hπι _ (hγK θ)
    have hp : S.boundaryNeighborhood.space ∈ 𝓝[S.boundaryComplex.space] (γ θ : F) := by
      rw [hγproj θ]
      exact hbuffer (D.boundaryLoop θ) (D.boundaryLoop θ).property
    obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hp
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨π ⁻¹' V, ?_, ?_⟩
    · apply hπcont.continuousAt.preimage_mem_nhds
      rw [hz]
      exact hV
    · rintro w ⟨hwV, b, hb, hbw⟩
      have hπw : π w = b := by
        change glueSnd F F ((w : (double 3 K).space) : F × F × ℝ) = b
        rw [← hbw]
        exact hπι b (PiecewiseLinear.boundaryComplex_space_subset 3 K hb)
      refine ⟨b, hVsub ⟨?_, hb⟩, hbw⟩
      rw [← hπw]
      exact hwV
  obtain ⟨A, hA, -, hAside, hAbuffer, hAloop⟩ :=
    generalPosition S G β γ (Covering.isLocallyInjective_domRestrict_iff.mp hloc) hcard
      hBsub hbufferBd hinterBd hmapC hproperBd hβsurj hβ havoidγ
  obtain ⟨A', hA', -, hnonsingular, -, hside, -, hloop⟩ :=
    NormalSingularCellData.exists_complexity_eq_zero_of_descendingSurgery_of_motive
      (fun A₀ _ => MapsTo A₀ A₀.domain C ∧
        (∀ z ∈ Set.range A₀.boundary, B ∈ 𝓝[Bd] z) ∧
        ∃ (c : loopCircle ≃ₜ frontier A₀.domain) (δ : freeLoop S.boundaryNeighborhoodSpace),
          (∀ θ, ((A₀ (c θ) : (double 3 K).space) : F × F × ℝ) = ι (δ θ)) ∧
            ¬loopClassMeets δ S.basepoint S.normalSubgroup)
      (fun A₀ hA₀ hcomplexity hmotive =>
        descentStep S A₀ hA₀ hcomplexity hmotive.1 hmotive.2.1 hmotive.2.2)
      hA ⟨hAside, hAbuffer, hAloop⟩
  refine S.exists_embeddedDisk_of_nonsingular_two_cell_in_double A' hnonsingular ?_
    hA'.image_inter_boundary hloop
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact hside hx

end DifferentialGeometry.Topology.PiecewiseLinear

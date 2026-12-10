/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Covering.PLNeighborhoodLift
public import DifferentialGeometry.Topology.Covering.TwoSheetSection
public import DifferentialGeometry.Topology.FundamentalGroup.Conjugacy
public import DifferentialGeometry.Topology.PiecewiseLinear.CoveringTriangulation
public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodPolygon
public import DifferentialGeometry.Topology.PiecewiseLinear.HandleCount
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Separation.Connected
public import DifferentialGeometry.Topology.Homology.BettiNumber
public import DifferentialGeometry.Topology.PiecewiseLinear.DoubleCoverComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import DifferentialGeometry.Topology.Homology.SimplicialChain
public import DifferentialGeometry.Topology.SimplicialComplex.OrderedSimplicialSet
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSimplicialHomologyTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.Orientation
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.DoubleCoverProjection
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.LemmaThree

@[expose] public section

section
noncomputable section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace SimplicialBoolCocycle

variable {K : Geometry.SimplicialComplex ℝ E}

open Classical in
theorem finite_fiber [Finite K.faces] (ε : SimplicialBoolCocycle K) (x : K.space) :
    (ε.toBoolCocycle.toFiberBundleCore.proj ⁻¹' {x}).Finite := by
  rw [← Set.finite_coe_iff]
  apply Nat.finite_of_card_ne_zero
  rw [ε.card_fiber]
  decide

open Classical in
theorem exists_lift_simplicialComplex [FiniteDimensional ℝ E] [Finite K.faces]
    (ε : SimplicialBoolCocycle K) :
    ∃ (N : ℕ)
      (K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)))
      (e : K'.space ≃ₜ ε.toBoolCocycle.toFiberBundleCore.TotalSpace),
      K'.faces.Finite ∧
      (∀ q, ∀ hq : q ∈ K'.faces,
        ∃ t ∈ K.faces,
        ∃ A : EuclideanSpace ℝ (Fin N) →ᵃ[ℝ] E,
          (∀ x (hx : x ∈ convexHull ℝ (q : Set _)),
            ((ε.toBoolCocycle.toFiberBundleCore.proj
              (e ⟨x, K'.convexHull_subset_space hq hx⟩) : K.space) : E) = A x) ∧
          A '' convexHull ℝ (q : Set _) = convexHull ℝ (t : Set E)) ∧
      ∀ n, IsCombinatorialManifoldWithBoundary n K →
        IsCombinatorialManifoldWithBoundary n K' :=
  PiecewiseLinear.exists_lift_simplicialComplex K (FiberBundle.isCoveringMap
      (F := Bool) (E := ε.toBoolCocycle.toFiberBundleCore.Fiber)) ε.finite_fiber

open Classical in
theorem exists_connected_double_cover_complex [FiniteDimensional ℝ E]
    [Finite K.faces] [ConnectedSpace K.space]
    (ε : SimplicialBoolCocycle K) (hε : ¬ ε.IsCoboundary)
    {n : ℕ} (hK : IsCombinatorialManifoldWithBoundary n K) :
    ∃ (N : ℕ)
      (K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)))
      (_ : K'.space ≃ₜ ε.toBoolCocycle.toFiberBundleCore.TotalSpace),
      K'.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary n K' ∧
      IsCoveringMap ε.toBoolCocycle.toFiberBundleCore.proj ∧
      (∀ x, Nat.card (ε.toBoolCocycle.toFiberBundleCore.proj ⁻¹' {x}) = 2) ∧
      ConnectedSpace ε.toBoolCocycle.toFiberBundleCore.TotalSpace := by
  obtain ⟨N, K', e, hfinite, -, hmanifold⟩ := ε.exists_lift_simplicialComplex
  exact ⟨N, K', e, hfinite, hmanifold n hK, (FiberBundle.isCoveringMap
      (F := Bool) (E := ε.toBoolCocycle.toFiberBundleCore.Fiber)),
    ε.card_fiber, ε.connectedSpace_iff.mpr hε⟩

end SimplicialBoolCocycle

open Classical in
theorem exists_connected_double_cover_complex_of_isOrientable_of_boundary_component_not_sphere
    {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    (K : Geometry.SimplicialComplex ℝ E₀) [Finite K.faces] [ConnectedSpace K.space]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hor : IsOrientable 3 K)
    (c : ConnectedComponents (boundaryComplex 3 K).space)
    (hnot : ¬ IsPLSphere 2
      (connectedComponentComplex (boundaryComplex 3 K) c).space) :
    ∃ (ε : SimplicialBoolCocycle K)
      (N : ℕ)
      (K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)))
      (_ : K'.space ≃ₜ ε.toBoolCocycle.toFiberBundleCore.TotalSpace),
      ¬ ε.IsCoboundary ∧
      K'.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 3 K' ∧
      IsCoveringMap ε.toBoolCocycle.toFiberBundleCore.proj ∧
      (∀ x, Nat.card (ε.toBoolCocycle.toFiberBundleCore.proj ⁻¹' {x}) = 2) ∧
      ConnectedSpace ε.toBoolCocycle.toFiberBundleCore.TotalSpace := by
  have hconnected : IsConnected K.space :=
    isConnected_iff_connectedSpace.mpr inferInstance
  have hbetti := bettiNumber_one_pos_of_boundary_component_not_sphere
    (ZMod 2) K hK hor hconnected c hnot
  obtain ⟨ε, hε⟩ :=
    SimplicialBoolCocycle.exists_not_isCoboundary_of_bettiNumber_one_pos K hbetti
  obtain ⟨N, K', e, hfinite, hmanifold, hcover, hfiber, hconnected'⟩ :=
    ε.exists_connected_double_cover_complex hε hK
  exact ⟨ε, N, K', e, hε, hfinite, hmanifold, hcover, hfiber, hconnected'⟩

open Classical in
theorem exists_connected_double_cover_complex_of_not_isOrientable
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [ConnectedSpace K.space]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hI4 : ¬ IsOrientable 3 K →
      ∃ ε : SimplicialBoolCocycle (barycentricSubdivision K), ¬ ε.IsCoboundary)
    (hnot : ¬ IsOrientable 3 K) :
    ∃ (ε : SimplicialBoolCocycle (barycentricSubdivision K))
      (N : ℕ)
      (K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)))
      (_ : K'.space ≃ₜ ε.toBoolCocycle.toFiberBundleCore.TotalSpace),
      ¬ ε.IsCoboundary ∧
      K'.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 3 K' ∧
      IsCoveringMap ε.toBoolCocycle.toFiberBundleCore.proj ∧
      (∀ x, Nat.card (ε.toBoolCocycle.toFiberBundleCore.proj ⁻¹' {x}) = 2) ∧
      ConnectedSpace ε.toBoolCocycle.toFiberBundleCore.TotalSpace := by
  let _ : ConnectedSpace (barycentricSubdivision K).space := by
    rw [(barycentricSubdivision_isSubdivision K).space_eq]
    infer_instance
  obtain ⟨ε, hε⟩ := hI4 hnot
  obtain ⟨N, K', e, hfinite, hmanifold, hcover, hfiber, hconnected⟩ :=
    ε.exists_connected_double_cover_complex hε hK.barycentricSubdivision
  exact ⟨ε, N, K', e, hε, hfinite, hmanifold, hcover, hfiber, hconnected⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
end

section
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear.NormalSystem

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem DoubleCoverDiagram.exists_isPLHomeomorphOn_image_of_complexity_eq
    {S : NormalSystem E} {T : NormalSystem F} (R : DoubleCoverDiagram S T)
    (heq : T.complexity = S.complexity) :
    ∃ s : E → F, IsPLHomeomorphOn s S.imageComplex.space T.imageComplex.space ∧
      (∀ x ∈ S.imageComplex.space, R.projection (s x) = x) ∧
      EqOn (s ∘ S.singularMap) T.singularMap S.sourceComplex.space := by
  let _ : Finite S.sourceComplex.faces := S.finite_source.to_subtype
  let _ : Finite T.sourceComplex.faces := T.finite_source.to_subtype
  let _ : Finite S.imageComplex.faces :=
    (S.finite_ambient.subset S.image_faces_subset_ambient).to_subtype
  have hV : ∀ (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
      [Finite K.faces],
      simplicialComplexVertices K = (SimplicialComplex.finite_vertices K).toFinset := by
    intro K _
    ext v
    simp [simplicialComplexVertices]
  have hc : SimplicialComplex.collisionComplexity S.sourceComplex T.vertexMap =
      SimplicialComplex.collisionComplexity S.sourceComplex S.vertexMap := by
    have hT : T.complexity =
        SimplicialComplex.collisionComplexity T.sourceComplex T.vertexMap := by
      simp [NormalSystem.complexity, simplicialComplexity, vertexCollisionPairs,
        SimplicialComplex.collisionComplexity, SimplicialComplex.collisionPairs, hV]
    have hS : S.complexity =
        SimplicialComplex.collisionComplexity S.sourceComplex S.vertexMap := by
      simp [NormalSystem.complexity, simplicialComplexity, vertexCollisionPairs,
        SimplicialComplex.collisionComplexity, SimplicialComplex.collisionPairs, hV]
    have hTS : SimplicialComplex.collisionComplexity T.sourceComplex T.vertexMap =
        SimplicialComplex.collisionComplexity S.sourceComplex S.vertexMap := by
      rw [← hT, ← hS]
      exact heq
    simpa only [R.sourceComplex_eq] using hTS
  have hMspace : T.imageComplex.space =
      simplicialMap S.sourceComplex T.vertexMap '' S.sourceComplex.space := by
    rw [← R.sourceComplex_eq]
    exact T.image_space
  have hcomp : Set.EqOn (R.projection ∘ simplicialMap S.sourceComplex T.vertexMap)
      (simplicialMap S.sourceComplex S.vertexMap) S.sourceComplex.space := by
    simpa only [NormalSystem.singularMap, R.sourceComplex_eq] using R.source_lift
  obtain ⟨s, hs, hsection, hlift⟩ :=
    SimplicialComplex.exists_isPLHomeomorphOn_image_of_collisionComplexity_eq S.sourceComplex
      S.imageComplex T.imageComplex S.vertexMap T.vertexMap R.projection
      S.source_faces_map S.image_space hMspace hcomp hc
  refine ⟨s, hs, hsection, ?_⟩
  simpa only [NormalSystem.singularMap, R.sourceComplex_eq] using hlift

end DifferentialGeometry.Topology.PiecewiseLinear.NormalSystem
end

section
open Set unitInterval

namespace DifferentialGeometry.Topology.PiecewiseLinear.NormalSystem

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem DoubleCoverDiagram.complexity_lt_of_isPreconnected
    {S : NormalSystem E} {T : NormalSystem F} (R : DoubleCoverDiagram S T)
    (hconn : IsPreconnected T.ambientComplex.space) : T.complexity < S.complexity := by
  apply lt_of_le_of_ne R.complexity_le
  intro heq
  obtain ⟨s, hs, hsection, -⟩ := R.exists_isPLHomeomorphOn_image_of_complexity_eq heq
  let _ : PreconnectedSpace T.ambientComplex.space := isPreconnected_iff_preconnectedSpace.mp hconn
  have hnonempty : S.manifoldComplex.space.Nonempty :=
    S.source_isPLBall.nonempty.image S.singularMap |>.mono
      S.singularMap_mapsTo_manifoldComplex.image_subset
  let _ : Nonempty S.manifoldComplex.space := hnonempty.to_subtype
  let p := R.projection_mapsTo.restrict R.projection T.ambientComplex.space S.manifoldComplex.space
  let e : S.manifoldComplex.space ≃ₜ derivedNeighborhoodSpace S.ambientComplex S.imageComplex :=
    Homeomorph.setCongr S.manifold_space
  let r := S.imageStrongDeformationRetract
  let j : C(S.manifoldComplex.space, S.imageComplex.space) :=
    ⟨fun x => ⟨((r.retraction (e x) :
      derivedNeighborhoodSpace S.ambientComplex S.imageComplex) : E),
      (r.retraction (e x)).2⟩,
      (((continuous_subtype_val.comp continuous_subtype_val).comp r.retraction.continuous).comp
        e.continuous).subtype_mk _⟩
  have hsmap : MapsTo s S.imageComplex.space T.ambientComplex.space :=
    fun x hx => space_mono_of_faces_subset T.image_faces_subset_ambient (hs.bijOn.mapsTo hx)
  let sj : C(S.imageComplex.space, T.ambientComplex.space) :=
    ⟨hsmap.restrict s S.imageComplex.space T.ambientComplex.space,
      hs.isPiecewiseAffineOn.continuousOn.mapsToRestrict hsmap⟩
  let s₀ := sj.comp j
  let H := (ContinuousMap.Homotopy.refl (⟨e.symm, e.symm.continuous⟩ : C(_, _))).comp
    (r.homotopy.toHomotopy.symm.compContinuousMap (⟨e, e.continuous⟩ : C(_, _)))
  have hend : (⟨e.symm, e.symm.continuous⟩ : C(_, _)).comp
      ((ContinuousMap.id _).comp (⟨e, e.continuous⟩ : C(_, _))) =
      ContinuousMap.id S.manifoldComplex.space := by
    ext x
    exact congrArg Subtype.val (e.symm_apply_apply x)
  have hs₀ : ∀ x, p (s₀ x) =
      ((⟨e.symm, e.symm.continuous⟩ : C(_, _)).comp
        ((((ContinuousMap.id _).restrict _).comp r.retraction).comp
          (⟨e, e.continuous⟩ : C(_, _)))) x := by
    intro x
    apply Subtype.ext
    exact hsection (j x) (j x).2
  obtain ⟨u, hu⟩ := Covering.exists_continuous_section_of_homotopic_lift R.isCoveringMap
    (H.cast rfl hend) s₀ hs₀
  exact Covering.not_exists_continuous_section_of_fiber_card_two
    R.isCoveringMap R.fiber_card ⟨u, hu⟩

end DifferentialGeometry.Topology.PiecewiseLinear.NormalSystem
end

section
open Set Topology

private noncomputable local instance euclideanDecidableEq (N : ℕ) :
    DecidableEq (EuclideanSpace ℝ (Fin N)) := Classical.decEq _

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem normalSystemLoopConjugacyClass_comap_avoids
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} {y : Y} (h : f x = y)
    (γ : freeLoop X) (q : Path x (γ 0))
    (N : Subgroup (FundamentalGroup Y y)) [N.Normal]
    (havoid : ¬conjugacyClassMeets
      (normalSystemLoopConjugacyClass y (f.comp γ) ((q.map f.continuous).cast h.symm rfl)) N) :
    ¬conjugacyClassMeets (normalSystemLoopConjugacyClass x γ q)
      (N.comap (FundamentalGroup.mapOfEq f h)) := by
  intro hmeet
  have hC : normalSystemLoopConjugacyClass y (f.comp γ)
      ((q.map f.continuous).cast h.symm rfl) =
      (normalSystemLoopConjugacyClass x γ q).map (FundamentalGroup.mapOfEq f h) := by
    rw [normalSystemLoopConjugacyClass]
    change ConjClasses.mk (loopRepresentativeAlong ((q.map f.continuous).cast h.symm rfl)
        ⟨f.comp γ, rfl⟩) =
      ConjClasses.map (FundamentalGroup.mapOfEq f h)
        (ConjClasses.mk (loopRepresentativeAlong q ⟨γ, rfl⟩))
    rw [show ConjClasses.map (FundamentalGroup.mapOfEq f h)
        (ConjClasses.mk (loopRepresentativeAlong q ⟨γ, rfl⟩)) =
        ConjClasses.mk (FundamentalGroup.mapOfEq f h
          (loopRepresentativeAlong q ⟨γ, rfl⟩)) from rfl,
      mapOfEq_loopRepresentativeAlong]
  have h' := (DifferentialGeometry.Topology.conjugacyClassMeets_comap_iff
    (FundamentalGroup.mapOfEq f h) (normalSystemLoopConjugacyClass x γ q) N).mp hmeet
  rw [← hC] at h'
  exact havoid h'

namespace NormalSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_doubleCoverReduction_boundary_mem_nhdsWithin_of_isCoveringMap
    (S : NormalSystem E)
    (hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space)
    (hbase : S.basepoint = S.boundaryLoop 0)
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (p : X → S.manifoldComplex.space) (hp : IsCoveringMap p)
    (hcard : ∀ y, (p ⁻¹' {y}).encard = 2) :
    ∃ (N : ℕ) (T : NormalSystem (EuclideanSpace ℝ (Fin N)))
      (R : DoubleCoverReduction S T),
      T.basepoint = T.boundaryLoop 0 ∧
      T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
        frontier T.sourceComplex.space ∧
      ∀ x ∈ T.boundaryNeighborhood.space,
        S.boundaryNeighborhood.space ∈ 𝓝[S.boundaryComplex.space] (R.projection x) := by
  let K := S.manifoldComplex
  let D := S.sourceComplex
  let _ : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
  let _ : Finite D.faces := S.finite_source.to_subtype
  let _ : Finite S.boundaryComplex.faces := S.boundaryComplex_faces_finite.to_subtype
  have hfin (y : K.space) : (p ⁻¹' {y}).Finite := finite_of_encard_eq_coe (hcard y)
  let _ : Finite (coveringVertex K p) := coveringVertex.finite K hfin
  have hD : IsPLBall 2 D.space := S.source_isPLBall
  have hfront : frontier D.space = (PiecewiseLinear.boundaryComplex 2 D).space :=
    frontier_space_eq_boundaryComplex_space hD.isCombinatorialManifoldWithBoundary
  have hfrontsub : frontier D.space ⊆ D.space := by
    simpa only [hD.isPolyhedron.isClosed.closure_eq] using
      (frontier_subset_closure : frontier D.space ⊆ closure D.space)
  have hφ : ∀ s ∈ D.faces, s.image S.vertexMap ∈ K.faces :=
    fun s hs => S.image_faces_subset_manifoldComplex (S.source_faces_map s hs)
  have hboundary :
      D.space ∩ simplicialMap D S.vertexMap ⁻¹' (PiecewiseLinear.boundaryComplex 3 K).space =
      (PiecewiseLinear.boundaryComplex 2 D).space := hproper.trans hfront
  let x₀ : D.space := ⟨S.boundaryParam 0, hfrontsub (S.boundaryParam 0).2⟩
  let y₀ : K.space := ⟨S.singularMap x₀, S.singularMap_mapsTo_manifoldComplex x₀.2⟩
  obtain ⟨e₀, he₀⟩ := nonempty_of_encard_ne_zero (s := p ⁻¹' {y₀}) (by rw [hcard]; norm_num)
  have h₀ : p e₀ =
      ⟨simplicialMap D S.vertexMap x₀, simplicialMap_mapsTo D K S.vertexMap hφ x₀.2⟩ := he₀
  let O := (closure (S.boundaryComplex.space \ S.boundaryNeighborhood.space))ᶜ
  have hO : IsOpen O := isClosed_closure.isOpen_compl
  have hloopO : S.loopComplex.space ⊆ O := by
    intro x hx hxcl
    have hnhds : S.boundaryNeighborhood.space ∈ 𝓝[S.boundaryComplex.space] x :=
      derivedNeighborhood_mem_nhdsWithin (K := S.boundaryComplex)
        S.loop_faces_subset_boundary hx
    obtain ⟨U, hU, hUB⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnhds
    obtain ⟨y, hyU, hybd, hyB⟩ := mem_closure_iff_nhds.mp hxcl U hU
    exact hyB (hUB ⟨hyU, hybd⟩)
  have hOB : O ∩ S.boundaryComplex.space ⊆ S.boundaryNeighborhood.space := by
    rintro x ⟨hxO, hxbd⟩
    by_contra hxB
    exact hxO (subset_closure ⟨hxbd, hxB⟩)
  have hV : O ∩ S.boundaryNeighborhood.space ∈
      𝓝ˢ[(PiecewiseLinear.boundaryComplex 3 K).space]
        (simplicialMap D S.vertexMap '' (PiecewiseLinear.boundaryComplex 2 D).space) := by
    rw [← hfront]
    change O ∩ S.boundaryNeighborhood.space ∈ 𝓝ˢ[S.boundaryComplex.space]
      (S.singularMap '' frontier D.space)
    have hloop : S.singularMap '' frontier D.space = S.loopComplex.space := S.loop_space.symm
    rw [hloop]
    exact mem_nhdsSetWithin.mpr ⟨O, hO, hloopO, fun x hx => ⟨hx.1, hOB hx⟩⟩
  obtain ⟨ψ, hψ, A, C, T₀, hAL, -, hfaces, hAspace, hCspace,
    hT₀, hCT₀, htrace, hproperT₀, hmapB, hproj, -⟩ :=
    Covering.exists_simplicialMap_lift_derivedNeighborhood K p S.isManifold D hD S.vertexMap hφ
      hboundary hp x₀ e₀ h₀ hV
  let L := coveringComplex K p
  let q := coveringBaseMap K p
  let g := simplicialMap D ψ
  let B := normalSystemBoundaryNeighborhood T₀ C
  let _ : Finite L.faces := (coveringComplex_faces_finite K p).to_subtype
  let _ : Finite T₀.complex.faces := T₀.finite_faces.to_subtype
  let _ : Finite (PiecewiseLinear.boundaryComplex 3 T₀.complex).faces :=
    (PiecewiseLinear.boundaryComplex_faces_finite 3 T₀.complex).to_subtype
  have hCB : C.space ⊆ B.space := by
    change C.space ⊆ (derivedNeighborhood (PiecewiseLinear.boundaryComplex 3 T₀.complex) C).space
    exact subcomplex_space_subset_derivedNeighborhood hCT₀
  have hBL : B.space ⊆ L.space := by
    intro x hx
    have hxT := boundaryComplex_space_subset 3 T₀.complex
      (derivedNeighborhood_space_subset (PiecewiseLinear.boundaryComplex 3 T₀.complex) C hx)
    rw [T₀.space_eq] at hxT
    exact derivedNeighborhood_space_subset L A hxT
  have hCfront : C.space = g '' frontier D.space :=
    hCspace.trans (congrArg (g '' ·) hfront.symm)
  have hgbd (θ : loopCircle) : g (S.boundaryParam θ) ∈ B.space :=
    hCB (hCfront.symm ▸ mem_image_of_mem g (S.boundaryParam θ).2)
  let a : C(loopCircle, D.space) :=
    ⟨fun θ => ⟨S.boundaryParam θ, hfrontsub (S.boundaryParam θ).2⟩,
      (continuous_subtype_val.comp S.boundaryParam.continuous).subtype_mk _⟩
  let γ : freeLoop B.space :=
    ⟨fun θ => ⟨g (S.boundaryParam θ), hgbd θ⟩,
      (((isPiecewiseAffineOn_simplicialMap D ψ).continuousOn.domRestrict).comp
        a.continuous).subtype_mk _⟩
  let β : C(B.space, S.boundaryNeighborhoodSpace) :=
    ⟨fun x => ⟨q x, (hmapB x.2).2⟩,
      ((Covering.isPiecewiseAffineOn_coveringBaseMap K p).continuousOn.mono hBL).domRestrict.subtype_mk _⟩
  have hβγ : β.comp γ = S.boundaryLoop := by
    ext θ
    exact (hproj (hfrontsub (S.boundaryParam θ).2)).trans (S.boundaryLoop_eq θ).symm
  have hb₀ : β (γ 0) = S.basepoint :=
    (congrArg (fun δ : freeLoop S.boundaryNeighborhoodSpace => δ 0) hβγ).trans hbase.symm
  let H := S.normalSubgroup.comap (FundamentalGroup.mapOfEq β hb₀)
  let _ : S.normalSubgroup.Normal := S.normal
  have havoidMapped (δ : freeLoop S.boundaryNeighborhoodSpace) (hδ : δ = S.boundaryLoop)
      (r : Path S.basepoint (δ 0)) :
      ¬conjugacyClassMeets (normalSystemLoopConjugacyClass S.basepoint δ r) S.normalSubgroup := by
    subst δ
    rw [S.loopConjugacyClass_eq_of_connector r]
    exact S.loopClass_avoids_normal
  have havoid : ¬conjugacyClassMeets
      (normalSystemLoopConjugacyClass (γ 0) γ (Path.refl (γ 0))) H :=
    normalSystemLoopConjugacyClass_comap_avoids β hb₀ γ (Path.refl (γ 0)) S.normalSubgroup
      (havoidMapped _ hβγ _)
  let T : NormalSystem (EuclideanSpace ℝ (Fin (Nat.card (coveringVertex K p)))) :=
    { ambientComplex := L
      imageComplex := A
      loopComplex := C
      sourceComplex := D
      finite_ambient := coveringComplex_faces_finite K p
      finite_source := S.finite_source
      source_isPLBall := hD
      vertexMap := ψ
      source_faces_map := hfaces
      image_space := hAspace
      image_faces_subset_ambient := hAL
      neighborhood := T₀
      isManifold := hT₀
      loop_space := hCfront
      loop_faces_subset_boundary := hCT₀
      image_inter_boundary := htrace
      basepoint := γ 0
      boundaryLoop := γ
      boundaryParam := S.boundaryParam
      boundaryLoop_eq := fun _ => rfl
      connector := Path.refl _
      normalSubgroup := H
      normal := inferInstance
      loopClass_avoids_normal := havoid }
  let R : DoubleCoverDiagram S T :=
    { projection := q
      projection_mapsTo := Covering.coveringBaseMap_mapsTo K p
      isCoveringMap := Covering.isCoveringMap_coveringBaseMap_restrict K p hp
      fiber_card := fun y => (Covering.encard_preimage_coveringBaseMap_restrict K p hp y).trans (hcard y)
      isPiecewiseAffineOn_projection := Covering.isPiecewiseAffineOn_coveringBaseMap K p
      sourceComplex_eq := rfl
      source_lift := hproj
      boundaryMap := β
      boundaryMap_eq := fun _ => rfl
      basepoint_eq := hb₀
      normalSubgroup_eq := rfl }
  have hconn : IsPreconnected T.ambientComplex.space := Covering.isPreconnected_coveringComplex_space K p hp
  refine ⟨Nat.card (coveringVertex K p), T,
    { toDoubleCoverDiagram := R, complexity_lt := R.complexity_lt_of_isPreconnected hconn },
    rfl, hproperT₀.trans hfront.symm, ?_⟩
  intro x hx
  have hxO : q x ∈ O := (hmapB hx).1
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO), self_mem_nhdsWithin]
    with y hyO hybd
  exact hOB ⟨hyO, hybd⟩

open Classical in
theorem exists_doubleCoverReduction_of_isCoveringMap
    (S : NormalSystem E)
    (hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space)
    (hbase : S.basepoint = S.boundaryLoop 0)
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (p : X → S.manifoldComplex.space) (hp : IsCoveringMap p)
    (hcard : ∀ y, (p ⁻¹' {y}).encard = 2) :
    ∃ (N : ℕ) (T : NormalSystem (EuclideanSpace ℝ (Fin N))),
      Nonempty (DoubleCoverReduction S T) ∧ T.basepoint = T.boundaryLoop 0 ∧
      T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
        frontier T.sourceComplex.space := by
  obtain ⟨N, T, R, hbaseT, hproperT, -⟩ :=
    exists_doubleCoverReduction_boundary_mem_nhdsWithin_of_isCoveringMap S hproper hbase p hp hcard
  exact ⟨N, T, ⟨R⟩, hbaseT, hproperT⟩
end NormalSystem

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear.NormalSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem isConnected_manifoldComplex_space (S : NormalSystem E) :
    IsConnected S.manifoldComplex.space := by
  let _ : Finite S.ambientComplex.faces := S.finite_ambient.to_subtype
  let _ : Finite S.sourceComplex.faces := S.finite_source.to_subtype
  let _ : Finite S.imageComplex.faces :=
    (S.finite_ambient.subset S.image_faces_subset_ambient).to_subtype
  rw [S.manifold_space]
  apply isConnected_derivedNeighborhood_space S.image_faces_subset_ambient
  rw [S.image_space]
  exact S.source_isPLBall.isConnected.image _
    (isPiecewiseAffineOn_simplicialMap S.sourceComplex S.vertexMap).continuousOn

variable [FiniteDimensional ℝ E]

open Classical in
theorem exists_doubleCoverReduction_boundary_mem_nhdsWithin_of_not_isOrientable
    (S : NormalSystem E)
    (hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space)
    (hbase : S.basepoint = S.boundaryLoop 0)
    (hnot : ¬S.IsOrientableManifold) :
    ∃ (N : ℕ) (T : NormalSystem (EuclideanSpace ℝ (Fin N)))
      (R : DoubleCoverReduction S T),
      T.basepoint = T.boundaryLoop 0 ∧
      T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
        frontier T.sourceComplex.space ∧
      ∀ x ∈ T.boundaryNeighborhood.space,
        S.boundaryNeighborhood.space ∈ 𝓝[S.boundaryComplex.space] (R.projection x) := by
  let K := S.manifoldComplex
  let _ : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
  let _ : ConnectedSpace K.space :=
    isConnected_iff_connectedSpace.mp S.isConnected_manifoldComplex_space
  let e : (barycentricSubdivision K).space ≃ₜ K.space :=
    Homeomorph.setCongr (barycentricSubdivision_isSubdivision K).space_eq
  let _ : ConnectedSpace (barycentricSubdivision K).space :=
    e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨ε, hε⟩ := exists_orientationCocycle_of_not_isOrientable (K := K) S.isManifold hnot
  let p := e ∘ ε.toBoolCocycle.toFiberBundleCore.proj
  let _ : ConnectedSpace ε.toBoolCocycle.toFiberBundleCore.TotalSpace :=
    ε.connectedSpace_iff.mpr hε
  apply S.exists_doubleCoverReduction_boundary_mem_nhdsWithin_of_isCoveringMap hproper hbase p
    ((FiberBundle.isCoveringMap
      (F := Bool) (E := ε.toBoolCocycle.toFiberBundleCore.Fiber)).homeomorph_comp e)
  intro y
  have hfiber : p ⁻¹' {y} =
      ε.toBoolCocycle.toFiberBundleCore.proj ⁻¹' {e.symm y} := by
    ext z
    exact e.toEquiv.eq_symm_apply.symm
  rw [hfiber, ← (ε.finite_fiber (e.symm y)).cast_ncard_eq,
    ← Nat.card_coe_set_eq, ε.card_fiber]
  rfl

open Classical in
theorem exists_doubleCoverReduction_boundary_mem_nhdsWithin_of_isOrientable_of_not_isPLSphere
    (S : NormalSystem E)
    (hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space)
    (hbase : S.basepoint = S.boundaryLoop 0)
    (hor : S.IsOrientableManifold) (hnot : ¬IsPLSphere 2 S.boundaryComponent) :
    ∃ (N : ℕ) (T : NormalSystem (EuclideanSpace ℝ (Fin N)))
      (R : DoubleCoverReduction S T),
      T.basepoint = T.boundaryLoop 0 ∧
      T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
        frontier T.sourceComplex.space ∧
      ∀ x ∈ T.boundaryNeighborhood.space,
        S.boundaryNeighborhood.space ∈ 𝓝[S.boundaryComplex.space] (R.projection x) := by
  let K := S.manifoldComplex
  let _ : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
  let _ : Finite S.boundaryComplex.faces := S.boundaryComplex_faces_finite.to_subtype
  let _ : ConnectedSpace K.space :=
    isConnected_iff_connectedSpace.mp S.isConnected_manifoldComplex_space
  have hx : (S.boundaryLoop 0 : E) ∈ (PiecewiseLinear.boundaryComplex 3 K).space :=
    derivedNeighborhood_space_subset S.boundaryComplex S.loopComplex (S.boundaryLoop 0).2
  let c := ConnectedComponents.mk
    (⟨(S.boundaryLoop 0 : E), hx⟩ : (PiecewiseLinear.boundaryComplex 3 K).space)
  have hc : (connectedComponentComplex (PiecewiseLinear.boundaryComplex 3 K) c).space =
      S.boundaryComponent := by
    dsimp only [c]
    rw [connectedComponentComplex_mk, restrict_connectedComponentIn_space]
    rfl
  obtain ⟨ε, -, -, -, hε, -, -, -, -, -⟩ :=
    exists_connected_double_cover_complex_of_isOrientable_of_boundary_component_not_sphere
      K S.isManifold hor c (hc ▸ hnot)
  let _ : ConnectedSpace ε.toBoolCocycle.toFiberBundleCore.TotalSpace :=
    ε.connectedSpace_iff.mpr hε
  apply S.exists_doubleCoverReduction_boundary_mem_nhdsWithin_of_isCoveringMap hproper hbase
    ε.toBoolCocycle.toFiberBundleCore.proj (FiberBundle.isCoveringMap
      (F := Bool) (E := ε.toBoolCocycle.toFiberBundleCore.Fiber))
  intro y
  rw [← (ε.finite_fiber y).cast_ncard_eq, ← Nat.card_coe_set_eq, ε.card_fiber]
  rfl

open Classical in
theorem exists_doubleCoverReduction_boundary_mem_nhdsWithin_of_not_isPLSphere
    (S : NormalSystem E)
    (hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space)
    (hbase : S.basepoint = S.boundaryLoop 0)
    (hnot : ¬IsPLSphere 2 S.boundaryComponent) :
    ∃ (N : ℕ) (T : NormalSystem (EuclideanSpace ℝ (Fin N)))
      (R : DoubleCoverReduction S T),
      T.basepoint = T.boundaryLoop 0 ∧
      T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
        frontier T.sourceComplex.space ∧
      ∀ x ∈ T.boundaryNeighborhood.space,
        S.boundaryNeighborhood.space ∈ 𝓝[S.boundaryComplex.space] (R.projection x) := by
  by_cases hor : S.IsOrientableManifold
  · exact S.exists_doubleCoverReduction_boundary_mem_nhdsWithin_of_isOrientable_of_not_isPLSphere
      hproper hbase hor hnot
  · exact S.exists_doubleCoverReduction_boundary_mem_nhdsWithin_of_not_isOrientable
      hproper hbase hor

open Classical in
theorem exists_doubleCoverReduction_of_not_isOrientable
    (S : NormalSystem E)
    (hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space)
    (hbase : S.basepoint = S.boundaryLoop 0)
    (hnot : ¬S.IsOrientableManifold) :
    ∃ (N : ℕ) (T : NormalSystem (EuclideanSpace ℝ (Fin N))),
      Nonempty (DoubleCoverReduction S T) ∧ T.basepoint = T.boundaryLoop 0 ∧
      T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
        frontier T.sourceComplex.space := by
  obtain ⟨N, T, R, hbaseT, hproperT, -⟩ :=
    S.exists_doubleCoverReduction_boundary_mem_nhdsWithin_of_not_isOrientable
      hproper hbase hnot
  exact ⟨N, T, ⟨R⟩, hbaseT, hproperT⟩

open Classical in
theorem exists_doubleCoverReduction_of_isOrientable_of_boundaryComponent_not_isPLSphere
    (S : NormalSystem E)
    (hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space)
    (hbase : S.basepoint = S.boundaryLoop 0)
    (hor : S.IsOrientableManifold) (hnot : ¬IsPLSphere 2 S.boundaryComponent) :
    ∃ (N : ℕ) (T : NormalSystem (EuclideanSpace ℝ (Fin N))),
      Nonempty (DoubleCoverReduction S T) ∧ T.basepoint = T.boundaryLoop 0 ∧
      T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
        frontier T.sourceComplex.space := by
  obtain ⟨N, T, R, hbaseT, hproperT, -⟩ :=
    S.exists_doubleCoverReduction_boundary_mem_nhdsWithin_of_isOrientable_of_not_isPLSphere
      hproper hbase hor hnot
  exact ⟨N, T, ⟨R⟩, hbaseT, hproperT⟩

open Classical in
theorem exists_doubleCoverReduction_of_boundaryComponent_not_isPLSphere
    (S : NormalSystem E)
    (hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space)
    (hbase : S.basepoint = S.boundaryLoop 0)
    (hnot : ¬IsPLSphere 2 S.boundaryComponent) :
    ∃ (N : ℕ) (T : NormalSystem (EuclideanSpace ℝ (Fin N))),
      Nonempty (DoubleCoverReduction S T) ∧ T.basepoint = T.boundaryLoop 0 ∧
      T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
        frontier T.sourceComplex.space := by
  obtain ⟨N, T, R, hbaseT, hproperT, -⟩ :=
    S.exists_doubleCoverReduction_boundary_mem_nhdsWithin_of_not_isPLSphere
      hproper hbase hnot
  exact ⟨N, T, ⟨R⟩, hbaseT, hproperT⟩

end DifferentialGeometry.Topology.PiecewiseLinear.NormalSystem

/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Nat.Nth
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Separation.Connected
public import DifferentialGeometry.Topology.Connected.FiniteCover
public import DifferentialGeometry.Topology.Connected.TwoSided
public import DifferentialGeometry.Topology.PiecewiseLinear.BallFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.BallInterior
public import DifferentialGeometry.Topology.PiecewiseLinear.LabelledCell
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOn
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSphereLocallyPlanar
public import DifferentialGeometry.Topology.PiecewiseLinear.Manifold
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedronIn
public import DifferentialGeometry.Topology.PiecewiseLinear.Subcomplex
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPieceInTopology
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Manifold.LocalInvariantProperties
public import Mathlib.Tactic.Positivity
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPiece
public import DifferentialGeometry.Topology.PiecewiseLinear.PiercingSourceBicollar
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedralBallTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedralBoundary

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) X]

open Classical in
theorem IsPolyhedralManifoldWithBoundary.closure_interior {P : Set X}
    (hP : IsPolyhedralManifoldWithBoundary (n := n + 1) (n + 1) P) :
    closure (interior P) = P := by
  have hclosed := hP.isCompact.isClosed
  obtain ⟨T, hT⟩ := hP
  let _ : DecidableEq (EuclideanSpace ℝ (Fin T.ambientDim)) := Classical.decEq _
  let _ : Finite T.piece.complex.faces := T.piece.finite_faces.to_subtype
  apply Subset.antisymm (closure_minimal interior_subset hclosed)
  intro y hy
  by_cases hyint : y ∈ interior P
  · exact subset_closure hyint
  obtain ⟨x, hx, rfl⟩ := T.piece.bijOn.surjOn hy
  have hxB : x ∈ (boundaryComplex (n + 1) T.piece.complex).space := by
    by_contra hxnot
    exact hyint ((T.piece.mem_interior_iff_not_mem_boundaryComplex_space hT hx).mpr hxnot)
  obtain ⟨C, hC, hCK, hCn, _⟩ := exists_isPLBall_subset_inter_boundary T.piece.complex hT x hxB
  have hQ := T.piece.isPolyhedralBall_image hC hCK
  have hQP : T.piece.map '' C ⊆ P := (image_mono hCK).trans T.piece.bijOn.image_eq.le
  have hxQ : T.piece.map x ∈ T.piece.map '' C := ⟨x, mem_of_mem_nhdsWithin hx hCn, rfl⟩
  have hQclosure : closure (interior (T.piece.map '' C)) = T.piece.map '' C := by
    have hclosedQ := hQ.isPolyhedralManifoldWithBoundary.isCompact.isClosed
    obtain ⟨TQ, hTQ⟩ := hQ
    let _ : DecidableEq (EuclideanSpace ℝ (Fin TQ.ambientDim)) := Classical.decEq _
    obtain ⟨f, hf⟩ := hTQ
    have hint := TQ.piece.interior_eq_image_openSimplex
      (⟨f, hf⟩ : IsPLBall (n + 1) TQ.piece.complex.space) hf
    have hstdclosed : IsClosed (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) :=
      (isHPolytope_stdSimplex (Fin (n + 2))).isPolyhedron.isClosed
    have hclsub : closure (Analysis.Convex.openSimplex (stdVertices n)) ⊆
        Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)) :=
      closure_minimal (openSimplex_stdVertices_subset_stdSimplex (n := n)) hstdclosed
    have hsubcl : Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)) ⊆
        closure (Analysis.Convex.openSimplex (stdVertices n)) := by
      rw [← convexHull_stdVertices]
      exact convexHull_subset_closure_openSimplex (by simp [stdVertices])
    have hcont : ContinuousOn (TQ.piece.map ∘ f) (closure (Analysis.Convex.openSimplex (stdVertices n))) :=
      (TQ.piece.continuousOn.comp hf.isPiecewiseAffineOn.continuousOn hf.bijOn.mapsTo).mono hclsub
    apply Subset.antisymm (closure_minimal interior_subset hclosedQ)
    intro z hz
    obtain ⟨x, hx, rfl⟩ := TQ.piece.bijOn.surjOn hz
    obtain ⟨w, hw, rfl⟩ := hf.bijOn.surjOn hx
    rw [hint]
    exact hcont.image_closure ⟨w, hsubcl hw, rfl⟩
  exact closure_mono (interior_mono hQP) (hQclosure.symm ▸ hxQ)

open Classical in
theorem IsPolyhedralBall.closure_interior {P : Set X}
    (hP : IsPolyhedralBall (n := n + 1) (n + 1) P) : closure (interior P) = P := by
  exact IsPolyhedralManifoldWithBoundary.closure_interior hP.isPolyhedralManifoldWithBoundary

open Classical in
theorem PLPieceIn.isClosed_image_sdiff_connectedComponentIn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set X} (T : PLPieceIn E (n + 1) X P)
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hLK : L.faces ⊆ T.complex.faces) (x : X) :
    IsClosed (T.map '' L.space \ connectedComponentIn (T.map '' L.space) x) := by
  let C := fun s : Finset E => T.map '' convexHull ℝ (s : Set E)
  have hsub (s : Finset E) (hs : s ∈ L.faces) : convexHull ℝ (s : Set E) ⊆ T.complex.space :=
    T.complex.convexHull_subset_space (hLK hs)
  apply DifferentialGeometry.Topology.isClosed_sdiff_connectedComponentIn_of_finite_closed_cover
    (Set.toFinite L.faces) C
  · intro s hs
    exact ((s.finite_toSet.isCompact_convexHull ℝ).image_of_continuousOn
      (T.continuousOn.mono (hsub s hs))).isClosed
  · intro s hs
    exact (convex_convexHull ℝ (s : Set E)).isPreconnected.image T.map
      (T.continuousOn.mono (hsub s hs))
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨s, hs, hzs⟩ := L.mem_space_iff.mp hz
      exact mem_iUnion₂.mpr ⟨s, hs, z, hzs, rfl⟩
    · intro hy
      obtain ⟨s, hs, z, hzs, rfl⟩ := mem_iUnion₂.mp hy
      exact ⟨z, L.convexHull_subset_space hs hzs, rfl⟩

open Classical in
theorem IsPolyhedralManifoldWithBoundary.isTwoSided_frontier {P : Set X}
    (hP : IsPolyhedralManifoldWithBoundary (n := n + 1) (n + 1) P) :
    DifferentialGeometry.Topology.IsTwoSided (frontier P) := by
  apply DifferentialGeometry.Topology.isTwoSided_frontier_of_isClosed_sdiff_connectedComponentIn
    hP.closure_interior
  obtain ⟨T, hT⟩ := hP
  let _ : DecidableEq (EuclideanSpace ℝ (Fin T.ambientDim)) := Classical.decEq _
  let _ : Finite T.piece.complex.faces := T.piece.finite_faces.to_subtype
  let _ : Finite (boundaryComplex (n + 1) T.piece.complex).faces :=
    (boundaryComplex_faces_finite (n + 1) T.piece.complex).to_subtype
  intro x _
  rw [T.piece.frontier_eq_image_boundaryComplex hT]
  exact T.piece.isClosed_image_sdiff_connectedComponentIn _
    (boundaryComplex_faces_subset (n + 1) T.piece.complex) x

open Classical in
theorem IsPolyhedralManifoldWithBoundary.isTwoSided_of_union_boundary_components {P S : Set X}
    (hP : IsPolyhedralManifoldWithBoundary (n := n + 1) (n + 1) P)
    (hSP : S ⊆ polyhedralBoundary (n + 1) P hP)
    (hcomponents : ∀ x ∈ S, connectedComponentIn (polyhedralBoundary (n + 1) P hP) x ⊆ S) :
    DifferentialGeometry.Topology.IsTwoSided S := by
  obtain ⟨T, hT⟩ := hP
  let _ : DecidableEq (EuclideanSpace ℝ (Fin T.ambientDim)) := Classical.decEq _
  have hP : IsPolyhedralManifoldWithBoundary (n := n + 1) (n + 1) P := ⟨T, hT⟩
  have hbd : polyhedralBoundary (n + 1) P hP = frontier P :=
    (polyhedralBoundary_eq_of_piece hP T).trans (T.piece.frontier_eq_image_boundaryComplex hT).symm
  rw [hbd] at hSP hcomponents
  exact hP.isTwoSided_frontier.of_union_components hSP hcomponents

end DifferentialGeometry.Topology.PiecewiseLinear

section PolyhedralBallBoundary

open Set
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {n m : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]

theorem IsPolyhedralBall.polyhedralBoundary_eq_image_stdSimplexBoundary
    {P : Set X} (hP : IsPolyhedralBall (n := n) (m + 1) P) (T : PLPiece n X P)
    {f : (Fin (m + 2) → ℝ) → EuclideanSpace ℝ (Fin T.ambientDim)}
    (hf : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2))) T.piece.complex.space) :
    polyhedralBoundary (m + 1) P hP.isPolyhedralManifoldWithBoundary =
      (T.piece.map ∘ f) '' stdSimplexBoundary (m + 1) := by
  classical
  let _ : DecidableEq (EuclideanSpace ℝ (Fin T.ambientDim)) := Classical.decEq _
  let _ : Finite T.piece.complex.faces := T.piece.finite_faces.to_subtype
  rw [polyhedralBoundary_eq_of_piece _ T,
    boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex T.piece.complex hf,
    simplexBoundary_stdVertices_space, image_comp]

theorem IsPolyhedralBall.exists_isPLHomeomorphOn_chart_image_boundary
    {P : Set X} (hP : IsPolyhedralBall (n := n) (m + 1) P)
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) (hPe : P ⊆ e.source) :
    ∃ f : (Fin (m + 2) → ℝ) → EuclideanSpace ℝ (Fin n),
      IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2))) (e '' P) ∧
        f '' stdSimplexBoundary (m + 1) =
          e '' polyhedralBoundary (m + 1) P hP.isPolyhedralManifoldWithBoundary := by
  obtain ⟨T, hT⟩ := hP
  have hP' : IsPolyhedralBall (n := n) (m + 1) P := ⟨T, hT⟩
  obtain ⟨f, hf⟩ := hT
  refine ⟨(e ∘ T.piece.map) ∘ f, hf.trans (T.piece.isPLHomeomorphOn_chart_image e he hPe), ?_⟩
  rw [hP'.polyhedralBoundary_eq_image_stdSimplexBoundary T hf]
  simp only [image_comp]

theorem IsPolyhedralBall.closure_sdiff_polyhedralBoundary [T2Space X]
    {P : Set X} (hP : IsPolyhedralBall (n := n) (m + 1) P) :
    closure (P \ polyhedralBoundary (m + 1) P hP.isPolyhedralManifoldWithBoundary) = P := by
  obtain ⟨T, hT⟩ := hP
  have hP' : IsPolyhedralBall (n := n) (m + 1) P := ⟨T, hT⟩
  obtain ⟨f, hf⟩ := hT
  have hJ : f '' stdSimplexBoundary (m + 1) ⊆ T.piece.complex.space :=
    image_subset_iff.mpr fun _ hx => hf.bijOn.mapsTo hx.1
  have hcl : closure (T.piece.complex.space \ f '' stdSimplexBoundary (m + 1)) ⊆
      T.piece.complex.space := closure_minimal sdiff_subset T.piece.isPolyhedron_space.isClosed
  have himg := image_closure_of_isCompact
    (T.piece.isPolyhedron_space.isCompact.of_isClosed_subset isClosed_closure hcl)
    (T.piece.continuousOn.mono hcl)
  rw [hf.closure_sdiff_image_stdSimplexBoundary, T.piece.bijOn.injOn.image_sdiff_subset hJ,
    T.piece.bijOn.image_eq, ← image_comp] at himg
  rw [hP'.polyhedralBoundary_eq_image_stdSimplexBoundary T hf]
  exact himg.symm

end DifferentialGeometry.Topology.PiecewiseLinear
end PolyhedralBallBoundary

section PolyhedralPreimage

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphInto.exists_simplicialComplex_invFunOn_image_of_isPolyhedralManifoldWithBoundary
    {n m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {P : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → M}
    (hu : IsPLHomeomorphInto n u P) {N : Set M}
    (hN : IsPolyhedralManifoldWithBoundary (n := n) m N) (hNP : N ⊆ u '' P) :
    ∃ K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)),
      K.faces.Finite ∧ K.space = Function.invFunOn u P '' N ∧
        IsCombinatorialManifoldWithBoundary m K := by
  obtain ⟨T, hT⟩ := hN
  let _ : Finite T.piece.complex.faces := T.piece.finite_faces.to_subtype
  have hid : IsPiecewiseAffineOn (id : EuclideanSpace ℝ (Fin T.ambientDim) → _)
      T.piece.complex.space :=
    (isPiecewiseAffineOn_id isOpen_univ).mono_of_isPolyhedron T.piece.isPolyhedron_space
      (subset_univ _)
  have hmap : IsPLOn T.ambientDim n (T.piece.map ∘ id) T.piece.complex.space :=
    T.piece.isPLOn_comp hid (mapsTo_id _)
  have hmaps : MapsTo (T.piece.map ∘ id) T.piece.complex.space (u '' P) :=
    fun x hx => hNP (T.piece.bijOn.mapsTo hx)
  have hpa : IsPiecewiseAffineOn (Function.invFunOn u P ∘ T.piece.map ∘ id)
      T.piece.complex.space :=
    isPLOn_iff_isPiecewiseAffineOn.mp
      (IsPLOn.comp_of_mapsTo (hu.isPLOn_inverse hu.injOn.leftInvOn_invFunOn) hmap hmaps)
  have hsec : ∀ z ∈ u '' P, u (Function.invFunOn u P z) = z := fun z hz =>
    hu.injOn.bijOn_image.invOn_invFunOn.2 hz
  have hinj : InjOn (Function.invFunOn u P ∘ T.piece.map ∘ id) T.piece.complex.space := by
    intro x hx y hy hxy
    refine T.piece.bijOn.injOn hx hy ?_
    have hx' := hsec _ (hmaps hx)
    have hy' := hsec _ (hmaps hy)
    simp only [Function.comp_apply, id] at hxy hx' hy'
    rw [← hx', ← hy', hxy]
  have himg : (Function.invFunOn u P ∘ T.piece.map ∘ id) '' T.piece.complex.space =
      Function.invFunOn u P '' N := by
    rw [image_comp, image_comp, image_id, T.piece.bijOn.image_eq]
  have hpoly := T.piece.isPolyhedron_space.image_of_isPiecewiseAffineOn hpa hinj
  obtain ⟨K, hKfin, hKspace⟩ := (himg ▸ hpoly).exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  refine ⟨K, hKfin, hKspace,
    hT.of_isPLHomeomorphOn (f := Function.invFunOn u P ∘ T.piece.map ∘ id) ?_⟩
  rw [hKspace, ← himg]
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn T.piece.isPolyhedron_space hpa
    hinj.bijOn_image

end DifferentialGeometry.Topology.PiecewiseLinear
end PolyhedralPreimage

section PolyhedralSphereInclusion

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

theorem IsPolyhedralSphere.isCompact {m : ℕ} {S : Set M}
    (hS : IsPolyhedralSphere (n := n) m S) : IsCompact S := by
  obtain ⟨T, hT⟩ := hS
  rw [← T.piece.bijOn.image_eq]
  exact hT.isPolyhedron.isCompact.image_of_continuousOn T.piece.continuousOn

open Classical in
theorem IsPolyhedralSphere.eq_of_subset [T2Space M] {m : ℕ} {S T : Set M}
    (hS : IsPolyhedralSphere (n := n) (m + 1) S)
    (hT : IsPolyhedralSphere (n := n) (m + 1) T) (hST : S ⊆ T) : S = T := by
  obtain ⟨A, hA⟩ := hS
  obtain ⟨B, hB⟩ := hT
  let g := Function.invFunOn B.piece.map B.piece.complex.space ∘ A.piece.map
  have hright : ∀ y ∈ T, B.piece.map (Function.invFunOn B.piece.map
      B.piece.complex.space y) = y := fun y hy => B.piece.bijOn.invOn_invFunOn.2 hy
  have hmaps : MapsTo A.piece.map A.piece.complex.space T :=
    fun x hx => hST (A.piece.bijOn.mapsTo hx)
  have hinv : ContinuousOn (Function.invFunOn B.piece.map B.piece.complex.space) T := by
    exact (continuousOn_invFunOn_image_of_isCompact hB.isPolyhedron.isCompact
      B.piece.continuousOn B.piece.bijOn.injOn).mono B.piece.bijOn.image_eq.symm.subset
  have hgcont : ContinuousOn g A.piece.complex.space :=
    hinv.comp A.piece.continuousOn hmaps
  have hginj : InjOn g A.piece.complex.space := by
    intro x hx y hy hxy
    apply A.piece.bijOn.injOn hx hy
    rw [← hright _ (hmaps hx), ← hright _ (hmaps hy)]
    exact congrArg B.piece.map hxy
  have hgmap : MapsTo g A.piece.complex.space B.piece.complex.space :=
    fun x hx => B.piece.bijOn.surjOn.mapsTo_invFunOn (hmaps hx)
  have hsurj := hA.surjOn_of_continuousOn_injOn hB hgcont hginj hgmap
  refine Subset.antisymm hST fun y hy => ?_
  obtain ⟨z, hz, hzy⟩ := B.piece.bijOn.surjOn hy
  obtain ⟨x, hx, hxz⟩ := hsurj hz
  have hxy : A.piece.map x = y := by
    rw [← hright _ (hmaps hx)]
    change B.piece.map (g x) = y
    rw [hxz, hzy]
  exact hxy ▸ A.piece.bijOn.mapsTo hx

theorem setOf_isPolyhedralSphere_one_subset_sUnion_eq [T2Space M]
    {C : Set (Set M)} (hC : C.Finite)
    (hCsphere : ∀ S ∈ C, IsPolyhedralSphere (n := n) 1 S)
    (hdisjoint : C.PairwiseDisjoint id) :
    {S | IsPolyhedralSphere (n := n) 1 S ∧ S ⊆ ⋃₀ C} = C := by
  ext S
  constructor
  · rintro ⟨hS, hSC⟩
    obtain ⟨T, ⟨hTC, hST⟩, -⟩ := existsUnique_subset_of_isConnected_of_finite_closed_partition
      hS.isConnected hC (fun T hT => (hCsphere T hT).isCompact.isClosed) hdisjoint hSC
    exact hS.eq_of_subset (hCsphere T hTC) hST ▸ hTC
  · intro hS
    exact ⟨hCsphere S hS, subset_sUnion_of_mem hS⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end PolyhedralSphereInclusion

section PolyhedralSurfaceCharts

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private noncomputable def subtypePreimageHomeomorph {X : Type*} [TopologicalSpace X]
    (S W : Set X) : ((Subtype.val : S → X) ⁻¹' W) ≃ₜ ↥(W ∩ S) :=
  (IsEmbedding.subtypeVal.homeomorphImage ((Subtype.val : S → X) ⁻¹' W)).trans
    (Homeomorph.setCongr (by rw [Subtype.image_preimage_coe, inter_comm]))

private theorem local_chart_of_homeomorph {X Y H : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace H] {S : Set X} {T : Set Y} (e : S ≃ₜ T)
    {y : Y} (hy : y ∈ T)
    (hlocal : ∃ W : Set X, IsOpen W ∧ (e.symm ⟨y, hy⟩ : X) ∈ W ∧
      ∃ V : Set H, IsOpen V ∧ Nonempty (↥(W ∩ S) ≃ₜ V)) :
    ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧ ∃ V : Set H,
      IsOpen V ∧ Nonempty (↥(W ∩ T) ≃ₜ V) := by
  obtain ⟨W, hW, hyW, V, hV, ⟨ψ⟩⟩ := hlocal
  let D := (Subtype.val : S → X) ⁻¹' W
  have hD : IsOpen D := hW.preimage continuous_subtype_val
  obtain ⟨O, hO, hOE⟩ := isOpen_induced_iff.mp (e.isOpenMap D hD)
  have hpoint : (⟨y, hy⟩ : T) ∈ e '' D :=
    ⟨e.symm ⟨y, hy⟩, hyW, e.apply_symm_apply _⟩
  refine ⟨O, hO, ?_, V, hV, ?_⟩
  · rw [← hOE] at hpoint
    exact hpoint
  · let a : ((Subtype.val : T → Y) ⁻¹' O) ≃ₜ e '' D := Homeomorph.setCongr hOE
    exact ⟨(subtypePreimageHomeomorph T O).symm.trans
      (a.trans ((e.image D).symm.trans ((subtypePreimageHomeomorph S W).trans ψ)))⟩

private theorem local_chart_inter_open {X H : Type*} [TopologicalSpace X]
    [TopologicalSpace H] {S O : Set X} {x : X} (hO : IsOpen O) (hxO : x ∈ O)
    (hlocal : ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∃ V : Set H,
      IsOpen V ∧ Nonempty (↥(W ∩ S) ≃ₜ V)) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∃ V : Set H,
      IsOpen V ∧ Nonempty (↥(W ∩ (S ∩ O)) ≃ₜ V) := by
  obtain ⟨W, hW, hxW, V, hV, ⟨ψ⟩⟩ := hlocal
  let D := (Subtype.val : ↥(W ∩ S) → X) ⁻¹' O
  let V' := (Subtype.val : V → H) '' (ψ '' D)
  have hV' : IsOpen V' := hV.isOpenEmbedding_subtypeVal.isOpenMap _
    (ψ.isOpenMap D (hO.preimage continuous_subtype_val))
  have hdom : O ∩ (W ∩ S) = (W ∩ O) ∩ (S ∩ O) := by
    ext z
    simp only [mem_inter_iff]
    tauto
  let a : D ≃ₜ ↥((W ∩ O) ∩ (S ∩ O)) :=
    (subtypePreimageHomeomorph (W ∩ S) O).trans (Homeomorph.setCongr hdom)
  let b : (ψ '' D) ≃ₜ V' := IsEmbedding.subtypeVal.homeomorphImage (ψ '' D)
  exact ⟨W ∩ O, hW.inter hO, ⟨hxW, hxO⟩, V', hV',
    ⟨a.symm.trans ((ψ.image D).trans b)⟩⟩

theorem IsPolyhedralSphere.exists_isOpen_inter_homeomorph_of_two {M : Type*}
    [TopologicalSpace M] [T2Space M] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {P : Set M}
    (hP : IsPolyhedralSphere (n := n) 2 P) {y : M} (hy : y ∈ P) :
    ∃ W : Set M, IsOpen W ∧ y ∈ W ∧ ∃ V : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen V ∧ Nonempty (↥(W ∩ P) ≃ₜ V) := by
  obtain ⟨T, hT⟩ := hP
  exact local_chart_of_homeomorph T.piece.homeomorph hy
    (hT.exists_isOpen_inter_homeomorph_of_two (T.piece.homeomorph.symm ⟨y, hy⟩).property)

theorem IsPolyhedralSphere.exists_isOpen_inter_chart_image_homeomorph_of_two {M : Type*}
    [TopologicalSpace M] [T2Space M] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {P : Set M}
    (hP : IsPolyhedralSphere (n := n) 2 P)
    (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) {y : M}
    (hy : y ∈ P ∩ c.source) :
    ∃ W : Set (EuclideanSpace ℝ (Fin n)), IsOpen W ∧ c y ∈ W ∧
      ∃ V : Set (EuclideanSpace ℝ (Fin 2)), IsOpen V ∧
        Nonempty (↥(W ∩ c '' (P ∩ c.source)) ≃ₜ V) := by
  let e := c.homeomorphOfImageSubsetSource (s := P ∩ c.source) inter_subset_right rfl
  have hcy : c y ∈ c '' (P ∩ c.source) := mem_image_of_mem c hy
  have hback : (e.symm ⟨c y, hcy⟩ : M) = y := c.left_inv hy.2
  apply local_chart_of_homeomorph e hcy
  rw [hback]
  exact local_chart_inter_open c.open_source hy.2
    (hP.exists_isOpen_inter_homeomorph_of_two hy.1)

theorem IsPLCellOn.exists_isOpen_inter_boundary_homeomorph {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B : Set M} (h : IsPLCellOn 3 S B) {y : M} (hy : y ∈ B) :
    ∃ W : Set M, IsOpen W ∧ y ∈ W ∧ ∃ V : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen V ∧ Nonempty (↥(W ∩ B) ≃ₜ V) := by
  obtain ⟨P, r, u, hr, hu, -, hB⟩ := h
  have hb : IsPLBall 3 P := ⟨r, hr⟩
  have hSP : frontier P ⊆ P := hb.isPolyhedron.isClosed.frontier_subset
  rw [IsPLHomeomorphOn.image_stdSimplexBoundary (n := 2) hr] at hB
  let : CompactSpace (frontier P) :=
    isCompact_iff_compactSpace.mp hb.isPLSphere_frontier.isPolyhedron.isCompact
  have hemb : IsClosedEmbedding (fun x : frontier P => u x) :=
    (hu.continuousOn.mono hSP).domRestrict.isClosedEmbedding
      (fun x z hxz => Subtype.ext (hu.injOn (hSP x.property) (hSP z.property) hxz))
  have hrange : range (fun x : frontier P => u x) = B := by
    rw [hB]
    change range (u ∘ (Subtype.val : frontier P → EuclideanSpace ℝ (Fin 3))) = _
    rw [range_comp, Subtype.range_coe]
  let e := hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  exact local_chart_of_homeomorph e hy
    (hb.isPLSphere_frontier.exists_isOpen_inter_homeomorph_of_two (e.symm ⟨y, hy⟩).property)

theorem IsPLCellOn.exists_isOpen_inter_boundary_chart_image_homeomorph {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B : Set M} (h : IsPLCellOn 3 S B)
    (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) {y : M}
    (hy : y ∈ B ∩ c.source) :
    ∃ W : Set (EuclideanSpace ℝ (Fin 3)), IsOpen W ∧ c y ∈ W ∧
      ∃ V : Set (EuclideanSpace ℝ (Fin 2)), IsOpen V ∧
        Nonempty (↥(W ∩ c '' (B ∩ c.source)) ≃ₜ V) := by
  let e := c.homeomorphOfImageSubsetSource (s := B ∩ c.source) inter_subset_right rfl
  have hcy : c y ∈ c '' (B ∩ c.source) := mem_image_of_mem c hy
  have hback : (e.symm ⟨c y, hcy⟩ : M) = y := c.left_inv hy.2
  apply local_chart_of_homeomorph e hcy
  rw [hback]
  exact local_chart_inter_open c.open_source hy.2
    (h.exists_isOpen_inter_boundary_homeomorph hy.1)

end DifferentialGeometry.Topology.PiecewiseLinear
end PolyhedralSurfaceCharts

/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.LocallyPolyhedral
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldApproximation
public import DifferentialGeometry.Topology.PiecewiseLinear.Manifold
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPiece
public import DifferentialGeometry.Topology.PiecewiseLinear.SlabWedgePush
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Data.Nat.Nth
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.PartitionOfUnity
public import Mathlib.Topology.NatEmbedding
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.Subpath
public import DifferentialGeometry.Topology.PiecewiseLinear.BranchSlideConjugation

@[expose] public section

section StageTransport

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section Composition

variable {p n m : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁] [TopologicalSpace M₂]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M₂]

theorem isPLOn_comp_isPLOn_of_mapsTo {F : EuclideanSpace ℝ (Fin p) → M₁} {v : M₁ → M₂}
    {S : Set (EuclideanSpace ℝ (Fin p))} {R : Set M₁} (hv : IsPLOn n m v R)
    (hF : IsPLOn p n F S) (hmap : MapsTo F S R) : IsPLOn p m (v ∘ F) S := by
  intro x hx
  obtain ⟨hFc, hFp⟩ := (StructureGroupoid.liftPropWithinAt_self_source).mp (hF x hx)
  set e := chartAt (EuclideanSpace ℝ (Fin n)) (F x)
  have hFpa : IsPiecewiseAffineWithinAt ((e : M₁ → EuclideanSpace ℝ (Fin n)) ∘ F) S x := hFp
  have hvx := hv (F x) (hmap hx)
  have hvpa : IsPiecewiseAffineWithinAt
      ((chartAt (EuclideanSpace ℝ (Fin m)) (v (F x))) ∘ v ∘ (e.symm))
      (e.symm ⁻¹' R) (((e : M₁ → EuclideanSpace ℝ (Fin n)) ∘ F) x) := hvx.prop
  have hcomp := IsPiecewiseAffineWithinAt.comp
    (f := (e : M₁ → EuclideanSpace ℝ (Fin n)) ∘ F) (x := x) (s := S) hvpa hFpa
  obtain ⟨O, hO, hxO, hOsub⟩ := mem_nhdsWithin.mp
    (hFc.preimage_mem_nhdsWithin (e.open_source.mem_nhds (mem_chart_source _ _)))
  have hlocal := hcomp.inter_of_mem_nhds (hO.mem_nhds hxO)
  have hsetEq : (S ∩ ((e : M₁ → EuclideanSpace ℝ (Fin n)) ∘ F) ⁻¹' (e.symm ⁻¹' R)) ∩ O
      = S ∩ O := by
    refine Subset.antisymm (inter_subset_inter_left _ inter_subset_left) ?_
    rintro z ⟨hzS, hzO⟩
    have hzsrc : F z ∈ e.source := hOsub ⟨hzO, hzS⟩
    refine ⟨⟨hzS, ?_⟩, hzO⟩
    change e.symm (e (F z)) ∈ R
    rw [e.left_inv hzsrc]
    exact hmap hzS
  rw [hsetEq] at hlocal
  have hcongr : IsPiecewiseAffineWithinAt
      ((chartAt (EuclideanSpace ℝ (Fin m)) (v (F x))) ∘ (v ∘ F)) (S ∩ O) x := by
    refine hlocal.congr fun z hz => ?_
    have hzsrc : F z ∈ e.source := hOsub ⟨hz.2, hz.1⟩
    simp only [Function.comp_apply, e.left_inv hzsrc]
  exact (StructureGroupoid.liftPropWithinAt_self_source).mpr
    ⟨hvx.continuousWithinAt.comp hFc hmap, hcongr.of_inter_of_mem_nhds (hO.mem_nhds hxO)⟩

end Composition

section PieceTransport

variable {n d m : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁] [TopologicalSpace M₂]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M₂]

theorem PLPieceIn.isPLOn_of_eqOn_comp_invFunOn {Y : Set M₁}
    (T : PLPieceIn (EuclideanSpace ℝ (Fin d)) n M₁ Y)
    {w : EuclideanSpace ℝ (Fin d) → M₂} (hw : IsPLOn d m w T.complex.space)
    {F : M₁ → M₂} (hF : EqOn F (w ∘ Function.invFunOn T.map T.complex.space) Y) :
    IsPLOn n m F Y := by
  classical
  intro x hx
  have hinv : MapsTo (Function.invFunOn T.map T.complex.space) Y T.complex.space :=
    fun _ hy => T.bijOn.surjOn.mapsTo_invFunOn hy
  set a := Function.invFunOn T.map T.complex.space
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hxe : x ∈ e.source := mem_chart_source _ _
  have hleft : e.symm (e x) = x := e.left_inv hxe
  have hmem : e x ∈ e.target ∩ e.symm ⁻¹' Y := by
    refine ⟨e.map_source hxe, ?_⟩
    change e.symm (e x) ∈ Y
    rw [hleft]
    exact hx
  have hsymm : IsPiecewiseAffineOn (a ∘ (e.symm : EuclideanSpace ℝ (Fin n) → M₁))
      (e.target ∩ e.symm ⁻¹' Y) := T.isPiecewiseAffineOn_chart_symm e (chart_mem_atlas _ _)
  have hac : ContinuousWithinAt a Y x := by
    have hcont := hsymm.continuousOn (e x) hmem
    have hecont : ContinuousWithinAt (e : M₁ → EuclideanSpace ℝ (Fin n)) (Y ∩ e.source) x :=
      (e.continuousOn x hxe).mono inter_subset_right
    have hmaps : MapsTo (e : M₁ → EuclideanSpace ℝ (Fin n)) (Y ∩ e.source)
        (e.target ∩ e.symm ⁻¹' Y) := by
      intro z hz
      refine ⟨e.map_source hz.2, ?_⟩
      change e.symm (e z) ∈ Y
      rw [e.left_inv hz.2]
      exact hz.1
    have hcomp := hcont.comp hecont hmaps
    have hc2 : ContinuousWithinAt a (Y ∩ e.source) x := by
      refine hcomp.congr (fun z hz => ?_) ?_
      · simp only [Function.comp_apply, e.left_inv hz.2]
      · simp only [Function.comp_apply, hleft]
    exact (continuousWithinAt_inter (e.open_source.mem_nhds hxe)).mp hc2
  have hFx : F x = w (a x) := hF hx
  have hwp : IsPiecewiseAffineWithinAt
      ((chartAt (EuclideanSpace ℝ (Fin m)) (F x)) ∘ w) T.complex.space (a x) := by
    rw [hFx]
    exact ((StructureGroupoid.liftPropWithinAt_self_source).mp (hw (a x) (hinv hx))).2
  have hpoint : (a ∘ (e.symm : EuclideanSpace ℝ (Fin n) → M₁)) (e x) = a x := by
    simp only [Function.comp_apply, hleft]
  have hwp' : IsPiecewiseAffineWithinAt
      ((chartAt (EuclideanSpace ℝ (Fin m)) (F x)) ∘ w) T.complex.space
      ((a ∘ (e.symm : EuclideanSpace ℝ (Fin n) → M₁)) (e x)) := by
    rw [hpoint]
    exact hwp
  have hcomp := IsPiecewiseAffineWithinAt.comp
    (f := a ∘ (e.symm : EuclideanSpace ℝ (Fin n) → M₁)) (x := e x)
    (s := e.target ∩ e.symm ⁻¹' Y) hwp' (hsymm (e x) hmem)
  have hsub : e.target ∩ e.symm ⁻¹' Y
      ⊆ (a ∘ (e.symm : EuclideanSpace ℝ (Fin n) → M₁)) ⁻¹' T.complex.space :=
    fun _ hz => hinv hz.2
  rw [inter_eq_left.mpr hsub] at hcomp
  have hcongr : IsPiecewiseAffineWithinAt
      ((chartAt (EuclideanSpace ℝ (Fin m)) (F x)) ∘ F ∘ (e.symm))
      (e.target ∩ e.symm ⁻¹' Y) (e x) := by
    refine hcomp.congr fun z hz => ?_
    simp only [Function.comp_apply, hF hz.2]
  have hFc : ContinuousWithinAt F Y x :=
    ((hw (a x) (hinv hx)).continuousWithinAt.comp hac hinv).congr (fun z hz => hF hz) (hF hx)
  rw [inter_comm] at hcongr
  exact ⟨hFc, hcongr.of_inter_of_mem_nhds (e.open_target.mem_nhds (e.map_source hxe))⟩

end PieceTransport

section ModelApproximation

variable {n m : ℕ} {N : Type*} [MetricSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [HasGroupoid N (plGroupoid m)]

omit [HasGroupoid N (plGroupoid m)] in
theorem exists_pos_forall_exists_isPLOn_dist_lt_eqOn_of_biUnion {ι : Type*}
    {C : ι → Set (EuclideanSpace ℝ (Fin n))} (hC : ∀ i, IsPolyhedron (C i))
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsPolyhedron Q)
    {f : EuclideanSpace ℝ (Fin n) → N} (s : Finset ι)
    (hf : ContinuousOn f (Q ∪ ⋃ i ∈ s, C i))
    (hchart : ∀ i ∈ s, ∃ e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin m)),
      e ∈ (plGroupoid m).maximalAtlas N ∧ MapsTo f (C i) e.source)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ u : EuclideanSpace ℝ (Fin n) → N, IsPLOn n m u Q →
      (∀ x ∈ Q, dist (u x) (f x) < η) →
        ∃ g : EuclideanSpace ℝ (Fin n) → N, IsPLOn n m g (Q ∪ ⋃ i ∈ s, C i) ∧ EqOn g u Q ∧
          ∀ x ∈ Q ∪ ⋃ i ∈ s, C i, dist (g x) (f x) < ε := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty =>
    refine ⟨ε, hε, fun u hu hclose => ⟨u, ?_, fun _ _ => rfl, ?_⟩⟩
    · simpa using hu
    · intro x hx
      exact hclose x (by simpa using hx)
  | insert j t hj ih =>
    have hset : Q ∪ ⋃ i ∈ insert j t, C i = C j ∪ (Q ∪ ⋃ i ∈ t, C i) := by
      rw [Finset.set_biUnion_insert, Set.union_left_comm]
    rw [hset] at hf ⊢
    set U := Q ∪ ⋃ i ∈ t, C i
    have hU : IsPolyhedron U := hQ.union (IsPolyhedron.finsetBiUnion t hC)
    obtain ⟨e, he, hemap⟩ := hchart j (Finset.mem_insert_self j t)
    have hQ' : IsPolyhedron (U ∩ C j) := hU.inter (hC j)
    obtain ⟨η₁, hη₁, hη₁prop⟩ :=
      exists_pos_forall_exists_isPLOn_dist_lt_eqOn_of_mapsTo_chart (hC j) (hC j).isCompact
        hQ' inter_subset_right (hf.mono subset_union_left) e he hemap hε
    obtain ⟨η₂, hη₂, hη₂prop⟩ :=
      ih (hf.mono subset_union_right) (fun i hi => hchart i (Finset.mem_insert_of_mem hi))
        (lt_min hε hη₁)
    refine ⟨η₂, hη₂, fun u hu hclose => ?_⟩
    obtain ⟨g₀, hg₀, hg₀Q, hg₀d⟩ := hη₂prop u hu hclose
    obtain ⟨g₁, hg₁, hg₁eq, hg₁d⟩ :=
      hη₁prop g₀ (hg₀.mono_of_isPolyhedron hQ' inter_subset_left)
        (fun x hx => lt_of_lt_of_le (hg₀d x hx.1) (min_le_right _ _))
    refine ⟨(C j).piecewise g₁ g₀, ?_, ?_, ?_⟩
    · exact hg₁.piecewise_of_isClosed hg₀ (hC j).isClosed hU.isClosed
        (fun x hx => hg₁eq ⟨hx.2, hx.1⟩)
    · intro x hx
      have hxU : x ∈ U := subset_union_left hx
      by_cases hxV : x ∈ C j
      · rw [Set.piecewise_eq_of_mem _ _ _ hxV, hg₁eq ⟨hxU, hxV⟩]
        exact hg₀Q hx
      · rw [Set.piecewise_eq_of_notMem _ _ _ hxV]
        exact hg₀Q hx
    · intro x hx
      by_cases hxV : x ∈ C j
      · rw [Set.piecewise_eq_of_mem _ _ _ hxV]
        exact hg₁d x hxV
      · rw [Set.piecewise_eq_of_notMem _ _ _ hxV]
        exact lt_of_lt_of_le (hg₀d x (hx.resolve_left hxV)) (min_le_left _ _)

theorem exists_pos_forall_exists_isPLOn_dist_lt_eqOn
    {P Q : Set (EuclideanSpace ℝ (Fin n))} (hP : IsPolyhedron P) (hQ : IsPolyhedron Q)
    (hQP : Q ⊆ P) {f : EuclideanSpace ℝ (Fin n) → N} (hf : ContinuousOn f P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ u : EuclideanSpace ℝ (Fin n) → N, IsPLOn n m u Q →
      (∀ x ∈ Q, dist (u x) (f x) < η) →
        ∃ g : EuclideanSpace ℝ (Fin n) → N, IsPLOn n m g P ∧ EqOn g u Q ∧
          ∀ x ∈ P, dist (g x) (f x) < ε := by
  obtain ⟨D, S, hD, hunion, hchart⟩ := exists_finsetBiUnion_eq_mapsTo_chart (m := m) hP hf
  have hQunion : Q ∪ ⋃ s ∈ S, D s = P := by
    rw [hunion]
    exact union_eq_self_of_subset_left hQP
  obtain ⟨η, hη, hηprop⟩ :=
    exists_pos_forall_exists_isPLOn_dist_lt_eqOn_of_biUnion hD hQ S
      (by rw [hQunion]; exact hf) hchart hε
  refine ⟨η, hη, fun u hu hclose => ?_⟩
  obtain ⟨g, hg, hgQ, hgd⟩ := hηprop u hu hclose
  rw [hQunion] at hg hgd
  exact ⟨g, hg, hgQ, hgd⟩

end ModelApproximation

namespace LocallyFinitePieceTower

section Stage

variable {n : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁] [MetricSpace M₂]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₂]
  {K : Set M₁}

private noncomputable def stagePiece (T : LocallyFinitePieceTower n M₁ K) (i : ℕ) :
    PLPieceIn (EuclideanSpace ℝ (Fin (T.piece i).ambientDim)) n M₁ (T.coreSpace i) :=
  (T.piece i).piece.restrict (T.core i) (T.core_le i)

theorem exists_isPLOn_coreSpace_eqOn_comp (T : LocallyFinitePieceTower n M₁ K) (i : ℕ)
    {w : EuclideanSpace ℝ (Fin (T.piece i).ambientDim) → M₂}
    (hw : IsPLOn (T.piece i).ambientDim n w (T.core i).space) :
    ∃ f : M₁ → M₂, IsPLOn n n f (T.coreSpace i) ∧
      ∀ y ∈ (T.core i).space, f ((T.piece i).piece.map y) = w y := by
  classical
  refine ⟨fun x => w (Function.invFunOn (T.piece i).piece.map (T.core i).space x), ?_, ?_⟩
  · exact (T.stagePiece i).isPLOn_of_eqOn_comp_invFunOn hw fun _ _ => rfl
  · intro y hy
    have hleft : Function.invFunOn (T.piece i).piece.map (T.core i).space
        ((T.piece i).piece.map y) = y := (T.stagePiece i).bijOn.injOn.leftInvOn_invFunOn hy
    simp only [hleft]

variable [HasGroupoid M₂ (plGroupoid n)]

theorem exists_isPLOn_dist_lt_coreSpace (T : LocallyFinitePieceTower n M₁ K) (i : ℕ)
    {h : M₁ → M₂} (hh : ContinuousOn h (T.coreSpace i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : M₁ → M₂, IsPLOn n n f (T.coreSpace i) ∧
      ∀ x ∈ T.coreSpace i, dist (f x) (h x) < ε := by
  classical
  have hfin : Finite (T.core i).faces := (T.core_faces_finite i).to_subtype
  have hP : IsPolyhedron (T.core i).space := PiecewiseLinear.isPolyhedron_space (T.core i)
  have hmaps : MapsTo (T.piece i).piece.map (T.core i).space (T.coreSpace i) :=
    (T.stagePiece i).bijOn.mapsTo
  have hcont : ContinuousOn (h ∘ (T.piece i).piece.map) (T.core i).space :=
    hh.comp (T.stagePiece i).continuousOn hmaps
  obtain ⟨w, hw, hwd⟩ := exists_isPLOn_dist_lt (m := n) hP hcont hε
  obtain ⟨f, hf, hfeq⟩ := T.exists_isPLOn_coreSpace_eqOn_comp i hw
  refine ⟨f, hf, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ :=
    (show x ∈ (T.piece i).piece.map '' (T.core i).space from hx)
  rw [hfeq y hy]
  exact hwd y hy

theorem exists_pos_forall_exists_isPLOn_eqOn_dist_lt_coreSpace_succ
    (T : LocallyFinitePieceTower n M₁ K) (i : ℕ) {h : M₁ → M₂}
    (hh : ContinuousOn h (T.coreSpace (i + 1))) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ g : M₁ → M₂, IsPLOn n n g (T.coreSpace i) →
      (∀ x ∈ T.coreSpace i, dist (g x) (h x) < η) →
        ∃ f : M₁ → M₂, IsPLOn n n f (T.coreSpace (i + 1)) ∧ EqOn f g (T.coreSpace i) ∧
          ∀ x ∈ T.coreSpace (i + 1), dist (f x) (h x) < ε := by
  classical
  have hfinP : Finite (T.core (i + 1)).faces := (T.core_faces_finite (i + 1)).to_subtype
  have hfinQ : Finite (T.coreImage i).faces := (T.coreImage_faces_finite i).to_subtype
  have hP : IsPolyhedron (T.core (i + 1)).space :=
    PiecewiseLinear.isPolyhedron_space (T.core (i + 1))
  have hQ : IsPolyhedron (T.coreImage i).space :=
    PiecewiseLinear.isPolyhedron_space (T.coreImage i)
  have hQP : (T.coreImage i).space ⊆ (T.core (i + 1)).space :=
    space_mono_of_faces_subset (T.coreImage_le i)
  have hQimg : (T.piece (i + 1)).piece.map '' (T.coreImage i).space = T.coreSpace i := by
    have hsig := (T.embed_isPLHomeomorphOn i).1.image_eq
    rw [← hsig, image_image]
    exact (show EqOn
      (fun y => (T.piece (i + 1)).piece.map (simplicialMap (T.core i) (T.embed i) y))
      (T.piece i).piece.map (T.core i).space from fun y hy => T.map_embed i y hy).image_eq
  have hmapsP : MapsTo (T.piece (i + 1)).piece.map (T.core (i + 1)).space
      (T.coreSpace (i + 1)) := (T.stagePiece (i + 1)).bijOn.mapsTo
  have hmapsQ : MapsTo (T.piece (i + 1)).piece.map (T.coreImage i).space (T.coreSpace i) := by
    intro y hy
    rw [← hQimg]
    exact mem_image_of_mem _ hy
  have hcont : ContinuousOn (h ∘ (T.piece (i + 1)).piece.map) (T.core (i + 1)).space :=
    hh.comp (T.stagePiece (i + 1)).continuousOn hmapsP
  obtain ⟨η, hη, hηprop⟩ :=
    exists_pos_forall_exists_isPLOn_dist_lt_eqOn (m := n) hP hQ hQP hcont hε
  refine ⟨η, hη, fun g hg hgd => ?_⟩
  have hmpQ : IsPLOn (T.piece (i + 1)).ambientDim n (T.piece (i + 1)).piece.map
      (T.coreImage i).space := by
    have h0 := (T.stagePiece (i + 1)).isPLOn_comp (f := id)
      hQ.isLocallyPolyhedral.isPiecewiseAffineOn_id (fun _ hy => hQP hy)
    exact h0
  have hu : IsPLOn (T.piece (i + 1)).ambientDim n (g ∘ (T.piece (i + 1)).piece.map)
      (T.coreImage i).space := isPLOn_comp_isPLOn_of_mapsTo hg hmpQ hmapsQ
  obtain ⟨w, hw, hweq, hwd⟩ :=
    hηprop (g ∘ (T.piece (i + 1)).piece.map) hu fun y hy => hgd _ (hmapsQ hy)
  obtain ⟨f, hf, hfeq⟩ := T.exists_isPLOn_coreSpace_eqOn_comp (i + 1) hw
  refine ⟨f, hf, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ :=
      (show x ∈ (T.piece (i + 1)).piece.map '' (T.coreImage i).space by rw [hQimg]; exact hx)
    have h1 : f ((T.piece (i + 1)).piece.map y) = w y := hfeq y (hQP hy)
    have h2 : w y = g ((T.piece (i + 1)).piece.map y) := hweq hy
    rw [h1, h2]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ :=
      (show x ∈ (T.piece (i + 1)).piece.map '' (T.core (i + 1)).space from hx)
    rw [hfeq y hy]
    exact hwd y hy

end Stage

end LocallyFinitePieceTower

section Obligation

def PLApproximationStagewise (n : ℕ) : Prop :=
  ∀ {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁] [SecondCountableTopology M₁]
    [MetricSpace M₂] [SecondCountableTopology M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₂]
    [HasGroupoid M₁ (plGroupoid n)] [HasGroupoid M₂ (plGroupoid n)]
    {K : Set M₁} (T : LocallyFinitePieceTower n M₁ K),
    (∀ i, IsCombinatorialManifoldWithBoundary n (T.piece i).piece.complex) →
    ∀ {h : M₁ → M₂}, Topology.IsEmbedding (K.domRestrict h) →
      (∀ (f : M₁ → M₂), IsPLOn n n f (T.coreSpace 0) → ∀ {ε : ℝ}, 0 < ε →
          (∀ x ∈ T.coreSpace 0, dist (f x) (h x) < ε) →
          ∃ f' : M₁ → M₂, IsPLOn n n f' (T.coreSpace 0) ∧ InjOn f' (T.coreSpace 0) ∧
            ∀ x ∈ T.coreSpace 0, dist (f' x) (h x) < ε) ∧
        ∀ (i : ℕ) (g f : M₁ → M₂), IsPLHomeomorphInto n g (T.coreSpace i) →
          IsPLOn n n f (T.coreSpace (i + 1)) → EqOn f g (T.coreSpace i) →
          ∀ {ε : ℝ}, 0 < ε → (∀ x ∈ T.coreSpace (i + 1), dist (f x) (h x) < ε) →
            ∃ f' : M₁ → M₂, IsPLOn n n f' (T.coreSpace (i + 1)) ∧
              InjOn f' (T.coreSpace (i + 1)) ∧ EqOn f' g (T.coreSpace i) ∧
                ∀ x ∈ T.coreSpace (i + 1), dist (f' x) (h x) < ε

namespace LocallyFinitePieceTower

section Witness

variable {n : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁] [MetricSpace M₂]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₂]
  {K : Set M₁}

theorem exists_isPLOn_injOn_eqOn_dist_lt_of_eqOn_of_subset
    (T : LocallyFinitePieceTower n M₁ K) {i : ℕ}
    (hsub : T.coreSpace (i + 1) ⊆ T.coreSpace i) {g f h : M₁ → M₂} {ε : ℝ}
    (hg : InjOn g (T.coreSpace i)) (hf : IsPLOn n n f (T.coreSpace (i + 1)))
    (hfg : EqOn f g (T.coreSpace i))
    (hd : ∀ x ∈ T.coreSpace (i + 1), dist (f x) (h x) < ε) :
    ∃ f' : M₁ → M₂, IsPLOn n n f' (T.coreSpace (i + 1)) ∧ InjOn f' (T.coreSpace (i + 1)) ∧
      EqOn f' g (T.coreSpace i) ∧ ∀ x ∈ T.coreSpace (i + 1), dist (f' x) (h x) < ε :=
  ⟨f, hf, fun _ hx _ hy hxy =>
    hg (hsub hx) (hsub hy) ((hfg (hsub hx)).symm.trans (hxy.trans (hfg (hsub hy)))), hfg, hd⟩

end Witness

section Reduction

variable {n : ℕ} {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁]
  [SecondCountableTopology M₁] [MetricSpace M₂] [SecondCountableTopology M₂]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₂]
  [HasGroupoid M₁ (plGroupoid n)] [HasGroupoid M₂ (plGroupoid n)]

theorem exists_isPLOn_injOn_dist_lt_coreSpace_zero
    (H : PLApproximationStagewise.{u} n) {K : Set M₁} (T : LocallyFinitePieceTower n M₁ K)
    (hT : ∀ i, IsCombinatorialManifoldWithBoundary n (T.piece i).piece.complex)
    {h : M₁ → M₂} (hh : Topology.IsEmbedding (K.domRestrict h)) {φ : M₁ → ℝ}
    (hφ : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ T.coreSpace 0, c ≤ φ x) :
    ∃ f : M₁ → M₂, IsPLOn n n f (T.coreSpace 0) ∧ InjOn f (T.coreSpace 0) ∧
      ∀ x ∈ T.coreSpace 0, dist (f x) (h x) < φ x := by
  obtain ⟨c, hc, hcle⟩ := hφ
  have hcont : ContinuousOn h (T.coreSpace 0) :=
    (continuousOn_iff_continuous_domRestrict.mpr hh.continuous).mono
      (T.core_space_subset_union 0)
  obtain ⟨f, hf, hfd⟩ := T.exists_isPLOn_dist_lt_coreSpace 0 hcont hc
  obtain ⟨f', hf', hinj', hd'⟩ := (H T hT hh).1 f hf hc hfd
  exact ⟨f', hf', hinj', fun x hx => lt_of_lt_of_le (hd' x hx) (hcle x hx)⟩

theorem exists_pos_forall_exists_isPLOn_injOn_eqOn_dist_lt_coreSpace_succ
    (H : PLApproximationStagewise.{u} n) {K : Set M₁} (T : LocallyFinitePieceTower n M₁ K)
    (hT : ∀ i, IsCombinatorialManifoldWithBoundary n (T.piece i).piece.complex)
    {h : M₁ → M₂} (hh : Topology.IsEmbedding (K.domRestrict h)) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ g : M₁ → M₂, IsPLHomeomorphInto n g (T.coreSpace i) →
      (∀ x ∈ T.coreSpace i, dist (g x) (h x) < η) →
        ∃ f : M₁ → M₂, IsPLOn n n f (T.coreSpace (i + 1)) ∧ InjOn f (T.coreSpace (i + 1)) ∧
          EqOn f g (T.coreSpace i) ∧ ∀ x ∈ T.coreSpace (i + 1), dist (f x) (h x) < ε := by
  have hcont : ContinuousOn h (T.coreSpace (i + 1)) :=
    (continuousOn_iff_continuous_domRestrict.mpr hh.continuous).mono
      (T.core_space_subset_union (i + 1))
  obtain ⟨η, hη, hηprop⟩ :=
    T.exists_pos_forall_exists_isPLOn_eqOn_dist_lt_coreSpace_succ i hcont hε
  refine ⟨η, hη, fun g hg hgd => ?_⟩
  obtain ⟨f, hf, hfeq, hfd⟩ := hηprop g hg.isPLOn hgd
  exact (H T hT hh).2 i g f hg hf hfeq hε hfd

end Reduction

end LocallyFinitePieceTower

end Obligation

end DifferentialGeometry.Topology.PiecewiseLinear

end StageTransport

section BufferedSlabWedgePush

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable section

def bufferedSlabWedgeHat (c ρ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  slabWedgeHat (c + 2 * ρ) (p + (ρ, 0, 0))

def positiveBufferedWedgePush (c ρ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  positiveWedgePush (c + 2 * ρ) (p + (ρ, 0, 0)) - (ρ, 0, 0)

def negativeBufferedWedgePush (c ρ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  negativeWedgePush (c + 2 * ρ) (p + (ρ, 0, 0)) - (ρ, 0, 0)

def bufferedSlabWedgeSupport (c ρ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  (fun p => p - (ρ, 0, 0)) '' slabWedgeSupport (c + 2 * ρ)

theorem bufferedSlabWedgeHat_left_endpoint {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ) :
    bufferedSlabWedgeHat c ρ (0, 0, 0) = ρ / 4 := by
  rw [bufferedSlabWedgeHat]
  have hmem : ρ ∈ Icc (0 : ℝ) (c + 2 * ρ) := by constructor <;> linarith
  rw [show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) + (ρ, (0 : ℝ), (0 : ℝ)) =
      (ρ, (0 : ℝ), (0 : ℝ)) by simp, slabWedgeHat_axis _ _ hmem]
  rw [min_eq_left]
  linarith

theorem bufferedSlabWedgeHat_right_endpoint {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ) :
    bufferedSlabWedgeHat c ρ (c, 0, 0) = ρ / 4 := by
  rw [bufferedSlabWedgeHat]
  have hmem : c + ρ ∈ Icc (0 : ℝ) (c + 2 * ρ) := by constructor <;> linarith
  rw [show (c, (0 : ℝ), (0 : ℝ)) + (ρ, (0 : ℝ), (0 : ℝ)) =
      (c + ρ, (0 : ℝ), (0 : ℝ)) by simp,
    slabWedgeHat_axis _ _ hmem]
  rw [show c + 2 * ρ - (c + ρ) = ρ by ring, min_eq_right]
  linarith

theorem isCompact_bufferedSlabWedgeSupport (c ρ : ℝ) :
    IsCompact (bufferedSlabWedgeSupport c ρ) := by
  exact (isCompact_slabWedgeSupport (c + 2 * ρ)).image
    (continuous_id.sub continuous_const)

theorem isPLHomeomorphOn_positiveBufferedWedgePush (c ρ : ℝ) :
    IsPLHomeomorphOn (positiveBufferedWedgePush c ρ) univ univ := by
  have h := ((isPLHomeomorphOn_add_const (ρ, (0 : ℝ), (0 : ℝ))).trans
    (isPLHomeomorphOn_positiveWedgePush (c + 2 * ρ))).trans
      (isPLHomeomorphOn_add_const (-(ρ, (0 : ℝ), (0 : ℝ))))
  refine h.congr fun p _ => ?_
  simp only [Function.comp_apply, positiveBufferedWedgePush, sub_eq_add_neg]

theorem isPLHomeomorphOn_negativeBufferedWedgePush (c ρ : ℝ) :
    IsPLHomeomorphOn (negativeBufferedWedgePush c ρ) univ univ := by
  have h := ((isPLHomeomorphOn_add_const (ρ, (0 : ℝ), (0 : ℝ))).trans
    (isPLHomeomorphOn_negativeWedgePush (c + 2 * ρ))).trans
      (isPLHomeomorphOn_add_const (-(ρ, (0 : ℝ), (0 : ℝ))))
  refine h.congr fun p _ => ?_
  simp only [Function.comp_apply, negativeBufferedWedgePush, sub_eq_add_neg]

noncomputable def positiveBufferedWedgePushHomeomorph (c ρ : ℝ) :
    (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) :=
  (Homeomorph.Set.univ _).symm.trans
    ((isPLHomeomorphOn_positiveBufferedWedgePush c ρ).homeomorph.trans
      (Homeomorph.Set.univ _))

noncomputable def negativeBufferedWedgePushHomeomorph (c ρ : ℝ) :
    (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) :=
  (Homeomorph.Set.univ _).symm.trans
    ((isPLHomeomorphOn_negativeBufferedWedgePush c ρ).homeomorph.trans
      (Homeomorph.Set.univ _))

@[simp]
theorem positiveBufferedWedgePushHomeomorph_apply (c ρ : ℝ) (p : ℝ × ℝ × ℝ) :
    positiveBufferedWedgePushHomeomorph c ρ p = positiveBufferedWedgePush c ρ p := rfl

@[simp]
theorem negativeBufferedWedgePushHomeomorph_apply (c ρ : ℝ) (p : ℝ × ℝ × ℝ) :
    negativeBufferedWedgePushHomeomorph c ρ p = negativeBufferedWedgePush c ρ p := rfl

theorem eqOn_positiveBufferedWedgePush_id_compl_support (c ρ : ℝ) :
    EqOn (positiveBufferedWedgePush c ρ) id (bufferedSlabWedgeSupport c ρ)ᶜ := by
  intro p hp
  have hnot : p + (ρ, 0, 0) ∉ slabWedgeSupport (c + 2 * ρ) := by
    intro hmem
    apply hp
    refine ⟨p + (ρ, 0, 0), hmem, ?_⟩
    simp
  rw [positiveBufferedWedgePush,
    eqOn_positiveWedgePush_id_compl_support (c + 2 * ρ) hnot]
  simp

theorem eqOn_negativeBufferedWedgePush_id_compl_support (c ρ : ℝ) :
    EqOn (negativeBufferedWedgePush c ρ) id (bufferedSlabWedgeSupport c ρ)ᶜ := by
  intro p hp
  have hnot : p + (ρ, 0, 0) ∉ slabWedgeSupport (c + 2 * ρ) := by
    intro hmem
    apply hp
    refine ⟨p + (ρ, 0, 0), hmem, ?_⟩
    simp
  rw [negativeBufferedWedgePush,
    eqOn_negativeWedgePush_id_compl_support (c + 2 * ρ) hnot]
  simp

@[simp]
theorem positiveBufferedWedgePush_fst (c ρ : ℝ) (p : ℝ × ℝ × ℝ) :
    (positiveBufferedWedgePush c ρ p).1 = p.1 := by
  simp [positiveBufferedWedgePush]

@[simp]
theorem negativeBufferedWedgePush_fst (c ρ : ℝ) (p : ℝ × ℝ × ℝ) :
    (negativeBufferedWedgePush c ρ p).1 = p.1 := by
  simp [negativeBufferedWedgePush]

theorem image_positiveBufferedWedgePush_fstFiber (c ρ a : ℝ) :
    positiveBufferedWedgePush c ρ '' {p : ℝ × ℝ × ℝ | p.1 = a} =
      {p : ℝ × ℝ × ℝ | p.1 = a} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    simpa only [mem_ofPred_eq, positiveBufferedWedgePush_fst] using hp
  · intro p hp
    obtain ⟨q, _, hq⟩ :=
      (isPLHomeomorphOn_positiveBufferedWedgePush c ρ).bijOn.surjOn (mem_univ p)
    refine ⟨q, ?_, hq⟩
    have hfst := congrArg (fun z : ℝ × ℝ × ℝ => z.1) hq
    simpa only [mem_ofPred_eq, positiveBufferedWedgePush_fst] using hfst.trans hp

theorem image_negativeBufferedWedgePush_fstFiber (c ρ a : ℝ) :
    negativeBufferedWedgePush c ρ '' {p : ℝ × ℝ × ℝ | p.1 = a} =
      {p : ℝ × ℝ × ℝ | p.1 = a} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    simpa only [mem_ofPred_eq, negativeBufferedWedgePush_fst] using hp
  · intro p hp
    obtain ⟨q, _, hq⟩ :=
      (isPLHomeomorphOn_negativeBufferedWedgePush c ρ).bijOn.surjOn (mem_univ p)
    refine ⟨q, ?_, hq⟩
    have hfst := congrArg (fun z : ℝ × ℝ × ℝ => z.1) hq
    simpa only [mem_ofPred_eq, negativeBufferedWedgePush_fst] using hfst.trans hp

theorem image_positiveBufferedWedgePush_wedgeSlabBoundary (c ρ : ℝ) :
    positiveBufferedWedgePush c ρ '' wedgeSlabBoundary c = wedgeSlabBoundary c := by
  change positiveBufferedWedgePush c ρ ''
      ({p : ℝ × ℝ × ℝ | p.1 = 0} ∪ {p : ℝ × ℝ × ℝ | p.1 = c}) =
    {p : ℝ × ℝ × ℝ | p.1 = 0} ∪ {p : ℝ × ℝ × ℝ | p.1 = c}
  rw [image_union]
  exact congrArg₂ (· ∪ ·) (image_positiveBufferedWedgePush_fstFiber c ρ 0)
    (image_positiveBufferedWedgePush_fstFiber c ρ c)

theorem image_negativeBufferedWedgePush_wedgeSlabBoundary (c ρ : ℝ) :
    negativeBufferedWedgePush c ρ '' wedgeSlabBoundary c = wedgeSlabBoundary c := by
  change negativeBufferedWedgePush c ρ ''
      ({p : ℝ × ℝ × ℝ | p.1 = 0} ∪ {p : ℝ × ℝ × ℝ | p.1 = c}) =
    {p : ℝ × ℝ × ℝ | p.1 = 0} ∪ {p : ℝ × ℝ × ℝ | p.1 = c}
  rw [image_union]
  exact congrArg₂ (· ∪ ·) (image_negativeBufferedWedgePush_fstFiber c ρ 0)
    (image_negativeBufferedWedgePush_fstFiber c ρ c)

theorem disjoint_positive_negative_bufferedWedgePush_on_slabFold {c ρ : ℝ}
    (hρ : 0 < ρ) :
    Disjoint (positiveBufferedWedgePush c ρ '' positiveSlabFold c)
      (negativeBufferedWedgePush c ρ '' negativeSlabFold c) := by
  rw [Set.disjoint_left]
  rintro w ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
  have hp' : p + (ρ, 0, 0) ∈
      positiveSlabFold (c + 2 * ρ) ∩ wedgeSlabInterior (c + 2 * ρ) := by
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · change 0 ≤ (p + (ρ, 0, 0)).1 ∧
          (p + (ρ, 0, 0)).1 ≤ c + 2 * ρ
        change 0 ≤ p.1 + ρ ∧ p.1 + ρ ≤ c + 2 * ρ
        exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
      · simpa using hp.2
    · change 0 < (p + (ρ, 0, 0)).1 ∧
        (p + (ρ, 0, 0)).1 < c + 2 * ρ
      change 0 < p.1 + ρ ∧ p.1 + ρ < c + 2 * ρ
      exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have hq' : q + (ρ, 0, 0) ∈
      negativeSlabFold (c + 2 * ρ) ∩ wedgeSlabInterior (c + 2 * ρ) := by
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · change 0 ≤ (q + (ρ, 0, 0)).1 ∧
          (q + (ρ, 0, 0)).1 ≤ c + 2 * ρ
        change 0 ≤ q.1 + ρ ∧ q.1 + ρ ≤ c + 2 * ρ
        exact ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
      · simpa using hq.2
    · change 0 < (q + (ρ, 0, 0)).1 ∧
        (q + (ρ, 0, 0)).1 < c + 2 * ρ
      change 0 < q.1 + ρ ∧ q.1 + ρ < c + 2 * ρ
      exact ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
  have heq : negativeWedgePush (c + 2 * ρ) (q + (ρ, 0, 0)) =
      positiveWedgePush (c + 2 * ρ) (p + (ρ, 0, 0)) := by
    rw [negativeBufferedWedgePush, positiveBufferedWedgePush] at hqp
    exact sub_left_inj.mp hqp
  exact Set.disjoint_left.mp disjoint_positive_negative_wedge_push_on_slabInterior
    ⟨p + (ρ, 0, 0), hp', rfl⟩
    ⟨q + (ρ, 0, 0), hq', heq⟩

end

end DifferentialGeometry.Topology.PiecewiseLinear

end BufferedSlabWedgePush

section InwardComponentTransport

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem Homeomorph.mapsTo_inter_interior_of_push_frontier {M : Type*}
    [TopologicalSpace M] (ψ : M ≃ₜ M) {T B : Set M}
    (hmap : MapsTo ψ T T) (hpush : MapsTo ψ (frontier T ∩ B) (interior T)) :
    MapsTo ψ (T ∩ B) (interior T) := by
  intro x hx
  by_cases hxi : x ∈ interior T
  · have hi : ψ '' interior T ⊆ interior T := by
      rw [ψ.image_interior]
      exact interior_mono hmap.image_subset
    exact hi ⟨x, hxi, rfl⟩
  · exact hpush ⟨⟨subset_closure hx.1, hxi⟩, hx.2⟩

theorem Homeomorph.exists_component_containing_outside_new_region {M : Type*}
    [TopologicalSpace M] (ψ : M ≃ₜ M) {S T T' : Set M}
    (hcomponent : ∃ y₀ ∈ S, ∀ z ∈ S, z ∉ T → z ∈ connectedComponentIn S y₀)
    (hmap : MapsTo ψ (T ∩ S) T') :
    ∃ y₀ ∈ ψ '' S, ∀ z ∈ ψ '' S, z ∉ T' →
      z ∈ connectedComponentIn (ψ '' S) y₀ := by
  obtain ⟨y₀, hy₀, hc⟩ := hcomponent
  refine ⟨ψ y₀, ⟨y₀, hy₀, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩ hn
  rw [← ψ.image_connectedComponentIn hy₀]
  exact ⟨z, hc z hz (fun hzT => hn (hmap ⟨hzT, hz⟩)), rfl⟩

theorem Homeomorph.closure_components_image_subset {M : Type*}
    [TopologicalSpace M] (ψ : M ≃ₜ M) {S B T T' : Set M}
    (hSB : S ⊆ B) (hB : IsClosed B) {a : M} (ha : a ∈ S)
    (htrap : ∀ y ∈ S, y ∉ connectedComponentIn S a →
      closure (connectedComponentIn S y) ⊆ T)
    (hmap : MapsTo ψ (T ∩ B) T') :
    ∀ y ∈ ψ '' S, y ∉ connectedComponentIn (ψ '' S) (ψ a) →
      closure (connectedComponentIn (ψ '' S) y) ⊆ T' := by
  rintro _ ⟨y, hy, rfl⟩ hne
  have hyne : y ∉ connectedComponentIn S a := by
    intro hya
    apply hne
    rw [← ψ.image_connectedComponentIn ha]
    exact ⟨y, hya, rfl⟩
  rw [← ψ.image_connectedComponentIn hy, ← ψ.image_closure]
  rintro _ ⟨z, hz, rfl⟩
  exact hmap ⟨htrap y hy hyne hz,
    closure_minimal ((connectedComponentIn_subset S y).trans hSB) hB hz⟩

theorem Homeomorph.exists_piercing_components_interior_trapped {M : Type*}
    [TopologicalSpace M] (ψ : M ≃ₜ M) {A B T : Set M}
    (hA : ψ '' A = A) (hB : IsClosed B)
    (hmap : MapsTo ψ T T) (hpush : MapsTo ψ (frontier T ∩ B) (interior T))
    {a b : M} (ha : a ∈ B ∩ A) (hb : b ∈ B \ A)
    (hin : ∀ y ∈ B ∩ A, y ∉ connectedComponentIn (B ∩ A) a →
      closure (connectedComponentIn (B ∩ A) y) ⊆ T)
    (hout : ∀ y ∈ B \ A, y ∉ connectedComponentIn (B \ A) b →
      closure (connectedComponentIn (B \ A) y) ⊆ T) :
    ∃ a' ∈ ψ '' B ∩ A, ∃ b' ∈ ψ '' B \ A,
      (∀ y ∈ ψ '' B ∩ A, y ∉ connectedComponentIn (ψ '' B ∩ A) a' →
        closure (connectedComponentIn (ψ '' B ∩ A) y) ⊆ interior T) ∧
      ∀ y ∈ ψ '' B \ A, y ∉ connectedComponentIn (ψ '' B \ A) b' →
        closure (connectedComponentIn (ψ '' B \ A) y) ⊆ interior T := by
  have hpush' := Homeomorph.mapsTo_inter_interior_of_push_frontier ψ hmap hpush
  have hin' := Homeomorph.closure_components_image_subset ψ inter_subset_left hB ha hin hpush'
  have hout' := Homeomorph.closure_components_image_subset ψ sdiff_subset hB hb hout hpush'
  have ha' : ψ a ∈ ψ '' (B ∩ A) := ⟨a, ha, rfl⟩
  have hb' : ψ b ∈ ψ '' (B \ A) := ⟨b, hb, rfl⟩
  rw [image_inter ψ.injective, hA] at ha' hin'
  rw [image_sdiff ψ.injective, hA] at hb' hout'
  exact ⟨ψ a, ha', ψ b, hb', hin', hout'⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end InwardComponentTransport

section SlabWedgeConjugation

open Set
open scoped Manifold

namespace OpenPartialHomeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem disjoint_conjugateMap_images (e : _root_.OpenPartialHomeomorph X Y)
    {f g : Y → Y} (hf : MapsTo f e.target e.target) (hg : MapsTo g e.target e.target)
    {A B : Set Y} (hA : A ⊆ e.target) (hB : B ⊆ e.target)
    (hdisj : Disjoint (f '' A) (g '' B)) :
    Disjoint (e.conjugateMap f '' (e.symm '' A))
      (e.conjugateMap g '' (e.symm '' B)) := by
  rw [Set.disjoint_left]
  rintro w ⟨u, ⟨p, hp, rfl⟩, rfl⟩ ⟨v, ⟨q, hq, rfl⟩, heq⟩
  have hps : e.symm p ∈ e.source := e.map_target (hA hp)
  have hqs : e.symm q ∈ e.source := e.map_target (hB hq)
  rw [e.conjugateMap_of_mem _ hps, e.right_inv (hA hp),
    e.conjugateMap_of_mem _ hqs, e.right_inv (hB hq)] at heq
  have hfg : f p = g q := by
    have h := congrArg e heq
    rw [e.right_inv (hg (hB hq)), e.right_inv (hf (hA hp))] at h
    exact h.symm
  exact Set.disjoint_left.mp hdisj ⟨p, hp, rfl⟩ ⟨q, hq, hfg.symm⟩

end OpenPartialHomeomorph

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem mapsTo_of_injective_eqOn_compl {X : Type*} {f : X → X} {C : Set X}
    (hf : Function.Injective f) (hfix : EqOn f id Cᶜ) : MapsTo f C C := by
  intro x hx
  by_contra hfx
  have hffx : f (f x) = f x := hfix hfx
  exact hfx ((hf hffx).symm ▸ hx)

noncomputable def positiveSlabWedgeConjugate {M : Type u} [TopologicalSpace M]
    (E : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ × ℝ))
    (c : ℝ) : M → M :=
  E.conjugateMap (e.conjugateMap (positiveWedgePush c))

noncomputable def negativeSlabWedgeConjugate {M : Type u} [TopologicalSpace M]
    (E : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ × ℝ))
    (c : ℝ) : M → M :=
  E.conjugateMap (e.conjugateMap (negativeWedgePush c))

def slabWedgeChartSupport {M : Type u} [TopologicalSpace M]
    (E : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ × ℝ))
    (c : ℝ) : Set M :=
  E.symm '' (e.symm '' slabWedgeSupport c)

def slabWedgeChartSet {M : Type u} [TopologicalSpace M]
    (E : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ × ℝ))
    (A : Set (ℝ × ℝ × ℝ)) : Set M :=
  E.symm '' (e.symm '' A)

open Classical in
theorem slab_wedge_conjugate_properties {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (E : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (hE : E ∈ (plGroupoid 3).maximalAtlas M)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ × ℝ))
    (he : IsPiecewiseAffineOn e e.source) (hei : IsPiecewiseAffineOn e.symm e.target)
    (hesrc : e.source ⊆ E.target) {c : ℝ} {A B : Set (ℝ × ℝ × ℝ)}
    (hsupport : slabWedgeSupport c ⊆ e.target)
    (hAfold : A ⊆ positiveSlabFold c ∩ wedgeSlabInterior c)
    (hBfold : B ⊆ negativeSlabFold c ∩ wedgeSlabInterior c)
    (hAtarget : A ⊆ e.target) (hBtarget : B ⊆ e.target) :
    IsCompact (slabWedgeChartSupport E e c) ∧
      IsPL 3 3 (positiveSlabWedgeConjugate E e c) ∧
      IsPL 3 3 (negativeSlabWedgeConjugate E e c) ∧
      Function.Injective (positiveSlabWedgeConjugate E e c) ∧
      Function.Injective (negativeSlabWedgeConjugate E e c) ∧
      EqOn (positiveSlabWedgeConjugate E e c) id (slabWedgeChartSupport E e c)ᶜ ∧
      EqOn (negativeSlabWedgeConjugate E e c) id (slabWedgeChartSupport E e c)ᶜ ∧
      MapsTo (positiveSlabWedgeConjugate E e c) (slabWedgeChartSupport E e c)
        (slabWedgeChartSupport E e c) ∧
      MapsTo (negativeSlabWedgeConjugate E e c) (slabWedgeChartSupport E e c)
        (slabWedgeChartSupport E e c) ∧
      Disjoint
        (positiveSlabWedgeConjugate E e c '' slabWedgeChartSet E e A)
        (negativeSlabWedgeConjugate E e c '' slabWedgeChartSet E e B) := by
  let C := slabWedgeSupport c
  let kp := e.conjugateMap (positiveWedgePush c)
  let kn := e.conjugateMap (negativeWedgePush c)
  let K := E.symm '' (e.symm '' C)
  let hp := E.conjugateMap kp
  let hn := E.conjugateMap kn
  have hCcompact : IsCompact C := isCompact_slabWedgeSupport c
  have hposFix : EqOn (positiveWedgePush c) id Cᶜ :=
    eqOn_positiveWedgePush_id_compl_support c
  have hnegFix : EqOn (negativeWedgePush c) id Cᶜ :=
    eqOn_negativeWedgePush_id_compl_support c
  have hposInj : Function.Injective (positiveWedgePush c) := by
    intro x y hxy
    exact (positiveWedgePushHomeomorph c).injective (by simpa using hxy)
  have hnegInj : Function.Injective (negativeWedgePush c) := by
    intro x y hxy
    exact (negativeWedgePushHomeomorph c).injective (by simpa using hxy)
  have hposC : MapsTo (positiveWedgePush c) C C :=
    mapsTo_of_injective_eqOn_compl hposInj hposFix
  have hnegC : MapsTo (negativeWedgePush c) C C :=
    mapsTo_of_injective_eqOn_compl hnegInj hnegFix
  have hposTarget : MapsTo (positiveWedgePush c) e.target e.target := by
    intro p hpTarget
    by_cases hpC : p ∈ C
    · exact hsupport (hposC hpC)
    · simpa only [hposFix hpC, id_eq] using hpTarget
  have hnegTarget : MapsTo (negativeWedgePush c) e.target e.target := by
    intro p hpTarget
    by_cases hpC : p ∈ C
    · exact hsupport (hnegC hpC)
    · simpa only [hnegFix hpC, id_eq] using hpTarget
  have hinnerSupport : e.symm '' C ⊆ E.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact hesrc (e.map_target (hsupport hp))
  have hinnerCompact : IsCompact (e.symm '' C) :=
    hCcompact.image_of_continuousOn (e.continuousOn_symm.mono hsupport)
  have hkpFix : EqOn kp id (e.symm '' C)ᶜ := e.conjugateMap_eqOn_compl hposFix
  have hknFix : EqOn kn id (e.symm '' C)ᶜ := e.conjugateMap_eqOn_compl hnegFix
  have hkpTarget : MapsTo kp E.target E.target := by
    intro p hpTarget
    by_cases hpC : p ∈ e.symm '' C
    · exact hinnerSupport (mapsTo_of_injective_eqOn_compl
        (e.injective_conjugateMap hposInj hposTarget) hkpFix hpC)
    · simpa only [hkpFix hpC, id_eq] using hpTarget
  have hknTarget : MapsTo kn E.target E.target := by
    intro p hpTarget
    by_cases hpC : p ∈ e.symm '' C
    · exact hinnerSupport (mapsTo_of_injective_eqOn_compl
        (e.injective_conjugateMap hnegInj hnegTarget) hknFix hpC)
    · simpa only [hknFix hpC, id_eq] using hpTarget
  have hkpPL : IsPiecewiseAffineOn kp univ :=
    isPiecewiseAffineOn_conjugateMap e he hei
      ((isPLHomeomorphOn_positiveWedgePush c).isPiecewiseAffineOn.mono e.open_target
        (subset_univ _)) hposTarget hCcompact hsupport hposFix
  have hknPL : IsPiecewiseAffineOn kn univ :=
    isPiecewiseAffineOn_conjugateMap e he hei
      ((isPLHomeomorphOn_negativeWedgePush c).isPiecewiseAffineOn.mono e.open_target
        (subset_univ _)) hnegTarget hCcompact hsupport hnegFix
  have hKcompact : IsCompact K :=
    hinnerCompact.image_of_continuousOn (E.continuousOn_symm.mono hinnerSupport)
  have hhpPL : IsPL 3 3 hp :=
    isPL_conjugateMap E hE hkpPL hkpTarget hinnerCompact hinnerSupport hkpFix
  have hhnPL : IsPL 3 3 hn :=
    isPL_conjugateMap E hE hknPL hknTarget hinnerCompact hinnerSupport hknFix
  have hhpInj : Function.Injective hp :=
    E.injective_conjugateMap (e.injective_conjugateMap hposInj hposTarget) hkpTarget
  have hhnInj : Function.Injective hn :=
    E.injective_conjugateMap (e.injective_conjugateMap hnegInj hnegTarget) hknTarget
  have hhpFix : EqOn hp id Kᶜ := E.conjugateMap_eqOn_compl hkpFix
  have hhnFix : EqOn hn id Kᶜ := E.conjugateMap_eqOn_compl hknFix
  have hposChart : e.symm '' A ⊆ E.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact hesrc (e.map_target (hAtarget hp))
  have hnegChart : e.symm '' B ⊆ E.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact hesrc (e.map_target (hBtarget hp))
  have hmodelDisj : Disjoint (positiveWedgePush c '' A) (negativeWedgePush c '' B) :=
    disjoint_positive_negative_wedge_push_on_slabInterior.mono
      (image_mono hAfold) (image_mono hBfold)
  have hinnerDisj : Disjoint
      (kp '' (e.symm '' A)) (kn '' (e.symm '' B)) :=
    e.disjoint_conjugateMap_images hposTarget hnegTarget hAtarget hBtarget hmodelDisj
  have houterDisj : Disjoint
      (hp '' (E.symm '' (e.symm '' A))) (hn '' (E.symm '' (e.symm '' B))) :=
    E.disjoint_conjugateMap_images hkpTarget hknTarget hposChart hnegChart hinnerDisj
  change IsCompact K ∧ IsPL 3 3 hp ∧ IsPL 3 3 hn ∧ Function.Injective hp ∧
    Function.Injective hn ∧ EqOn hp id Kᶜ ∧ EqOn hn id Kᶜ ∧ MapsTo hp K K ∧
    MapsTo hn K K ∧ Disjoint
      (hp '' (E.symm '' (e.symm '' A))) (hn '' (E.symm '' (e.symm '' B)))
  exact ⟨hKcompact, hhpPL, hhnPL, hhpInj, hhnInj, hhpFix, hhnFix,
    mapsTo_of_injective_eqOn_compl hhpInj hhpFix,
    mapsTo_of_injective_eqOn_compl hhnInj hhnFix, houterDisj⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end SlabWedgeConjugation

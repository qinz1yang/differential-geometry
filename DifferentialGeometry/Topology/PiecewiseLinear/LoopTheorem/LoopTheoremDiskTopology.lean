/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Connected.TwoSided
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsIsPLBallSupersetOfExteriorCompression
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryBranchCrosscut
public import DifferentialGeometry.Topology.PiecewiseLinear.Orientation
public import DifferentialGeometry.Topology.PiecewiseLinear.Polyhedron
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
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
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.PartitionOfUnity
public import Mathlib.Topology.NatEmbedding
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.Subpath

@[expose] public section

section ExtendedLoopTheoremStatementBody


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
def orientableLoopTheorem : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) (_ : Finite K.faces),
    IsCombinatorialManifoldWithBoundary 3 K → IsOrientable 3 K →
    ∀ (L : Geometry.SimplicialComplex ℝ E) (_ : Finite L.faces),
      IsCombinatorialManifold 2 L →
    ∀ hLK : L.space ⊆ K.space \ (boundaryComplex 3 K).space,
      IsTwoSided (((↑) : K.space → E) ⁻¹' L.space) →
    ∀ (x : L.space) (g : FundamentalGroup L.space x),
      g ≠ 1 →
      FundamentalGroup.map
        (⟨Set.inclusion (hLK.trans sdiff_subset), continuous_inclusion _⟩ :
          C(L.space, K.space)) x g = 1 →
      ∃ (Δ : Set E) (r : (Fin 3 → ℝ) → E),
        IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ ∧
        Δ ⊆ K.space \ (boundaryComplex 3 K).space ∧
        Δ ∩ L.space = r '' stdSimplexBoundary 2 ∧
        ∃ hb : r '' stdSimplexBoundary 2 ⊆ L.space,
          ¬ (⟨Set.inclusion hb, continuous_inclusion hb⟩ :
            C(r '' stdSimplexBoundary 2, L.space)).Nullhomotopic

end DifferentialGeometry.Topology.PiecewiseLinear

end ExtendedLoopTheoremStatementBody

section LoopTheoremDiskVocabularyBody


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

def IsLoopTheoremDisk (Kimg N' BdX Δ : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3),
    IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ ∧ Δ ⊆ interior N' \ Kimg ∧
    Δ ∩ BdX = r '' stdSimplexBoundary 2 ∧
    ∃ hb : r '' stdSimplexBoundary 2 ⊆ BdX,
      ¬ (⟨Set.inclusion hb, continuous_inclusion hb⟩ :
        C(r '' stdSimplexBoundary 2, BdX)).Nullhomotopic

def HasNoHandleLoopTheoremDisk (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (N' : Set (EuclideanSpace ℝ (Fin 3)))
    (Cpp : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3)))
    (X : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ v ∈ K.vertices, ∀ Δ : Set (EuclideanSpace ℝ (Fin 3)),
    IsLoopTheoremDisk (h '' K.space) N' (frontier X) Δ → ¬ Δ ⊆ Cpp v

end DifferentialGeometry.Topology.PiecewiseLinear

end LoopTheoremDiskVocabularyBody

section LoopTheoremDiskPrismBody


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem isPolyhedron_stdSimplexBoundary_two : IsPolyhedron (stdSimplexBoundary 2) := by
  have : Finite (simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)).faces :=
    (simplexBoundary_faces_finite _ _).to_subtype
  rw [← simplexBoundary_stdVertices_space 1]
  exact isPolyhedron_space _

theorem exists_prism_of_inter_frontier_eq (XK : Geometry.SimplicialComplex ℝ E3)
    [Finite XK.faces] (hX : IsCombinatorialManifoldWithBoundary 3 XK) {V : Set E3}
    (hV : IsOpen V) {Δ : Set E3} {r : (Fin 3 → ℝ) → E3}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ) (hΔV : Δ ⊆ V)
    (hΔB : Δ ∩ frontier XK.space = r '' stdSimplexBoundary 2) :
    ∃ (N : Set E3) (f : (Fin 3 → ℝ) × ℝ → E3),
      IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) N ∧ N ⊆ V ∧
      (∀ x ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3), f (x, 0) = r x) ∧
      frontier XK.space ∩ N = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1) ∧ Δ ⊆ N := by
  classical
  obtain ⟨L, hLfin, hL, hLeq⟩ :=
    hX.exists_isCombinatorialManifold_space_eq_frontier (n := 2) finrank_euclideanSpace_fin
  have : Finite L.faces := hLfin.to_subtype
  obtain ⟨y₀, hy₀⟩ := (isConnected_stdSimplexBoundary 0).nonempty
  have hbdΔ : r '' stdSimplexBoundary 2 ⊆ L.space := by
    rw [hLeq, ← hΔB]
    exact inter_subset_right
  have hp₀ : r y₀ ∈ L.space := hbdΔ ⟨y₀, hy₀, rfl⟩
  let S := restrict L (connectedComponentIn L.space (r y₀))
  have : Finite S.faces := (restrict_faces_finite L _).to_subtype
  have hSspace : S.space = connectedComponentIn L.space (r y₀) :=
    restrict_connectedComponentIn_space L (r y₀)
  have hS : IsCombinatorialManifold 2 S := hL.restrict_connectedComponentIn (r y₀)
  have hSc : IsConnected S.space := by
    rw [hSspace]
    exact isConnected_connectedComponentIn_iff.mpr hp₀
  have hconnB : IsPreconnected (r '' stdSimplexBoundary 2) :=
    (isConnected_stdSimplexBoundary 0).isPreconnected.image r
      (hr.isPiecewiseAffineOn.continuousOn.mono fun x hx => hx.1)
  have hBS : r '' stdSimplexBoundary 2 ⊆ S.space := by
    rw [hSspace]
    exact hconnB.subset_connectedComponentIn ⟨y₀, hy₀, rfl⟩ hbdΔ
  have hSL : S.space ⊆ L.space := by
    rw [hSspace]
    exact connectedComponentIn_subset _ _
  have hmeet : Δ ∩ S.space = r '' stdSimplexBoundary 2 := by
    apply Subset.antisymm
    · rintro y ⟨hyΔ, hyS⟩
      rw [← hΔB]
      refine ⟨hyΔ, ?_⟩
      rw [← hLeq]
      exact hSL hyS
    · intro y hy
      have hyΔ : y ∈ Δ ∩ frontier XK.space := by
        rw [hΔB]
        exact hy
      exact ⟨hyΔ.1, hBS hy⟩
  have hLcl : IsClosed L.space := (isPolyhedron_space L).isClosed
  have hrest : IsClosed (L.space \ S.space) := by
    let _ : LocallyConnectedSpace L.space := locallyConnectedSpace_space L
    have hc : IsClosed (connectedComponent (⟨r y₀, hp₀⟩ : L.space))ᶜ :=
      (isClopen_connectedComponent).isOpen.isClosed_compl
    have himg := hLcl.isClosedMap_subtype_val _ hc
    convert himg using 1
    rw [hSspace, connectedComponentIn_eq_image hp₀]
    ext y
    constructor
    · rintro ⟨hyL, hyS⟩
      exact ⟨⟨y, hyL⟩, fun hy => hyS ⟨⟨y, hyL⟩, hy, rfl⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z.2, ?_⟩
      rintro ⟨w, hw, hwz⟩
      exact hz (Subtype.ext hwz ▸ hw)
  have hU : IsOpen (V \ (L.space \ S.space)) := hV.sdiff hrest
  have hΔU : Δ ⊆ V \ (L.space \ S.space) := by
    intro y hy
    refine ⟨hΔV hy, fun hyL => hyL.2 ?_⟩
    have hyB : y ∈ Δ ∩ frontier XK.space := ⟨hy, hLeq ▸ hyL.1⟩
    rw [hΔB] at hyB
    exact hBS hyB
  obtain ⟨N, f, hf, hNU, hzero, hwall, hΔN⟩ :=
    IsCombinatorialManifold.exists_centered_prism_neighborhood_of_spanning_disk S hS hSc
      finrank_euclideanSpace_fin hr hmeet hU hΔU
  refine ⟨N, f, hf, fun y hy => (hNU hy).1, hzero, ?_, hΔN⟩
  rw [← hwall, ← hLeq]
  apply Subset.antisymm
  · rintro y ⟨hyL, hyN⟩
    by_contra hyS
    exact (hNU hyN).2 ⟨hyL, fun h => hyS ⟨h, hyN⟩⟩
  · rintro y ⟨hyS, hyN⟩
    exact ⟨hSL hyS, hyN⟩

theorem isPLHomeomorphOn_prism_level {N : Set E3} {f : (Fin 3 → ℝ) × ℝ → E3}
    (hf : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) N) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    IsPLHomeomorphOn (fun x => f (x, s)) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
      ((fun x => f (x, s)) '' Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) := by
  have hσ : IsPolyhedron (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) := (isHPolytope_stdSimplex (Fin 3)).isPolyhedron
  have hι : IsPiecewiseAffineOn (fun x : Fin 3 → ℝ => (x, s)) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) :=
    ((isPiecewiseAffineOn_id isOpen_univ).prod_mk
      (isPiecewiseAffineOn_of_affine (AffineMap.const ℝ (Fin 3 → ℝ) s)
        isOpen_univ)).mono_of_isPolyhedron hσ (subset_univ _)
  have hιinj : InjOn (fun x : Fin 3 → ℝ => (x, s)) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) :=
    fun x _ y _ h => (Prod.mk.inj h).1
  have hιpl := isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hσ hι hιinj.bijOn_image
  have hPpoly : IsPolyhedron ((fun x : Fin 3 → ℝ => (x, s)) '' Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) :=
    hσ.image_of_isPiecewiseAffineOn hι hιinj
  have hsub : (fun x : Fin 3 → ℝ => (x, s)) '' Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ⊆
      Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx, hs⟩
  have htr := hιpl.trans (hf.restrict hPpoly hsub)
  rw [image_image] at htr
  exact htr

theorem prism_level_inter_eq {N : Set E3} {f : (Fin 3 → ℝ) × ℝ → E3}
    (hf : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) N) {B : Set E3}
    (hwall : B ∩ N = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1)) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    (fun x => f (x, s)) '' Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ∩ B =
      (fun x => f (x, s)) '' stdSimplexBoundary 2 := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x, hx, rfl⟩, hxB⟩
    have hN : f (x, s) ∈ N := hf.bijOn.mapsTo ⟨hx, hs⟩
    have hmem : f (x, s) ∈ B ∩ N := ⟨hxB, hN⟩
    rw [hwall] at hmem
    obtain ⟨⟨x', t'⟩, ⟨hx', ht'⟩, heq⟩ := hmem
    have hpair := hf.bijOn.injOn ⟨hx'.1, ht'⟩ ⟨hx, hs⟩ heq
    obtain ⟨rfl, -⟩ := Prod.mk.inj hpair
    exact ⟨x', hx', rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    have hmem : f (x, s) ∈ B ∩ N := by
      rw [hwall]
      exact ⟨(x, s), ⟨hx, hs⟩, rfl⟩
    exact hmem.1

theorem not_nullhomotopic_prism_level {N : Set E3} {f : (Fin 3 → ℝ) × ℝ → E3}
    (hf : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) N) {B : Set E3}
    (hwall : B ∩ N = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1)) {Δ : Set E3}
    {r : (Fin 3 → ℝ) → E3} (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ)
    (hzero : ∀ x ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3), f (x, 0) = r x) (hb : r '' stdSimplexBoundary 2 ⊆ B)
    (hnull : ¬ (⟨Set.inclusion hb, continuous_inclusion hb⟩ :
      C(r '' stdSimplexBoundary 2, B)).Nullhomotopic)
    {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (hbs : (fun x => f (x, s)) '' stdSimplexBoundary 2 ⊆ B) :
    ¬ (⟨Set.inclusion hbs, continuous_inclusion hbs⟩ :
      C((fun x => f (x, s)) '' stdSimplexBoundary 2, B)).Nullhomotopic := by
  intro hns
  have hBdσ : stdSimplexBoundary 2 ⊆ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) := fun x hx => hx.1
  have hmemB : ∀ x ∈ stdSimplexBoundary 2, ∀ t ∈ Icc (-1 : ℝ) 1, f (x, t) ∈ B := by
    intro x hx t ht
    have hmem : f (x, t) ∈ B ∩ N := by
      rw [hwall]
      exact ⟨(x, t), ⟨hx, ht⟩, rfl⟩
    exact hmem.1
  have hfc : ContinuousOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) :=
    hf.isPiecewiseAffineOn.continuousOn
  have hτ : ∀ τ : unitInterval, (τ : ℝ) * s ∈ Icc (-1 : ℝ) 1 := by
    intro τ
    obtain ⟨h0, h1⟩ := τ.2
    obtain ⟨hs0, hs1⟩ := hs
    constructor <;> nlinarith
  have hHc : Continuous fun p : unitInterval × stdSimplexBoundary 2 =>
      f ((p.2 : Fin 3 → ℝ), (p.1 : ℝ) * s) :=
    hfc.comp_continuous ((continuous_subtype_val.comp continuous_snd).prodMk
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const))
      fun p => ⟨hBdσ p.2.2, hτ p.1⟩
  have hc0 : Continuous fun x : stdSimplexBoundary 2 => f ((x : Fin 3 → ℝ), (0 : ℝ)) :=
    hfc.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      fun x => ⟨hBdσ x.2, by norm_num⟩
  have hcs : Continuous fun x : stdSimplexBoundary 2 => f ((x : Fin 3 → ℝ), s) :=
    hfc.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      fun x => ⟨hBdσ x.2, hs⟩
  let φ₀ : C(stdSimplexBoundary 2, B) :=
    ⟨fun x => ⟨f (x, 0), hmemB x x.2 0 (by norm_num)⟩, hc0.subtype_mk _⟩
  let φs : C(stdSimplexBoundary 2, B) := ⟨fun x => ⟨f (x, s), hmemB x x.2 s hs⟩, hcs.subtype_mk _⟩
  let H : ContinuousMap.Homotopy φ₀ φs :=
    { toFun := fun p => ⟨f ((p.2 : Fin 3 → ℝ), (p.1 : ℝ) * s), hmemB _ p.2.2 _ (hτ p.1)⟩
      continuous_toFun := hHc.subtype_mk _
      map_zero_left := fun x => by
        apply Subtype.ext
        simp only [Set.Icc.coe_zero, zero_mul]
        rfl
      map_one_left := fun x => by
        apply Subtype.ext
        simp only [Set.Icc.coe_one, one_mul]
        rfl }
  let ks : C(stdSimplexBoundary 2, (fun x => f (x, s)) '' stdSimplexBoundary 2) :=
    ⟨fun x => ⟨f (x, s), ⟨x, x.2, rfl⟩⟩, hcs.subtype_mk _⟩
  obtain ⟨y, hy⟩ := hns.comp_left ks
  have hφ₀ : φ₀.Nullhomotopic := ⟨y, ContinuousMap.Homotopic.trans ⟨H⟩ hy⟩
  have hBd : IsPLHomeomorphOn r (stdSimplexBoundary 2) (r '' stdSimplexBoundary 2) :=
    hr.restrict isPolyhedron_stdSimplexBoundary_two hBdσ
  let kinv : C(r '' stdSimplexBoundary 2, stdSimplexBoundary 2) :=
    ⟨hBd.homeomorph.symm, hBd.homeomorph.symm.continuous⟩
  apply hnull
  convert hφ₀.comp_left kinv using 1
  refine ContinuousMap.ext fun z => Subtype.ext ?_
  change (z : E3) = f ((hBd.homeomorph.symm z : Fin 3 → ℝ), 0)
  rw [hzero _ (hBdσ (hBd.homeomorph.symm z).2)]
  have h := congrArg Subtype.val (hBd.homeomorph.apply_symm_apply z)
  exact h.symm

end DifferentialGeometry.Topology.PiecewiseLinear

end LoopTheoremDiskPrismBody

section LoopTheorem_InnermostDiskBody


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem injOn_of_doublePointPreimage_inter_subset {X Y : Type*} {f : X → Y}
    {P Q J : Set X} (hQP : Q ⊆ P) (hinter : doublePointPreimage f P ∩ Q ⊆ J)
    (hJ : InjOn f J) : InjOn f Q := by
  intro x hx y hy hxy
  by_contra hne
  have hxP : x ∈ P := hQP hx
  have hyP : y ∈ P := hQP hy
  have hxDouble : x ∈ doublePointPreimage f P :=
    ⟨hxP, x, hxP, y, hyP, hne, rfl, hxy.symm⟩
  have hyDouble : y ∈ doublePointPreimage f P :=
    ⟨hyP, y, hyP, x, hxP, Ne.symm hne, rfl, hxy⟩
  exact hne (hJ (hinter ⟨hxDouble, hx⟩) (hinter ⟨hyDouble, hy⟩) hxy)

theorem image_inter_doublePointSet_eq_empty_of_disjoint_doublePointPreimage
    {X Y : Type*} {f : X → Y} {P S : Set X} (hSP : S ⊆ P)
    (hdisjoint : Disjoint (doublePointPreimage f P) S) :
    f '' S ∩ doublePointSet f P = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro y ⟨⟨x, hxS, rfl⟩, hy⟩
  exact Set.disjoint_left.mp hdisjoint ⟨hSP hxS, hy⟩ hxS

theorem disjoint_doublePointPreimage_interior_of_inter_subset_frontier
    {X : Type*} [TopologicalSpace X] {Y : Type*} {f : X → Y} {P Q : Set X}
    (hinter : doublePointPreimage f P ∩ Q ⊆ frontier Q) :
    Disjoint (doublePointPreimage f P) (interior Q) := by
  apply Set.disjoint_left.mpr
  intro x hxDouble hxint
  have hxQ : x ∈ Q := interior_subset hxint
  exact (mem_interior_iff_notMem_frontier hxQ).mp hxint (hinter ⟨hxDouble, hxQ⟩)

theorem image_interior_inter_doublePointSet_eq_empty_of_inter_subset_frontier
    {X : Type*} [TopologicalSpace X] {Y : Type*} {f : X → Y} {P Q : Set X}
    (hQP : Q ⊆ P) (hinter : doublePointPreimage f P ∩ Q ⊆ frontier Q) :
    f '' interior Q ∩ doublePointSet f P = ∅ :=
  image_inter_doublePointSet_eq_empty_of_disjoint_doublePointPreimage
    (interior_subset.trans hQP)
    (disjoint_doublePointPreimage_interior_of_inter_subset_frontier hinter)

theorem image_inter_doublePointSet_eq_image_frontier_of_inter_eq_frontier
    {X : Type*} [TopologicalSpace X] {Y : Type*} {f : X → Y} {P Q : Set X}
    (hQP : Q ⊆ P) (hinter : doublePointPreimage f P ∩ Q = frontier Q) :
    f '' Q ∩ doublePointSet f P = f '' frontier Q := by
  apply Subset.antisymm
  · rintro y ⟨⟨x, hxQ, rfl⟩, hy⟩
    exact ⟨x, hinter.subset ⟨⟨hQP hxQ, hy⟩, hxQ⟩, rfl⟩
  · rintro y ⟨x, hx, rfl⟩
    obtain ⟨hxDouble, hxQ⟩ := hinter.symm.subset hx
    exact ⟨⟨x, hxQ, rfl⟩, hxDouble.2⟩

theorem isPLBall_subset_interior_of_frontier_subset_interior
    {Q P : Set (EuclideanSpace ℝ (Fin 2))} (hQ : IsPLBall 2 Q) (hP : IsPLBall 2 P)
    (hfrontier : frontier Q ⊆ interior P) : Q ⊆ interior P := by
  have hQclosure : closure (Schoenflies.inside (frontier Q)) = Q :=
    PlanarJordan.closure_inside_frontier_eq_of_isCompact hQ.isPolyhedron.isCompact
      (isJordanCurve_of_isPLSphere_one hQ.isPLSphere_frontier) hQ.interior_nonempty
  have hPclosure : closure (Schoenflies.inside (frontier P)) = P :=
    PlanarJordan.closure_inside_frontier_eq_of_isCompact hP.isPolyhedron.isCompact
      (isJordanCurve_of_isPLSphere_one hP.isPLSphere_frontier) hP.interior_nonempty
  have hfrontier' : frontier Q ⊆ closure (Schoenflies.inside (frontier P)) := by
    rw [← hP.interior_eq_inside_frontier]
    exact hfrontier.trans subset_closure
  have hinside : Schoenflies.inside (frontier Q) ⊆ Schoenflies.inside (frontier P) :=
    PlanarJordan.inside_subset_of_subset_closure_inside
      (Schoenflies.jordan_curve_theorem
        (isJordanCurve_of_isPLSphere_one hP.isPLSphere_frontier))
      (Schoenflies.jordan_curve_theorem
        (isJordanCurve_of_isPLSphere_one hQ.isPLSphere_frontier)) hfrontier'
  have hsub : Q ⊆ P := by
    rw [← hQclosure, ← hPclosure]
    exact closure_mono hinside
  intro x hxQ
  by_cases hxfrontier : x ∈ frontier Q
  · exact hfrontier hxfrontier
  · exact interior_mono hsub ((mem_interior_iff_notMem_frontier hxQ).mpr hxfrontier)

theorem exists_innermost_isPLBall_subset_interior
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsPLBall 2 P)
    {C : Set (Set (EuclideanSpace ℝ (Fin 2)))} (hC : C.Finite) (hne : C.Nonempty)
    (hsphere : ∀ J ∈ C, IsPLSphere 1 J) (hCsub : ∀ J ∈ C, J ⊆ interior P)
    (p : EuclideanSpace ℝ (Fin 2))
    (hinter : ∀ J ∈ C, ∀ T ∈ C, J ≠ T → J ∩ T ⊆ {p}) :
    ∃ J ∈ C, ∃ Q : Set (EuclideanSpace ℝ (Fin 2)),
      IsPLBall 2 Q ∧ Q ⊆ interior P ∧ frontier Q = J ∧ (⋃₀ C) ∩ Q = J ∧
        (⋃₀ C) ∩ interior Q = ∅ := by
  obtain ⟨J, hJC, Q, hQ, hfrontier, hQinter⟩ :=
    exists_innermost_isPLBall hC hne hsphere p hinter
  refine ⟨J, hJC, Q, hQ, ?_, hfrontier, hQinter, ?_⟩
  · apply isPLBall_subset_interior_of_frontier_subset_interior hQ hP
    rw [hfrontier]
    exact hCsub J hJC
  · apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hxC, hxint⟩
    have hxQ : x ∈ Q := interior_subset hxint
    have hxJ : x ∈ frontier Q := hfrontier.symm.subset (hQinter.subset ⟨hxC, hxQ⟩)
    exact (mem_interior_iff_notMem_frontier hxQ).mp hxint hxJ

theorem exists_innermost_isPLBall_subset_interior_of_pairwiseDisjoint
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsPLBall 2 P)
    {C : Set (Set (EuclideanSpace ℝ (Fin 2)))} (hC : C.Finite) (hne : C.Nonempty)
    (hsphere : ∀ J ∈ C, IsPLSphere 1 J) (hCsub : ∀ J ∈ C, J ⊆ interior P)
    (hdisjoint : C.PairwiseDisjoint id) :
    ∃ J ∈ C, ∃ Q : Set (EuclideanSpace ℝ (Fin 2)),
      IsPLBall 2 Q ∧ Q ⊆ interior P ∧ frontier Q = J ∧ (⋃₀ C) ∩ Q = J ∧
        (⋃₀ C) ∩ interior Q = ∅ := by
  apply exists_innermost_isPLBall_subset_interior hP hC hne hsphere hCsub 0
  intro J hJ T hT hJT
  exact (hdisjoint hJ hT hJT).le_bot.trans (empty_subset _)

namespace SingularTwoCell

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem restrict_isNonsingular_of_doublePointPreimage_inter_subset
    (D : SingularTwoCell M) {Q J : Set (EuclideanSpace ℝ (Fin 2))}
    (hQ : IsPLBall 2 Q) (hQsub : Q ⊆ D.domain)
    (hinter : doublePointPreimage D D.domain ∩ Q ⊆ J) (hJ : InjOn D J) :
    (D.restrict hQ hQsub).IsNonsingular :=
  (D.restrict_isNonsingular_iff hQ hQsub).mpr
    (injOn_of_doublePointPreimage_inter_subset hQsub hinter hJ)

theorem image_interior_inter_doublePointSet_eq_empty
    (D : SingularTwoCell M) {Q : Set (EuclideanSpace ℝ (Fin 2))} (hQsub : Q ⊆ D.domain)
    (hinter : doublePointPreimage D D.domain ∩ Q ⊆ frontier Q) :
    D '' interior Q ∩ doublePointSet D D.domain = ∅ :=
  image_interior_inter_doublePointSet_eq_empty_of_inter_subset_frontier hQsub hinter

theorem image_inter_doublePointSet_eq_image_frontier
    (D : SingularTwoCell M) {Q : Set (EuclideanSpace ℝ (Fin 2))} (hQsub : Q ⊆ D.domain)
    (hinter : doublePointPreimage D D.domain ∩ Q = frontier Q) :
    D '' Q ∩ doublePointSet D D.domain = D '' frontier Q :=
  image_inter_doublePointSet_eq_image_frontier_of_inter_eq_frontier hQsub hinter

end SingularTwoCell

namespace NormalSingularCellData

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

theorem exists_innermost_cleanDisk_of_exists_not_boundaryBranch
    [T2Space M] (hD : NormalSingularCellData D BdM B)
    (hclosed : ∃ c : hD.singularSet.Branch,
      ¬hD.singularSet.IsBoundaryBranch c) :
    ∃ c : hD.singularSet.Branch,
    ∃ J Q : Set (EuclideanSpace ℝ (Fin 2)),
      ¬hD.singularSet.IsBoundaryBranch c ∧ IsPLSphere 1 J ∧
        IsPLBall 2 Q ∧ Q ⊆ interior D.domain ∧ frontier Q = J ∧
          doublePointPreimage D D.domain ∩ Q = J ∧
            D '' interior Q ∩ doublePointSet D D.domain = ∅ ∧
              D '' Q ∩ doublePointSet D D.domain = D '' J ∧
                (hD.branchPreimage c = J ∨
                  ∃ T : Set (EuclideanSpace ℝ (Fin 2)),
                    IsPLSphere 1 T ∧ Disjoint J T ∧
                      hD.branchPreimage c = J ∪ T ∧ InjOn D Q) := by
  obtain ⟨c, J, Q, hc, hJ, hQ, hQsub, hfrontier, hfull, hsplit⟩ :=
    hD.exists_innermost_isPLBall_doublePointPreimage_decomposition_with_coordinate
      hclosed
  have hQdomain : Q ⊆ D.domain := hQsub.trans interior_subset
  have hinterFrontier : doublePointPreimage D D.domain ∩ Q = frontier Q := by
    rw [hfull, hfrontier]
  refine ⟨c, J, Q, hc, hJ, hQ, hQsub, hfrontier, hfull,
    D.image_interior_inter_doublePointSet_eq_empty hQdomain hinterFrontier.subset,
    (D.image_inter_doublePointSet_eq_image_frontier hQdomain hinterFrontier).trans
      (congrArg (fun S => D '' S) hfrontier), ?_⟩
  rcases hsplit with hsingle | ⟨T, hT, hdisjoint, hcover, hJcoordinate, -⟩
  · exact Or.inl hsingle
  · have hJsub : J ⊆ hD.branchPreimage c := by
      rw [hcover]
      exact subset_union_left
    exact Or.inr ⟨T, hT, hdisjoint, hcover,
      hD.injOn_of_doublePointPreimage_inter_eq_of_branchCoordinate hJsub hQdomain
        hfull hJcoordinate⟩

end NormalSingularCellData

end DifferentialGeometry.Topology.PiecewiseLinear

end LoopTheorem_InnermostDiskBody


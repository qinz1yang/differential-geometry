module

public import DifferentialGeometry.Topology.Compactness.Tube
public import DifferentialGeometry.Topology.PiecewiseLinear.BallReplacement
public import DifferentialGeometry.Topology.PiecewiseLinear.DiskBoundaryCollar
public import DifferentialGeometry.Topology.PiecewiseLinear.SphericalDiskPair
public import DifferentialGeometry.Topology.PiecewiseLinear.AnnulusTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleFourPoints
public import DifferentialGeometry.Topology.PiecewiseLinear.CrossingNeighborhoodQuadrants
public import DifferentialGeometry.Topology.PiecewiseLinear.CrossingRibbonAnnuli
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalCancellation
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalCollarEnlargement
public import DifferentialGeometry.Topology.PiecewiseLinear.EssentialPolygonProductCoordinates
public import DifferentialGeometry.Topology.PiecewiseLinear.LateralAnnulusLevels
public import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorph
public import DifferentialGeometry.Topology.PiecewiseLinear.BallFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.PLDiskTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.PolygonalSchoenflies
public import DifferentialGeometry.Topology.PiecewiseLinear.RectangleArcPair
public import DifferentialGeometry.Topology.PiecewiseLinear.SeamCorrectionComposition
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Data.Nat.Nth
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.PartitionOfUnity
public import Mathlib.Topology.NatEmbedding
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.Subpath

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section
open Set

private theorem horizontal_spoke (a : Bool) {p : ℝ × ℝ} :
    p ∈ segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf (if a then 0 else 2)) ↔
      p.1 ∈ (if a then Icc (0 : ℝ) 1 else Icc (-1 : ℝ) 0) ∧ p.2 = 0 := by
  cases a
  · simp only [Bool.false_eq_true, ↓reduceIte, mem_segment_zero_prod_iff]
    constructor
    · rintro ⟨t, ht₀, ht₁, hx, hy⟩
      norm_num [fourSpokeModelLeaf] at hx hy
      exact ⟨⟨by linarith, by linarith⟩, hy⟩
    · rintro ⟨⟨hx₀, hx₁⟩, hy⟩
      exact ⟨-p.1, by linarith, by linarith, by simp [fourSpokeModelLeaf],
        by simpa [fourSpokeModelLeaf] using hy⟩
  · simp only [↓reduceIte, mem_segment_zero_prod_iff]
    constructor
    · rintro ⟨t, ht₀, ht₁, hx, hy⟩
      norm_num [fourSpokeModelLeaf] at hx hy
      exact ⟨⟨by linarith, by linarith⟩, hy⟩
    · rintro ⟨⟨hx₀, hx₁⟩, hy⟩
      exact ⟨p.1, hx₀, hx₁, by simp [fourSpokeModelLeaf],
        by simpa [fourSpokeModelLeaf] using hy⟩

private theorem vertical_spoke (b : Bool) {p : ℝ × ℝ} :
    p ∈ segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf (if b then 1 else 3)) ↔
      p.1 = 0 ∧ p.2 ∈ (if b then Icc (0 : ℝ) 1 else Icc (-1 : ℝ) 0) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, mem_segment_zero_prod_iff]
    constructor
    · rintro ⟨t, ht₀, ht₁, hx, hy⟩
      norm_num [fourSpokeModelLeaf] at hx hy
      exact ⟨hx, by constructor <;> linarith⟩
    · rintro ⟨hx, hy₀, hy₁⟩
      exact ⟨-p.2, by linarith, by linarith,
        by simpa [fourSpokeModelLeaf] using hx, by simp [fourSpokeModelLeaf]⟩
  · simp only [↓reduceIte, mem_segment_zero_prod_iff]
    constructor
    · rintro ⟨t, ht₀, ht₁, hx, hy⟩
      norm_num [fourSpokeModelLeaf] at hx hy
      exact ⟨hx, by constructor <;> linarith⟩
    · rintro ⟨hx, hy₀, hy₁⟩
      exact ⟨p.2, hy₀, hy₁,
        by simpa [fourSpokeModelLeaf] using hx, by simp [fourSpokeModelLeaf]⟩

private theorem quadrant_inter_horizontal (a b : Bool) :
    crossingQuadrant a b ∩
      (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf 0) ∪
        segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf 2)) =
      segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf (if a then 0 else 2)) := by
  ext p
  change (p ∈ crossingQuadrant a b ∧
    (p ∈ segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf (if true then 0 else 2)) ∨
      p ∈ segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf (if false then 0 else 2)))) ↔ _
  rw [horizontal_spoke, horizontal_spoke, horizontal_spoke]
  cases a <;> cases b <;>
    simp only [crossingQuadrant, Bool.false_eq_true, ↓reduceIte, mem_prod, mem_Icc] <;>
    constructor <;> intro h
  all_goals aesop

private theorem quadrant_inter_vertical (a b : Bool) :
    crossingQuadrant a b ∩
      (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf 1) ∪
        segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf 3)) =
      segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf (if b then 1 else 3)) := by
  ext p
  change (p ∈ crossingQuadrant a b ∧
    (p ∈ segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf (if true then 1 else 3)) ∨
      p ∈ segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf (if false then 1 else 3)))) ↔ _
  rw [vertical_spoke, vertical_spoke, vertical_spoke]
  cases a <;> cases b <;>
    simp only [crossingQuadrant, Bool.false_eq_true, ↓reduceIte, mem_prod, mem_Icc] <;>
    constructor <;> intro h
  all_goals aesop

theorem IsCylindricalDiagram.filling_face_ribbon_contacts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (ℝ × ℝ) × ℝ → E} {C R A B F D : Set E}
    (hf : IsCylindricalDiagram f spliceSquare C)
    (hends : ∀ x ∈ spliceSquare, f (x, 0) = f (x, 1))
    (hfirst : f '' (markedRibbon 0 ∪ markedRibbon 2) = C ∩ A)
    (hsecond : f '' (markedRibbon 1 ∪ markedRibbon 3) = C ∩ B)
    {a b : Bool}
    (hquadrant : f '' (crossingQuadrant a b ×ˢ Icc (0 : ℝ) 1) = C ∩ R)
    (hF : A ∩ R = F) (hD : B ∩ R = D) :
    C ∩ F = f '' markedRibbon (if a then 0 else 2) ∧
      C ∩ D = f '' markedRibbon (if b then 1 else 3) := by
  have hleft : C ∩ F = (C ∩ R) ∩ (C ∩ A) := by
    rw [← hF]
    ext x
    simp only [mem_inter_iff]
    tauto
  have hright : C ∩ D = (C ∩ R) ∩ (C ∩ B) := by
    rw [← hD]
    ext x
    simp only [mem_inter_iff]
    tauto
  rw [hleft, hright, ← hquadrant, ← hfirst, ← hsecond]
  simp only [markedRibbon, ← union_prod]
  constructor
  · rw [hf.inter_images_base_regions hends
      (crossing_quadrant_subset_square a b)
      (union_subset (segment_zero_fourSpokeModelLeaf_subset 0)
        (segment_zero_fourSpokeModelLeaf_subset 2)), quadrant_inter_horizontal]
  · rw [hf.inter_images_base_regions hends
      (crossing_quadrant_subset_square a b)
      (union_subset (segment_zero_fourSpokeModelLeaf_subset 1)
        (segment_zero_fourSpokeModelLeaf_subset 3)), quadrant_inter_vertical]
end

section
open Set

theorem IsCylindricalDiagram.exists_signed_crossing_ribbon_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : (ℝ × ℝ) × ℝ → E} {C : Set E} (hf : IsCylindricalDiagram f spliceSquare C)
    (hends : ∀ x ∈ spliceSquare, f (x, 0) = f (x, 1))
    (i j : Fin 4) (hij : i ≠ j) :
    ∃ ρ : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn ρ (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1)
        (f '' markedRibbon j ∪ f '' markedRibbon i) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
        ρ (stdTriangleLoop s, t) = f (t • fourSpokeModelLeaf i, s)) ∧
      (∀ t ∈ Icc (-1 : ℝ) 0, ∀ s ∈ Icc (0 : ℝ) 1,
        ρ (stdTriangleLoop s, t) = f ((-t) • fourSpokeModelLeaf j, s)) ∧
      (∀ Q ⊆ Icc (0 : ℝ) 1, ρ '' (stdSimplexBoundary 2 ×ˢ Q) =
        f '' (((fun t : ℝ => t • fourSpokeModelLeaf i) '' Q) ×ˢ Icc (0 : ℝ) 1)) ∧
      ∀ Q ⊆ Icc (-1 : ℝ) 0, ρ '' (stdSimplexBoundary 2 ×ˢ Q) =
        f '' (((fun t : ℝ => (-t) • fourSpokeModelLeaf j) '' Q) ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨τ, hτ, hτf, hτcore, hτzero, -, -⟩ :=
    hf.exists_crossing_ribbon_annulus_charts hends
  have hS := isPolyhedron_stdSimplexBoundary_two
  have hn : IsPLHomeomorphOn (fun t : ℝ => -t) (Icc (-1 : ℝ) 0) (Icc (0 : ℝ) 1) := by
    simpa only [neg_one_mul, add_zero] using
      isPLHomeomorphOn_mul_add_Icc_of_neg (m := (-1 : ℝ)) (c := 0)
        (a := -1) (b := 0) (a' := 0) (b' := 1) (by norm_num) (by norm_num) (by norm_num)
  have hleft := (hS.isPLHomeomorphOn_id.prodMap hn).trans (hτ j)
  have hinter : f '' markedRibbon j ∩ f '' markedRibbon i =
      f '' markedAxis := by
    rw [markedRibbon, markedRibbon,
      hf.inter_images_base_regions hends (segment_zero_fourSpokeModelLeaf_subset j)
        (segment_zero_fourSpokeModelLeaf_subset i), segment_zero_fourSpokeModelLeaf_inter hij.symm]
    rfl
  have hagree : EqOn (τ j ∘ Prod.map id (fun t : ℝ => -t)) (τ i)
      ((stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 0) ∩
        (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) := by
    rintro ⟨z, t⟩ ht
    have ht0 : t = 0 := le_antisymm ht.1.2.2 ht.2.2.1
    subst t
    simpa using hτcore j i z ht.1.1
  have hsurj : SurjOn (τ j ∘ Prod.map id (fun t : ℝ => -t))
      ((stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 0) ∩
        (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
      (f '' markedRibbon j ∩ f '' markedRibbon i) := by
    intro y hy
    obtain ⟨⟨z, t⟩, ⟨hz, ht⟩, heq⟩ := (hτzero j).symm.subset (hinter.subset hy)
    have ht0 : t = 0 := ht
    subst t
    exact ⟨(z, 0), ⟨⟨hz, by norm_num⟩, ⟨hz, by norm_num⟩⟩, by simpa using heq⟩
  obtain ⟨ρ, hρ, hρneg, hρpos⟩ := exists_isPLHomeomorphOn_union
    (hS.prod isHPolytope_Icc.isPolyhedron) (hS.prod isHPolytope_Icc.isPolyhedron)
    hleft (hτ i) hagree hsurj
  have hunion : (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 0) ∪
      (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) =
      stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1 := by
    rw [← prod_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  rw [hunion] at hρ
  have hp (t) (ht : t ∈ Icc (0 : ℝ) 1) (s) (hs : s ∈ Icc (0 : ℝ) 1) :
      ρ (stdTriangleLoop s, t) = f (t • fourSpokeModelLeaf i, s) :=
    (hρpos ⟨stdTriangleLoop_image.subset (mem_image_of_mem stdTriangleLoop hs), ht⟩).trans
      (hτf i t ht s hs)
  have hm (t) (ht : t ∈ Icc (-1 : ℝ) 0) (s) (hs : s ∈ Icc (0 : ℝ) 1) :
      ρ (stdTriangleLoop s, t) = f ((-t) • fourSpokeModelLeaf j, s) :=
    (hρneg ⟨stdTriangleLoop_image.subset (mem_image_of_mem stdTriangleLoop hs), ht⟩).trans
      (hτf j (-t) (hn.bijOn.mapsTo ht) s hs)
  have hlevels {V : Set ℝ} {γ : ℝ → ℝ × ℝ}
      (hγ : ∀ t ∈ V, ∀ s ∈ Icc (0 : ℝ) 1, ρ (stdTriangleLoop s, t) = f (γ t, s)) :
      ρ '' (stdSimplexBoundary 2 ×ˢ V) = f '' ((γ '' V) ×ˢ Icc (0 : ℝ) 1) := by
    apply Subset.antisymm
    · rintro y ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      obtain ⟨s, hs, rfl⟩ := stdTriangleLoop_image.symm.subset hz
      exact ⟨(γ t, s), ⟨mem_image_of_mem γ ht, hs⟩, (hγ t ht s hs).symm⟩
    · rintro y ⟨⟨p, s⟩, ⟨⟨t, ht, rfl⟩, hs⟩, rfl⟩
      exact ⟨(stdTriangleLoop s, t),
        ⟨stdTriangleLoop_image.subset (mem_image_of_mem stdTriangleLoop hs), ht⟩, hγ t ht s hs⟩
  exact ⟨ρ, hρ, hp, hm, fun Q hQ => hlevels (fun t ht => hp t (hQ ht)),
    fun Q hQ => hlevels (fun t ht => hm t (hQ ht))⟩
end

section
open Set

theorem IsCylindricalDiagram.exists_signed_ribbon_chart_matching_cylindrical_core
    {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : (ℝ × ℝ) × ℝ → E} {C : Set E} (hf : IsCylindricalDiagram f spliceSquare C)
    (hends : ∀ p ∈ spliceSquare, f (p, 0) = f (p, 1))
    (i j : Fin 4) (hij : i ≠ j)
    {g : A × ℝ → E} {P B : Set A} {R : Set E} (hg : IsCylindricalDiagram g P R)
    (hgends : ∀ p ∈ P, g (p, 0) = g (p, 1)) {γ : ℝ → A}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) B) (hBP : B ⊆ P)
    (haxis : f '' markedAxis = g '' ({γ 0} ×ˢ Icc (0 : ℝ) 1)) :
    ∃ (ρ : (Fin 3 → ℝ) × ℝ → E) (ν : (Fin 3 → ℝ) → (Fin 3 → ℝ)),
      IsPLHomeomorphOn ρ (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1)
        (f '' markedRibbon j ∪ f '' markedRibbon i) ∧
      IsPLHomeomorphOn ν (stdSimplexBoundary 2) (stdSimplexBoundary 2) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ρ (stdTriangleLoop s, 0) = g (γ 0, s)) ∧
      (∀ s, ∀ q ∈ Icc (0 : ℝ) 1,
        ν (stdTriangleLoop s) = stdTriangleLoop q →
        ∀ t ∈ Icc (0 : ℝ) 1, ρ (stdTriangleLoop s, t) =
          f (t • fourSpokeModelLeaf i, q)) ∧
      (∀ s, ∀ q ∈ Icc (0 : ℝ) 1,
        ν (stdTriangleLoop s) = stdTriangleLoop q →
        ∀ t ∈ Icc (-1 : ℝ) 0, ρ (stdTriangleLoop s, t) =
          f ((-t) • fourSpokeModelLeaf j, q)) ∧
      (∀ Q ⊆ Icc (0 : ℝ) 1, ρ '' (stdSimplexBoundary 2 ×ˢ Q) =
        f '' (((fun t : ℝ => t • fourSpokeModelLeaf i) '' Q) ×ˢ Icc (0 : ℝ) 1)) ∧
      ∀ Q ⊆ Icc (-1 : ℝ) 0, ρ '' (stdSimplexBoundary 2 ×ˢ Q) =
        f '' (((fun t : ℝ => (-t) • fourSpokeModelLeaf j) '' Q) ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨τ, hτ, hτpos, hτneg, hτposImage, hτnegImage⟩ :=
    hf.exists_signed_crossing_ribbon_chart hends i j hij
  obtain ⟨ψ, hψ, hψg, hψlevels⟩ :=
    hg.exists_annulus_chart_of_base_arc_with_levels hgends hγ hBP
  have hS := isPolyhedron_stdSimplexBoundary_two
  have hσ : IsPLHomeomorphOn (fun z => ψ (z, 0)) (stdSimplexBoundary 2)
      (f '' markedAxis) := by
    have h := (hS.isPLHomeomorphOn_prod_const (0 : ℝ)).trans
      (hψ.restrict (hS.prod (isHPolytope_singleton (0 : ℝ)).isPolyhedron)
        (prod_mono_right (by norm_num : ({0} : Set ℝ) ⊆ Icc 0 1)))
    rw [hψlevels {0} (by norm_num), image_singleton, ← haxis] at h
    exact h
  let r : (Fin 3 → ℝ) → E := fun z => τ (z, 0)
  have hr : IsPLHomeomorphOn r (stdSimplexBoundary 2) (f '' markedAxis) := by
    have h := (hS.isPLHomeomorphOn_prod_const (0 : ℝ)).trans
      (hτ.restrict (hS.prod (isHPolytope_singleton (0 : ℝ)).isPolyhedron)
        (prod_mono_right (by norm_num : ({0} : Set ℝ) ⊆ Icc (-1) 1)))
    have hzero := hτposImage {0} (by norm_num)
    simp only [image_singleton, zero_smul] at hzero
    rw [hzero] at h
    exact h
  let ν := Function.invFunOn r (stdSimplexBoundary 2) ∘ fun z => ψ (z, 0)
  have hν : IsPLHomeomorphOn ν (stdSimplexBoundary 2) (stdSimplexBoundary 2) :=
    hσ.trans hr.symm
  let ρ := τ ∘ Prod.map ν id
  have hρ := (hν.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans hτ
  have hlevel (Q : Set ℝ) : ρ '' (stdSimplexBoundary 2 ×ˢ Q) =
      τ '' (stdSimplexBoundary 2 ×ˢ Q) := by
    rw [show ρ = τ ∘ Prod.map ν id from rfl, image_comp, prodMap_image_prod,
      hν.image_eq, image_id]
  refine ⟨ρ, ν, hρ, hν, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hz := stdTriangleLoop_image.subset (mem_image_of_mem stdTriangleLoop hs)
    exact (hr.bijOn.invOn_invFunOn.2 (hσ.bijOn.mapsTo hz)).trans
      (hψg 0 (by norm_num) s hs)
  · intro s q hq heq t ht
    change τ (ν (stdTriangleLoop s), t) = _
    rw [heq]
    exact hτpos t ht q hq
  · intro s q hq heq t ht
    change τ (ν (stdTriangleLoop s), t) = _
    rw [heq]
    exact hτneg t ht q hq
  · intro Q hQ
    exact (hlevel Q).trans (hτposImage Q hQ)
  · intro Q hQ
    exact (hlevel Q).trans (hτnegImage Q hQ)
end

section
open Set

theorem IsCylindricalDiagram.exists_filling_corner_chart_matching_core
    {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : (ℝ × ℝ) × ℝ → E} {C R X Y F D : Set E}
    (hf : IsCylindricalDiagram f spliceSquare C)
    (hends : ∀ p ∈ spliceSquare, f (p, 0) = f (p, 1))
    (hfirst : f '' (markedRibbon 0 ∪ markedRibbon 2) = C ∩ X)
    (hsecond : f '' (markedRibbon 1 ∪ markedRibbon 3) = C ∩ Y)
    {a b : Bool}
    (hquadrant : f '' (crossingQuadrant a b ×ˢ Icc (0 : ℝ) 1) = C ∩ R)
    (hF : X ∩ R = F) (hD : Y ∩ R = D)
    {g : A × ℝ → E} {P B : Set A} {S : Set E} (hg : IsCylindricalDiagram g P S)
    (hgends : ∀ p ∈ P, g (p, 0) = g (p, 1)) {γ : ℝ → A}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) B) (hBP : B ⊆ P)
    (haxis : f '' markedAxis = g '' ({γ 0} ×ˢ Icc (0 : ℝ) 1)) :
    ∃ (ρ : (Fin 3 → ℝ) × ℝ → E) (ν : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (W : Set E),
      IsPLHomeomorphOn ρ (stdSimplexBoundary 2 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) W ∧
      IsPLHomeomorphOn ν (stdSimplexBoundary 2) (stdSimplexBoundary 2) ∧ W ⊆ F ∪ D ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ρ (stdTriangleLoop s, 0) = g (γ 0, s)) ∧
      ρ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) (1 / 2)) ⊆ F ∧
      ρ '' (stdSimplexBoundary 2 ×ˢ Icc (-(1 / 2) : ℝ) 0) ⊆ D ∧
      (∀ s, ∀ q ∈ Icc (0 : ℝ) 1, ν (stdTriangleLoop s) = stdTriangleLoop q →
        ∀ t ∈ Icc (0 : ℝ) (1 / 2), ρ (stdTriangleLoop s, t) =
          f (t • fourSpokeModelLeaf (if a then 0 else 2), q)) ∧
      (∀ s, ∀ q ∈ Icc (0 : ℝ) 1, ν (stdTriangleLoop s) = stdTriangleLoop q →
        ∀ t ∈ Icc (-(1 / 2) : ℝ) 0, ρ (stdTriangleLoop s, t) =
          f ((-t) • fourSpokeModelLeaf (if b then 1 else 3), q)) ∧
      (∀ Q ⊆ Icc (0 : ℝ) (1 / 2), ρ '' (stdSimplexBoundary 2 ×ˢ Q) =
        f '' (((fun t : ℝ => t • fourSpokeModelLeaf (if a then 0 else 2)) '' Q) ×ˢ
          Icc (0 : ℝ) 1)) ∧
      ∀ Q ⊆ Icc (-(1 / 2) : ℝ) 0, ρ '' (stdSimplexBoundary 2 ×ˢ Q) =
        f '' (((fun t : ℝ => (-t) • fourSpokeModelLeaf (if b then 1 else 3)) '' Q) ×ˢ
          Icc (0 : ℝ) 1) := by
  let i : Fin 4 := if a then 0 else 2
  let j : Fin 4 := if b then 1 else 3
  have hij : i ≠ j := by cases a <;> cases b <;> decide
  obtain ⟨ρ, ν, hρ, hν, hcore, hpos, hneg, hposImage, hnegImage⟩ :=
    hf.exists_signed_ribbon_chart_matching_cylindrical_core hends i j hij hg hgends
      hγ hBP haxis
  obtain ⟨hFi, hDj⟩ := hf.filling_face_ribbon_contacts hends hfirst hsecond hquadrant hF hD
  have hiF : f '' markedRibbon i ⊆ F := hFi.symm.subset.trans inter_subset_right
  have hjD : f '' markedRibbon j ⊆ D := hDj.symm.subset.trans inter_subset_right
  have hp : Icc (0 : ℝ) (1 / 2) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc le_rfl (by norm_num)
  have hn : Icc (-(1 / 2) : ℝ) 0 ⊆ Icc (-1 : ℝ) 0 :=
    Icc_subset_Icc (by norm_num) le_rfl
  have hsmall : stdSimplexBoundary 2 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) ⊆
      stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono_right (Icc_subset_Icc (by norm_num) (by norm_num))
  have hρsmall := hρ.restrict
    (isPolyhedron_stdSimplexBoundary_two.prod isHPolytope_Icc.isPolyhedron) hsmall
  have hspoke (k : Fin 4) : (fun t : ℝ => t • fourSpokeModelLeaf k) '' Icc 0 1 =
      segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf k) := by
    simpa using (segment_eq_image ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf k)).symm
  have hnegSpoke : (fun t : ℝ => (-t) • fourSpokeModelLeaf j) '' Icc (-1 : ℝ) 0 =
      segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf j) := by
    have heq : (fun t : ℝ => -t) '' Icc (-1 : ℝ) 0 = Icc (0 : ℝ) 1 := by
      simp
    rw [show (fun t : ℝ => (-t) • fourSpokeModelLeaf j) =
      (fun t : ℝ => t • fourSpokeModelLeaf j) ∘ (fun t => -t) from rfl,
      image_comp, heq, hspoke]
  have hposAll : ρ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ F := by
    rw [hposImage _ Subset.rfl, hspoke]
    exact hiF
  have hnegAll : ρ '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 0) ⊆ D := by
    rw [hnegImage _ Subset.rfl, hnegSpoke]
    exact hjD
  refine ⟨ρ, ν, _, hρsmall, hν, ?_, hcore,
    (image_mono (prod_mono_right hp)).trans hposAll,
    (image_mono (prod_mono_right hn)).trans hnegAll,
    (fun s q hq heq t ht => hpos s q hq heq t (hp ht)),
    (fun s q hq heq t ht => hneg s q hq heq t (hn ht)),
    (fun Q hQ => hposImage Q (hQ.trans hp)), fun Q hQ => hnegImage Q (hQ.trans hn)⟩
  exact ((image_mono hsmall).trans hρ.image_eq.subset).trans
    (union_subset (hjD.trans subset_union_right) (hiF.trans subset_union_left))
end

section
open Set Topology

theorem IsPLHomeomorphOn.exists_annulus_map_matching_short_core_charts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A W₀ W₁ : Set E} {φ ρ₀ ρ₁ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A)
    {d : ℝ} (hd : 0 < d)
    (hρ₀ : IsPLHomeomorphOn ρ₀ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) d) W₀)
    (hρ₁ : IsPLHomeomorphOn ρ₁ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) d) W₁)
    (hzero₀ : ∀ x ∈ stdSimplexBoundary 2, ρ₀ (x, 0) = φ (x, 0))
    (hzero₁ : ∀ x ∈ stdSimplexBoundary 2, ρ₁ (x, 0) = φ (x, 0))
    (hW₀A : W₀ ⊆ A) (hW₁A : W₁ ⊆ A) :
    ∃ (e : ℝ) (F : E → E), 0 < e ∧ e ≤ d ∧ IsPLHomeomorphOn F A A ∧
      EqOn F id (φ '' (stdSimplexBoundary 2 ×ˢ {0})) ∧
      F '' (φ '' (stdSimplexBoundary 2 ×ˢ {1})) = φ '' (stdSimplexBoundary 2 ×ˢ {1}) ∧
      ∀ x ∈ stdSimplexBoundary 2, ∀ t ∈ Icc (0 : ℝ) e, F (ρ₀ (x, t)) = ρ₁ (x, t) := by
  let S := stdSimplexBoundary 2
  let J₀ := φ '' (S ×ˢ {(0 : ℝ)})
  let J₁ := φ '' (S ×ˢ {(1 : ℝ)})
  have hS : IsPolyhedron S := by
    simpa only [simplexBoundary_stdVertices_space] using
      (isPLSphere_simplexBoundary_std 1).isPolyhedron
  have hsub (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : S ×ˢ {t} ⊆ S ×ˢ Icc (0 : ℝ) 1 :=
    fun z hz => ⟨hz.1, hz.2.symm ▸ ht⟩
  have hJ₁cl : IsClosed J₁ :=
    ((hS.prod (isHPolytope_singleton (1 : ℝ)).isPolyhedron).image_of_isPiecewiseAffineOn
      (hφ.isPiecewiseAffineOn.mono_of_isPolyhedron
        (hS.prod (isHPolytope_singleton _).isPolyhedron) (hsub 1 (by norm_num)))
      (hφ.bijOn.injOn.mono (hsub 1 (by norm_num)))).isClosed
  have hdis : Disjoint J₀ J₁ := by
    apply disjoint_left.mpr
    rintro z ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩
    have heq := hφ.bijOn.injOn (hsub 0 (by norm_num) hx) (hsub 1 (by norm_num) hy)
      (hxz.trans hyz.symm)
    exact zero_ne_one (hx.2.symm.trans ((congrArg Prod.snd heq).trans hy.2))
  have hO : J₁ᶜ ∈ 𝓝ˢ[A] J₀ := mem_nhdsSetWithin.mpr
    ⟨J₁ᶜ, hJ₁cl.isOpen_compl,
      fun z hz => fun hz' => disjoint_left.mp hdis hz hz', inter_subset_left⟩
  have hshort {ρ : (Fin 3 → ℝ) × ℝ → E} {W : Set E}
      (hρ : IsPLHomeomorphOn ρ (S ×ˢ Icc (0 : ℝ) d) W)
      (hzero : ∀ x ∈ S, ρ (x, 0) = φ (x, 0)) (hWA : W ⊆ A) :
      ∃ e : ℝ, 0 < e ∧ e ≤ d ∧ ρ '' (S ×ˢ Icc (0 : ℝ) e) ⊆ J₁ᶜ := by
    apply IsCompact.exists_image_prod_Icc_subset hS.isCompact hd
      hρ.isPiecewiseAffineOn.continuousOn (hρ.bijOn.mapsTo.mono_right hWA) _ hO
    intro x hx
    rw [hzero x hx]
    exact ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩
  obtain ⟨e₀, he₀, he₀d, he₀O⟩ := hshort hρ₀ hzero₀ hW₀A
  obtain ⟨e₁, he₁, he₁d, he₁O⟩ := hshort hρ₁ hzero₁ hW₁A
  let e := min e₀ e₁
  have he : 0 < e := lt_min he₀ he₁
  have hed : e ≤ d := (min_le_left _ _).trans he₀d
  let κ : (Fin 3 → ℝ) → E := fun x => φ (x, 0)
  have hκ : IsPLHomeomorphOn κ S J₀ :=
    (hS.isPLHomeomorphOn_prod_const 0).trans
      (hφ.restrict (hS.prod (isHPolytope_singleton _).isPolyhedron) (hsub 0 (by norm_num)))
  let ν := Function.invFunOn κ S
  let δ₀ := ρ₀ ∘ Prod.map ν id
  let δ₁ := ρ₁ ∘ Prod.map ν id
  have hsmall : S ×ˢ Icc (0 : ℝ) e ⊆ S ×ˢ Icc (0 : ℝ) d :=
    prod_mono_right (Icc_subset_Icc le_rfl hed)
  have hρ₀' := hρ₀.restrict (hS.prod isHPolytope_Icc.isPolyhedron) hsmall
  have hρ₁' := hρ₁.restrict (hS.prod isHPolytope_Icc.isPolyhedron) hsmall
  have hνprod := hκ.symm.prodMap
    (isHPolytope_Icc (a := (0 : ℝ)) (b := e)).isPolyhedron.isPLHomeomorphOn_id
  have hδ₀ : IsPLHomeomorphOn δ₀ (J₀ ×ˢ Icc (0 : ℝ) e)
      (ρ₀ '' (S ×ˢ Icc (0 : ℝ) e)) := hνprod.trans hρ₀'
  have hδ₁ : IsPLHomeomorphOn δ₁ (J₀ ×ˢ Icc (0 : ℝ) e)
      (ρ₁ '' (S ×ˢ Icc (0 : ℝ) e)) := hνprod.trans hρ₁'
  have hz₀ (z : E) (hz : z ∈ J₀) : δ₀ (z, 0) = z := by
    change ρ₀ (ν z, 0) = z
    rw [hzero₀ (ν z) (hκ.symm.bijOn.mapsTo hz)]
    exact hκ.bijOn.invOn_invFunOn.2 hz
  have hz₁ (z : E) (hz : z ∈ J₀) : δ₁ (z, 0) = z := by
    change ρ₁ (ν z, 0) = z
    rw [hzero₁ (ν z) (hκ.symm.bijOn.mapsTo hz)]
    exact hκ.bijOn.invOn_invFunOn.2 hz
  have hsmall₀ : ρ₀ '' (S ×ˢ Icc (0 : ℝ) e) ⊆ ρ₀ '' (S ×ˢ Icc (0 : ℝ) e₀) :=
    image_mono (prod_mono_right (Icc_subset_Icc le_rfl (min_le_left e₀ e₁)))
  have hsmall₁ : ρ₁ '' (S ×ˢ Icc (0 : ℝ) e) ⊆ ρ₁ '' (S ×ˢ Icc (0 : ℝ) e₁) :=
    image_mono (prod_mono_right (Icc_subset_Icc le_rfl (min_le_right e₀ e₁)))
  obtain ⟨F, hF, hFzero, hFtop, hFmatch⟩ :=
    exists_annulus_homeomorph_matching_rim_collars hφ hδ₀ hδ₁ hz₀ hz₁
      ((image_mono hsmall).trans hρ₀.image_eq.subset |>.trans hW₀A)
      ((image_mono hsmall).trans hρ₁.image_eq.subset |>.trans hW₁A)
      (disjoint_left.mpr fun z hz hz' => he₀O (hsmall₀ hz) hz')
      (disjoint_left.mpr fun z hz hz' => he₁O (hsmall₁ hz) hz')
  refine ⟨e, F, he, hed, hF, hFzero, hFtop, ?_⟩
  intro x hx t ht
  have h := hFmatch (κ x) (hκ.bijOn.mapsTo hx) t ht
  change F (ρ₀ (ν (κ x), t)) = ρ₁ (ν (κ x), t) at h
  rwa [show ν (κ x) = x from hκ.bijOn.invOn_invFunOn.1 hx] at h
end

section
open Set

theorem IsPLHomeomorphOn.exists_annulus_map_matching_short_bicollar_charts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A W₀ W₁ : Set E} {φ σ₀ σ₁ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1) A)
    {d : ℝ} (hd : 0 < d)
    (hσ₀ : IsPLHomeomorphOn σ₀ (stdSimplexBoundary 2 ×ˢ Icc (-d) d) W₀)
    (hσ₁ : IsPLHomeomorphOn σ₁ (stdSimplexBoundary 2 ×ˢ Icc (-d) d) W₁)
    (hzero₀ : ∀ x ∈ stdSimplexBoundary 2, σ₀ (x, 0) = φ (x, 0))
    (hzero₁ : ∀ x ∈ stdSimplexBoundary 2, σ₁ (x, 0) = φ (x, 0))
    (hpos₀ : σ₀ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) d) ⊆
      φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hpos₁ : σ₁ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) d) ⊆
      φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hneg₀ : σ₀ '' (stdSimplexBoundary 2 ×ˢ Icc (-d) 0) ⊆
      φ '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 0))
    (hneg₁ : σ₁ '' (stdSimplexBoundary 2 ×ˢ Icc (-d) 0) ⊆
      φ '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 0)) :
    ∃ (e : ℝ) (F : E → E), 0 < e ∧ e ≤ d ∧ IsPLHomeomorphOn F A A ∧
      EqOn F id (φ '' (stdSimplexBoundary 2 ×ˢ {0})) ∧
      F '' (φ '' (stdSimplexBoundary 2 ×ˢ {(-1 : ℝ)})) =
        φ '' (stdSimplexBoundary 2 ×ˢ {(-1 : ℝ)}) ∧
      F '' (φ '' (stdSimplexBoundary 2 ×ˢ {(1 : ℝ)})) =
        φ '' (stdSimplexBoundary 2 ×ˢ {(1 : ℝ)}) ∧
      F '' (φ '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 0)) =
        φ '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 0) ∧
      F '' (φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) =
        φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ x ∈ stdSimplexBoundary 2, ∀ t ∈ Icc (-e) e,
        F (σ₀ (x, t)) = σ₁ (x, t) := by
  let S := stdSimplexBoundary 2
  let P := φ '' (S ×ˢ Icc (0 : ℝ) 1)
  let N := φ '' (S ×ˢ Icc (-1 : ℝ) 0)
  let J := φ '' (S ×ˢ {(0 : ℝ)})
  let s : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) × ℝ := fun z => (z.1, -z.2)
  have hS : IsPolyhedron S := by
    simpa only [simplexBoundary_stdVertices_space] using
      (isPLSphere_simplexBoundary_std 1).isPolyhedron
  have hsubp : S ×ˢ Icc (0 : ℝ) 1 ⊆ S ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono_right (Icc_subset_Icc (by norm_num) le_rfl)
  have hsubn : S ×ˢ Icc (-1 : ℝ) 0 ⊆ S ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono_right (Icc_subset_Icc le_rfl (by norm_num))
  have hφp : IsPLHomeomorphOn φ (S ×ˢ Icc (0 : ℝ) 1) P :=
    hφ.restrict (hS.prod isHPolytope_Icc.isPolyhedron) hsubp
  have hφn : IsPLHomeomorphOn φ (S ×ˢ Icc (-1 : ℝ) 0) N :=
    hφ.restrict (hS.prod isHPolytope_Icc.isPolyhedron) hsubn
  have hs (b : ℝ) :
      IsPLHomeomorphOn s (S ×ˢ Icc (0 : ℝ) b) (S ×ˢ Icc (-b) 0) := by
    have h := isPLHomeomorphOn_mul_add_Icc_of_neg (m := (-1 : ℝ)) (c := 0)
      (a := 0) (b := b) (a' := -b) (b' := 0) (by norm_num) (by ring) (by ring)
    exact (hS.isPLHomeomorphOn_id.prodMap h).congr (by
      rintro ⟨x, t⟩ _
      simp [s])
  have hσp {σ : (Fin 3 → ℝ) × ℝ → E} {W : Set E}
      (hσ : IsPLHomeomorphOn σ (S ×ˢ Icc (-d) d) W) :
      IsPLHomeomorphOn σ (S ×ˢ Icc (0 : ℝ) d) (σ '' (S ×ˢ Icc (0 : ℝ) d)) :=
    hσ.restrict (hS.prod isHPolytope_Icc.isPolyhedron)
      (prod_mono_right (Icc_subset_Icc (by linarith) le_rfl))
  have hσn {σ : (Fin 3 → ℝ) × ℝ → E} {W : Set E}
      (hσ : IsPLHomeomorphOn σ (S ×ˢ Icc (-d) d) W) :
      IsPLHomeomorphOn (σ ∘ s) (S ×ˢ Icc (0 : ℝ) d)
        (σ '' (S ×ˢ Icc (-d) 0)) :=
    (hs d).trans (hσ.restrict (hS.prod isHPolytope_Icc.isPolyhedron)
      (prod_mono_right (Icc_subset_Icc le_rfl hd.le)))
  obtain ⟨ep, Fp, hep, hepd, hFp, hFpJ, hFptop, hFpmatch⟩ :=
    hφp.exists_annulus_map_matching_short_core_charts hd
      (hσp hσ₀) (hσp hσ₁) hzero₀ hzero₁ hpos₀ hpos₁
  have hcore : (φ ∘ s) '' (S ×ˢ {(0 : ℝ)}) = J := by
    apply image_congr
    rintro ⟨x, t⟩ ⟨_, ht⟩
    simp only [mem_singleton_iff] at ht
    simp [s, ht]
  have htop : (φ ∘ s) '' (S ×ˢ {(1 : ℝ)}) = φ '' (S ×ˢ {(-1 : ℝ)}) := by
    rw [image_comp]
    congr 1
    ext z
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      change t = 1 at ht
      subst t
      simpa [s] using hx
    · intro hz
      refine ⟨(z.1, 1), ⟨hz.1, rfl⟩, ?_⟩
      ext <;> simp_all [s]
  obtain ⟨en, Fn, hen, hend, hFn, hFnJ, hFnbot, hFnmatch⟩ :=
    ((hs 1).trans hφn).exists_annulus_map_matching_short_core_charts hd
      (hσn hσ₀) (hσn hσ₁)
      (fun x hx => by simpa [s] using hzero₀ x hx)
      (fun x hx => by simpa [s] using hzero₁ x hx) hneg₀ hneg₁
  rw [hcore] at hFnJ
  rw [htop] at hFnbot
  have hPN : P ∩ N = J := by
    apply Subset.antisymm
    · rintro z ⟨⟨x, hx, hxeq⟩, ⟨y, hy, hyeq⟩⟩
      have heq := hφ.bijOn.injOn (hsubp hx) (hsubn hy) (hxeq.trans hyeq.symm)
      subst y
      exact ⟨x, ⟨hx.1, le_antisymm hy.2.2 hx.2.1⟩, hxeq⟩
    · rintro z ⟨x, hx, rfl⟩
      exact ⟨⟨x, ⟨hx.1, hx.2.symm ▸ (by norm_num : (0 : ℝ) ∈ Icc 0 1)⟩, rfl⟩,
        ⟨x, ⟨hx.1, hx.2.symm ▸ (by norm_num : (0 : ℝ) ∈ Icc (-1) 0)⟩, rfl⟩⟩
  have hPA : P ∪ N = A := by
    rw [← hφ.image_eq, ← image_union]
    congr 1
    ext z
    constructor
    · rintro (hz | hz)
      · exact hsubp hz
      · exact hsubn hz
    · intro hz
      rcases le_total 0 z.2 with ht | ht
      · exact Or.inl ⟨hz.1, ht, hz.2.2⟩
      · exact Or.inr ⟨hz.1, hz.2.1, ht⟩
  have hP : IsPolyhedron P :=
    (hS.prod isHPolytope_Icc.isPolyhedron).image_of_isPiecewiseAffineOn
      hφp.isPiecewiseAffineOn hφp.bijOn.injOn
  have hN : IsPolyhedron N :=
    (hS.prod isHPolytope_Icc.isPolyhedron).image_of_isPiecewiseAffineOn
      hφn.isPiecewiseAffineOn hφn.bijOn.injOn
  have hagree : EqOn Fp Fn (P ∩ N) := fun z hz =>
    (hFpJ (hPN.subset hz)).trans (hFnJ (hPN.subset hz)).symm
  have hsurj : SurjOn Fp (P ∩ N) (P ∩ N) := fun z hz =>
    ⟨z, hz, hFpJ (hPN.subset hz)⟩
  obtain ⟨F, hF, hFFp, hFFn⟩ :=
    exists_isPLHomeomorphOn_union hP hN hFp hFn hagree hsurj
  rw [hPA] at hF
  let e := min ep en
  have hep' : e ≤ ep := min_le_left _ _
  have hen' : e ≤ en := min_le_right _ _
  refine ⟨e, F, lt_min hep hen, hep'.trans hepd, hF, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hFFp.mono (fun _ hz => (hPN.symm.subset hz).1)).trans hFpJ
  · exact (hFFn.mono (image_mono (prod_mono_right (by
      intro t ht
      simp only [mem_singleton_iff] at ht
      subst t
      norm_num)))).image_eq.trans hFnbot
  · exact (hFFp.mono (image_mono (prod_mono_right (by
      intro t ht
      simp only [mem_singleton_iff] at ht
      subst t
      norm_num)))).image_eq.trans hFptop
  · exact hFFn.image_eq.trans hFn.image_eq
  · exact hFFp.image_eq.trans hFp.image_eq
  · intro x hx t ht
    by_cases ht0 : 0 ≤ t
    · have htd : t ∈ Icc (0 : ℝ) d := ⟨ht0, ht.2.trans (hep'.trans hepd)⟩
      rw [hFFp (hpos₀ ⟨(x, t), ⟨hx, htd⟩, rfl⟩)]
      exact hFpmatch x hx t ⟨ht0, ht.2.trans hep'⟩
    · have htd : t ∈ Icc (-d) 0 := ⟨by linarith [ht.1, hep'.trans hepd], le_of_not_ge ht0⟩
      rw [hFFn (hneg₀ ⟨(x, t), ⟨hx, htd⟩, rfl⟩)]
      have h := hFnmatch x hx (-t) ⟨by linarith, by linarith [ht.1]⟩
      simpa [s] using h
end

section
open Set Topology

theorem exists_short_bicollar_image_subset_of_compact
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} (hS : IsCompact S) {T V O : Set Y} {d : ℝ} (hd : 0 < d)
    {f : X × ℝ → Y} (hf : ContinuousOn f (S ×ˢ Icc (-d) d))
    (hV : MapsTo f (S ×ˢ Icc (-d) d) V) (hzero : ∀ x ∈ S, f (x, 0) ∈ T)
    (hO : O ∈ 𝓝ˢ[V] T) :
    ∃ c : ℝ, 0 < c ∧ c ≤ d ∧ f '' (S ×ˢ Icc (-c) c) ⊆ O := by
  have hpre := hf.preimage_mem_nhdsSetWithin hO
  rw [show (S ×ˢ Icc (-d) d) ∩ f ⁻¹' V = S ×ˢ Icc (-d) d from
    inter_eq_left.mpr hV] at hpre
  have hcenter : S ×ˢ {(0 : ℝ)} ⊆ (S ×ˢ Icc (-d) d) ∩ f ⁻¹' T := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have ht0 : t = 0 := ht
    subst t
    exact ⟨⟨hx, by constructor <;> linarith⟩, hzero x hx⟩
  obtain ⟨U, hU, hSU⟩ := generalized_tube_lemma_right hS isCompact_singleton
    ((nhdsSetWithin_mono_left hcenter) hpre)
  rw [nhdsSetWithin_singleton,
    nhdsWithin_eq_nhds.mpr (Icc_mem_nhds (by linarith : -d < 0) hd)] at hU
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨min d (r / 2), lt_min hd (by linarith), min_le_left _ _, ?_⟩
  rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
  apply hSU ⟨hx, hrU ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  have hcr := min_le_right d (r / 2)
  constructor <;> linarith [ht.1, ht.2]

open Classical in
theorem IsPLHomeomorphOn.annulus_mem_nhdsSetWithin_core
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifoldWithBoundary 2 L)
    {A : Set E} {φ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1) A)
    (hAL : A ⊆ L.space) :
    A ∈ 𝓝ˢ[L.space] (φ '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)})) := by
  have hS : IsPLSphere 1 (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using isPLSphere_simplexBoundary_std 1
  obtain ⟨K, hKfin, hK, -, hKA, hKbd⟩ :=
    hφ.exists_annulus_complex hS (by norm_num : (-1 : ℝ) < 1)
  let _ : Finite K.faces := hKfin.to_subtype
  have hKL : K.space ⊆ L.space := hKA.subset.trans hAL
  rw [nhdsSetWithin, Filter.mem_inf_principal, mem_nhdsSet_iff_forall]
  rintro y ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
  have ht0 : t = 0 := ht
  subst t
  have hyK : φ (z, 0) ∈ K.space := hKA.symm.subset (hφ.bijOn.mapsTo ⟨hz, by norm_num⟩)
  have hynot : φ (z, 0) ∉ (boundaryComplex 2 K).space := by
    rw [hKbd]
    rintro ⟨⟨w, s⟩, ⟨hw, hs⟩, heq⟩
    have hsI : s ∈ Icc (-1 : ℝ) 1 := by rcases hs with rfl | rfl <;> norm_num
    have hsame := congrArg Prod.snd (hφ.bijOn.injOn ⟨hw, hsI⟩ ⟨hz, by norm_num⟩ heq)
    rcases hs with h | h <;> change s = _ at h <;> simp_all
  have hnot : φ (z, 0) ∉ closure (L.space \ K.space) := fun h => hynot
    (inter_closure_sdiff_subset_boundaryComplex L K hL hK hKL ⟨hyK, h⟩)
  apply Filter.mem_inf_principal.mp
  refine mem_nhdsWithin.mpr ⟨(closure (L.space \ K.space))ᶜ,
    isClosed_closure.isOpen_compl, hnot, ?_⟩
  intro x hx
  apply hKA.subset
  by_contra hxK
  exact hx.1 (subset_closure ⟨hx.2, hxK⟩)

theorem IsPLHomeomorphOn.exists_bicollar_matching_from_surface_sides
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifoldWithBoundary 2 L)
    {A W P N : Set E} {φ ρ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1) A)
    (hAL : A ⊆ L.space) {d : ℝ} (hd : 0 < d)
    (hρ : IsPLHomeomorphOn ρ (stdSimplexBoundary 2 ×ˢ Icc (-d) d) W)
    (hWL : W ⊆ L.space)
    (hzero : ∀ z ∈ stdSimplexBoundary 2, ρ (z, 0) = φ (z, 0))
    (hpos : ρ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) d) ⊆ P)
    (hneg : ρ '' (stdSimplexBoundary 2 ×ˢ Icc (-d) 0) ⊆ N)
    (hAP : A ∩ P = φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hAN : A ∩ N = φ '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 0)) :
    ∃ (e : ℝ) (F : E → E), 0 < e ∧ e ≤ d ∧ e ≤ 1 ∧ IsPLHomeomorphOn F A A ∧
      EqOn F id (φ '' (stdSimplexBoundary 2 ×ˢ {0})) ∧
      (∀ r ∈ ({-1, 1} : Set ℝ), F '' (φ '' (stdSimplexBoundary 2 ×ˢ {r})) =
        φ '' (stdSimplexBoundary 2 ×ˢ {r})) ∧
      F '' (A ∩ N) = A ∩ N ∧ F '' (A ∩ P) = A ∩ P ∧
      ∀ z ∈ stdSimplexBoundary 2, ∀ t ∈ Icc (-e) e, F (φ (z, t)) = ρ (z, t) := by
  have hS : IsPolyhedron (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using
      (isPLSphere_simplexBoundary_std 1).isPolyhedron
  obtain ⟨c, hc, hcd, hcA⟩ := exists_short_bicollar_image_subset_of_compact hS.isCompact hd
    hρ.isPiecewiseAffineOn.continuousOn (hρ.bijOn.mapsTo.mono_right hWL)
    (fun z hz => by rw [hzero z hz]; exact ⟨(z, 0), ⟨hz, rfl⟩, rfl⟩)
    (hφ.annulus_mem_nhdsSetWithin_core L hL hAL)
  let q := min c 1
  have hq : 0 < q := lt_min hc zero_lt_one
  have hq1 : q ≤ 1 := min_le_right _ _
  have hqc : q ≤ c := min_le_left _ _
  have hqd : q ≤ d := hqc.trans hcd
  have hsmall : stdSimplexBoundary 2 ×ˢ Icc (-q) q ⊆
      stdSimplexBoundary 2 ×ˢ Icc (-d) d :=
    prod_mono_right (Icc_subset_Icc (neg_le_neg hqd) hqd)
  have hφs := hφ.restrict (hS.prod isHPolytope_Icc.isPolyhedron)
    (prod_mono_right (Icc_subset_Icc (neg_le_neg hq1) hq1))
  have hρs := hρ.restrict (hS.prod isHPolytope_Icc.isPolyhedron) hsmall
  have hposq : ρ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) q) ⊆
      φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
    rintro y ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
    apply hAP.subset
    exact ⟨hcA ⟨(z, t), ⟨hz, by constructor <;> linarith [ht.1, ht.2]⟩, rfl⟩,
      hpos ⟨(z, t), ⟨hz, ht.1, ht.2.trans hqd⟩, rfl⟩⟩
  have hnegq : ρ '' (stdSimplexBoundary 2 ×ˢ Icc (-q) 0) ⊆
      φ '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 0) := by
    rintro y ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
    apply hAN.subset
    exact ⟨hcA ⟨(z, t), ⟨hz, by constructor <;> linarith [ht.1, ht.2]⟩, rfl⟩,
      hneg ⟨(z, t), ⟨hz, by linarith [ht.1], ht.2⟩, rfl⟩⟩
  obtain ⟨e, F, he, heq, hF, hFcore, hFm, hFp, hFN, hFP, hmatch⟩ :=
    hφ.exists_annulus_map_matching_short_bicollar_charts hq hφs hρs
      (fun _ _ => rfl) hzero
      (image_mono (prod_mono_right (Icc_subset_Icc le_rfl hq1))) hposq
      (image_mono (prod_mono_right (Icc_subset_Icc (neg_le_neg hq1) le_rfl))) hnegq
  refine ⟨e, F, he, heq.trans hqd, heq.trans hq1, hF, hFcore, ?_, ?_, ?_, hmatch⟩
  · intro r hr
    rcases hr with rfl | rfl
    · exact hFm
    · exact hFp
  · rwa [← hAN] at hFN
  · rwa [← hAP] at hFP
end

section
open Set

theorem IsCylindricalDiagram.exists_square_annulus_seam_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : (ℝ × ℝ) × ℝ → E} {R : Set E}
    (hf : IsCylindricalDiagram f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) R)
    (hends : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f (p, 0) = f (p, 1)) :
    ∃ φ : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1)
        (f '' ((Icc (0 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1)) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
        φ (stdTriangleLoop s, t) = f ((t / 2 + 1 / 2, 0), s)) ∧
      φ '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 0) =
        f '' ((Icc (0 : ℝ) (1 / 2) ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1) ∧
      φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) =
        f '' ((Icc (1 / 2 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1,
        φ '' (stdSimplexBoundary 2 ×ˢ {t}) =
          f '' ({(t / 2 + 1 / 2, 0)} ×ˢ Icc (0 : ℝ) 1) := by
  have hI : IsPolyhedron (Icc (0 : ℝ) 1) := isHPolytope_Icc.isPolyhedron
  have hS : IsPolyhedron (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using
      (isPLSphere_simplexBoundary_std 1).isPolyhedron
  obtain ⟨ρ, hρ, hρf, hρlevels⟩ := hf.exists_annulus_chart_of_base_arc_with_levels hends
    (hI.isPLHomeomorphOn_prod_const (0 : ℝ))
    (prod_mono_right (by norm_num : ({0} : Set ℝ) ⊆ Icc 0 1))
  let η : ℝ → ℝ := fun t => t / 2 + 1 / 2
  have hη {a b c d : ℝ} (ha : a / 2 + 1 / 2 = c) (hb : b / 2 + 1 / 2 = d) :
      IsPLHomeomorphOn η (Icc a b) (Icc c d) := by
    simpa only [η, div_eq_mul_inv, mul_comm, one_mul] using
      isPLHomeomorphOn_mul_add_Icc (by norm_num : (0 : ℝ) < 1 / 2)
        (show (1 / 2 : ℝ) * a + 1 / 2 = c by linarith)
        (show (1 / 2 : ℝ) * b + 1 / 2 = d by linarith)
  have hηfull := hη (by norm_num : (-1 : ℝ) / 2 + 1 / 2 = 0)
    (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)
  let φ := ρ ∘ Prod.map id η
  have hφ := (hS.isPLHomeomorphOn_id.prodMap hηfull).trans hρ
  have hlevel (I : Set ℝ) (hI' : I ⊆ Icc (-1 : ℝ) 1) :
      φ '' (stdSimplexBoundary 2 ×ˢ I) =
        f '' (((fun t => (η t, (0 : ℝ))) '' I) ×ˢ Icc (0 : ℝ) 1) := by
    change (ρ ∘ Prod.map id η) '' _ = _
    rw [image_comp, prodMap_image_prod, image_id,
      hρlevels (η '' I) ((image_mono hI').trans hηfull.image_eq.subset), image_image]
  refine ⟨φ, hφ, ?_, ?_, ?_, ?_⟩
  · intro t ht s hs
    exact hρf (η t) (hηfull.bijOn.mapsTo ht) s hs
  · rw [hlevel _ (Icc_subset_Icc le_rfl (by norm_num))]
    have hn := hη (by norm_num : (-1 : ℝ) / 2 + 1 / 2 = 0)
      (by norm_num : (0 : ℝ) / 2 + 1 / 2 = 1 / 2)
    rw [show (fun t => (η t, (0 : ℝ))) = (fun t => (t, (0 : ℝ))) ∘ η from rfl,
      image_comp, hn.image_eq, ← prod_singleton]
  · rw [hlevel _ (Icc_subset_Icc (by norm_num) le_rfl)]
    have hp := hη (by norm_num : (0 : ℝ) / 2 + 1 / 2 = 1 / 2)
      (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)
    rw [show (fun t => (η t, (0 : ℝ))) = (fun t => (t, (0 : ℝ))) ∘ η from rfl,
      image_comp, hp.image_eq, ← prod_singleton]
  · intro t ht
    rw [hlevel {t} (singleton_subset_iff.mpr ht), image_singleton]
end

section
open Set

theorem IsCylindricalDiagram.exists_square_circle_product_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : (ℝ × ℝ) × ℝ → E} {R : Set E}
    (hf : IsCylindricalDiagram f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) R)
    (hends : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f (p, 0) = f (p, 1)) :
    ∃ σ : ((Fin 3 → ℝ) × ℝ) × ℝ → E,
      IsPLHomeomorphOn σ ((stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) R ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        σ ((stdTriangleLoop t, u), v) = f ((u, v), t) := by
  have hI : IsPolyhedron (Icc (0 : ℝ) 1) := isHPolytope_Icc.isPolyhedron
  have hloop : ∀ x ∈ Icc (0 : ℝ) 1,
      (stdTriangleLoop 0, x) = (stdTriangleLoop 1, x) := by
    intro x _
    exact Prod.ext (by norm_num [stdTriangleLoop]) rfl
  have hm := isCylindricalDiagram_stdTriangleLoop.prod_collaring_interval hI hloop 0 1
  obtain ⟨σ, hσ, hconj⟩ := exists_isPLHomeomorphOn_of_eq_endMap (hI.prod hI) hm hf
    (hI.prod hI).isPLHomeomorphOn_id
    (fun p hp => Prod.ext (hloop p.1 hp.1) rfl) hends
  exact ⟨σ, hσ, fun u hu v hv t ht => hconj ((u, v), t) ⟨⟨hu, hv⟩, ht⟩⟩

theorem IsCylindricalDiagram.exists_product_extension_of_annulus_map
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : (ℝ × ℝ) × ℝ → E} {R : Set E}
    (hf : IsCylindricalDiagram f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) R)
    (hends : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f (p, 0) = f (p, 1))
    {φ : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) × ℝ}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
      (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) :
    ∃ (σ : ((Fin 3 → ℝ) × ℝ) × ℝ → E) (H : E → E),
      IsPLHomeomorphOn σ ((stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) R ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        σ ((stdTriangleLoop t, u), v) = f ((u, v), t)) ∧
      IsPLHomeomorphOn H R R ∧
      ∀ z ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
        H (σ (z, v)) = σ (φ z, v) := by
  obtain ⟨σ, hσ, hσf⟩ := hf.exists_square_circle_product_chart hends
  let V := (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1
  let H := σ ∘ Prod.map φ id ∘ Function.invFunOn σ V
  have hI : IsPolyhedron (Icc (0 : ℝ) 1) := isHPolytope_Icc.isPolyhedron
  have hp := hφ.prodMap hI.isPLHomeomorphOn_id
  refine ⟨σ, H, hσ, hσf, (hσ.symm.trans hp).trans hσ, ?_⟩
  intro z hz v hv
  change σ (Prod.map φ id (Function.invFunOn σ V (σ (z, v)))) = _
  rw [hσ.bijOn.invOn_invFunOn.1 ⟨hz, hv⟩]
  rfl

theorem IsCylindricalDiagram.exists_volume_extension_of_compensated_annulus
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : (ℝ × ℝ) × ℝ → E} {R : Set E}
    (hf : IsCylindricalDiagram f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) R)
    (hends : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f (p, 0) = f (p, 1))
    {φ : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) × ℝ}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
      (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hφzero : ∀ z ∈ stdSimplexBoundary 2, φ (z, 0) = (z, 0))
    (hφone : ∀ z ∈ stdSimplexBoundary 2, φ (z, 1) = (z, 1)) :
    ∃ (σ : ((Fin 3 → ℝ) × ℝ) × ℝ → E) (H : E → E),
      IsPLHomeomorphOn σ ((stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) R ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        σ ((stdTriangleLoop t, u), v) = f ((u, v), t)) ∧
      IsPLHomeomorphOn H R R ∧
      (∀ z ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
        H (σ (z, v)) = σ (φ z, v)) ∧
      EqOn H id (f '' ((({0, 1} : Set ℝ) ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1)) ∧
      ∀ v ∈ Icc (0 : ℝ) 1,
        H '' (f '' ((Icc (0 : ℝ) 1 ×ˢ {v}) ×ˢ Icc (0 : ℝ) 1)) =
          f '' ((Icc (0 : ℝ) 1 ×ˢ {v}) ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨σ, H, hσ, hσf, hH, hconj⟩ := hf.exists_product_extension_of_annulus_map hends hφ
  refine ⟨σ, H, hσ, hσf, hH, hconj, ?_, ?_⟩
  · rintro _ ⟨⟨⟨u, v⟩, t⟩, ⟨⟨hu, hv⟩, ht⟩, rfl⟩
    have hz := stdTriangleLoop_image.subset (mem_image_of_mem stdTriangleLoop ht)
    rcases hu with rfl | rfl
    · rw [← hσf 0 (by norm_num) v hv t ht,
        hconj (stdTriangleLoop t, 0) ⟨hz, by norm_num⟩ v hv, hφzero _ hz]
      rfl
    · rw [← hσf 1 (by norm_num) v hv t ht,
        hconj (stdTriangleLoop t, 1) ⟨hz, by norm_num⟩ v hv, hφone _ hz]
      rfl
  · intro v hv
    have heq : σ '' ((stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ×ˢ {v}) =
        f '' ((Icc (0 : ℝ) 1 ×ˢ {v}) ×ˢ Icc (0 : ℝ) 1) := by
      ext y
      constructor
      · rintro ⟨⟨⟨z, u⟩, w⟩, ⟨⟨hz, hu⟩, hw⟩, rfl⟩
        have hwv : w = v := hw
        subst w
        obtain ⟨t, ht, rfl⟩ := stdTriangleLoop_image.symm.subset hz
        exact ⟨((u, v), t), ⟨⟨hu, rfl⟩, ht⟩, (hσf u hu v hv t ht).symm⟩
      · rintro ⟨⟨⟨u, w⟩, t⟩, ⟨⟨hu, hw⟩, ht⟩, rfl⟩
        have hwv : w = v := hw
        subst w
        exact ⟨((stdTriangleLoop t, u), v),
          ⟨⟨stdTriangleLoop_image.subset (mem_image_of_mem stdTriangleLoop ht), hu⟩, rfl⟩,
          hσf u hu v hv t ht⟩
    rw [← heq, ← image_comp]
    have hEq : EqOn (H ∘ σ) (σ ∘ Prod.map φ id)
        ((stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ×ˢ {v}) := by
      rintro ⟨z, w⟩ ⟨hz, hw⟩
      have hwv : w = v := hw
      subst w
      exact hconj z hz v hv
    rw [hEq.image_eq, image_comp, prodMap_image_prod, hφ.image_eq, image_id]

theorem IsCylindricalDiagram.exists_volume_extension_of_boundary_annulus_map
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : (ℝ × ℝ) × ℝ → E} {R : Set E}
    (hf : IsCylindricalDiagram f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) R)
    (hends : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f (p, 0) = f (p, 1))
    {u : E → E}
    (hu : IsPLHomeomorphOn u (f '' ((Icc (0 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1))
      (f '' ((Icc (0 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1)))
    (hufix : EqOn u id (f '' ((({0, 1} : Set ℝ) ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1))) :
    ∃ H : E → E, IsPLHomeomorphOn H R R ∧
      EqOn H u (f '' ((Icc (0 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1)) ∧
      EqOn H id (f '' ((({0, 1} : Set ℝ) ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1)) ∧
      ∀ v ∈ Icc (0 : ℝ) 1,
        H '' (f '' ((Icc (0 : ℝ) 1 ×ˢ {v}) ×ˢ Icc (0 : ℝ) 1)) =
          f '' ((Icc (0 : ℝ) 1 ×ˢ {v}) ×ˢ Icc (0 : ℝ) 1) := by
  have hI : IsPolyhedron (Icc (0 : ℝ) 1) := isHPolytope_Icc.isPolyhedron
  obtain ⟨ρ, hρ, hρf, -⟩ := hf.exists_annulus_chart_of_base_arc_with_levels hends
    (hI.isPLHomeomorphOn_prod_const (0 : ℝ))
    (prod_mono_right (by norm_num : ({0} : Set ℝ) ⊆ Icc 0 1))
  let A := stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1
  let φ := Function.invFunOn ρ A ∘ u ∘ ρ
  have hφ : IsPLHomeomorphOn φ A A := (hρ.trans hu).trans hρ.symm
  have hendsφ (r : ℝ) (hr : r ∈ ({0, 1} : Set ℝ))
      (z) (hz : z ∈ stdSimplexBoundary 2) : φ (z, r) = (z, r) := by
    have hrI : r ∈ Icc (0 : ℝ) 1 := by rcases hr with rfl | rfl <;> norm_num
    have hfix : u (ρ (z, r)) = ρ (z, r) := by
      obtain ⟨t, ht, rfl⟩ := stdTriangleLoop_image.symm.subset hz
      rw [hρf r hrI t ht]
      exact hufix ⟨((r, 0), t), ⟨⟨hr, rfl⟩, ht⟩, rfl⟩
    change Function.invFunOn ρ A (u (ρ (z, r))) = _
    rw [hfix]
    exact hρ.bijOn.invOn_invFunOn.1 ⟨hz, hrI⟩
  obtain ⟨σ, H, -, hσf, hH, hHσ, hfix, hlevels⟩ :=
    hf.exists_volume_extension_of_compensated_annulus hends hφ
      (hendsφ 0 (by simp)) (hendsφ 1 (by simp))
  have hσρ (z : (Fin 3 → ℝ) × ℝ) (hz : z ∈ A) : σ (z, 0) = ρ z := by
    obtain ⟨t, ht, heq⟩ := stdTriangleLoop_image.symm.subset hz.1
    have hz' : z = (stdTriangleLoop t, z.2) := Prod.ext heq.symm rfl
    rw [hz', hσf z.2 hz.2 0 (by norm_num) t ht, hρf z.2 hz.2 t ht]
  refine ⟨H, hH, ?_, hfix, hlevels⟩
  intro y hy
  obtain ⟨z, hz, rfl⟩ := hρ.bijOn.surjOn hy
  rw [← hσρ z hz, hHσ z hz 0 (by norm_num), hσρ (φ z) (hφ.bijOn.mapsTo hz)]
  rw [hσρ z hz]
  exact hρ.bijOn.invOn_invFunOn.2 (hu.bijOn.mapsTo (hρ.bijOn.mapsTo hz))
end

section
open Set

theorem IsCylindricalDiagram.exists_volume_extension_preserving_annulus_rims
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : (ℝ × ℝ) × ℝ → E} {R : Set E}
    (hf : IsCylindricalDiagram f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) R)
    (hends : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f (p, 0) = f (p, 1))
    {u : E → E}
    (hu : IsPLHomeomorphOn u (f '' ((Icc (0 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1))
      (f '' ((Icc (0 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1)))
    (hurim : ∀ r ∈ ({0, 1} : Set ℝ), u '' (f '' ({(r, 0)} ×ˢ Icc (0 : ℝ) 1)) =
      f '' ({(r, 0)} ×ˢ Icc (0 : ℝ) 1)) :
    ∃ (σ : ((Fin 3 → ℝ) × ℝ) × ℝ → E) (H : E → E)
      (ψ : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) × ℝ) (ν : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)),
      IsPLHomeomorphOn σ ((stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) R ∧
      (∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        σ ((stdTriangleLoop t, a), b) = f ((a, b), t)) ∧
      IsPLHomeomorphOn H R R ∧
      IsPLHomeomorphOn ψ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      EqOn H u (f '' ((Icc (0 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1)) ∧
      (∀ z ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
        H (σ (z, v)) = σ (ψ z, v)) ∧
      ∀ r ∈ ({0, 1} : Set ℝ), IsPLHomeomorphOn (ν r) (stdSimplexBoundary 2)
        (stdSimplexBoundary 2) ∧
        (∀ z ∈ stdSimplexBoundary 2, ψ (z, r) = (ν r z, r)) ∧
        ∀ z ∈ stdSimplexBoundary 2, ∀ v ∈ Icc (0 : ℝ) 1,
          H (σ ((z, r), v)) = σ ((ν r z, r), v) := by
  have hI : IsPolyhedron (Icc (0 : ℝ) 1) := isHPolytope_Icc.isPolyhedron
  have hS : IsPolyhedron (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using
      (isPLSphere_simplexBoundary_std 1).isPolyhedron
  obtain ⟨ρ, hρ, hρf, hρlevels⟩ := hf.exists_annulus_chart_of_base_arc_with_levels hends
    (hI.isPLHomeomorphOn_prod_const (0 : ℝ))
    (prod_mono_right (by norm_num : ({0} : Set ℝ) ⊆ Icc 0 1))
  let A := stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1
  let ψ := Function.invFunOn ρ A ∘ u ∘ ρ
  have hψ : IsPLHomeomorphOn ψ A A := (hρ.trans hu).trans hρ.symm
  have hψrim (r : ℝ) (hr : r ∈ ({0, 1} : Set ℝ)) :
      ψ '' (stdSimplexBoundary 2 ×ˢ {r}) = stdSimplexBoundary 2 ×ˢ {r} := by
    have hrI : r ∈ Icc (0 : ℝ) 1 := by rcases hr with rfl | rfl <;> norm_num
    have hlevel : ρ '' (stdSimplexBoundary 2 ×ˢ {r}) =
        f '' ({(r, 0)} ×ˢ Icc (0 : ℝ) 1) := by
      simpa only [image_singleton] using hρlevels {r} (singleton_subset_iff.mpr hrI)
    change (Function.invFunOn ρ A ∘ (u ∘ ρ)) '' _ = _
    rw [image_comp, image_comp, hlevel, hurim r hr, ← hlevel, ← image_comp]
    have heq : EqOn (Function.invFunOn ρ A ∘ ρ) id
        (stdSimplexBoundary 2 ×ˢ {r}) := by
      intro z hz
      exact hρ.bijOn.invOn_invFunOn.1 ⟨hz.1, hz.2.symm ▸ hrI⟩
    exact heq.image_eq.trans (image_id _)
  let ν := fun r z => (ψ (z, r)).1
  have hν (r : ℝ) (hr : r ∈ ({0, 1} : Set ℝ)) :
      IsPLHomeomorphOn (ν r) (stdSimplexBoundary 2) (stdSimplexBoundary 2) ∧
        ∀ z ∈ stdSimplexBoundary 2, ψ (z, r) = (ν r z, r) := by
    have hrI : r ∈ Icc (0 : ℝ) 1 := by rcases hr with rfl | rfl <;> norm_num
    have hrim := hψ.restrict (hS.prod (isHPolytope_singleton r).isPolyhedron)
      (prod_mono_right (singleton_subset_iff.mpr hrI))
    rw [hψrim r hr] at hrim
    refine ⟨((hS.isPLHomeomorphOn_prod_const r).trans hrim).trans
      (hS.isPLHomeomorphOn_fst_prod_const r), ?_⟩
    intro z hz
    have hm : ψ (z, r) ∈ stdSimplexBoundary 2 ×ˢ {r} :=
      hrim.bijOn.mapsTo (show (z, r) ∈ stdSimplexBoundary 2 ×ˢ {r} from ⟨hz, rfl⟩)
    exact Prod.ext rfl hm.2
  obtain ⟨σ, H, hσ, hσf, hH, hconj⟩ := hf.exists_product_extension_of_annulus_map hends hψ
  have hσρ (z : (Fin 3 → ℝ) × ℝ) (hz : z ∈ A) : σ (z, 0) = ρ z := by
    obtain ⟨t, ht, heq⟩ := stdTriangleLoop_image.symm.subset hz.1
    have hz' : z = (stdTriangleLoop t, z.2) := Prod.ext heq.symm rfl
    rw [hz', hσf z.2 hz.2 0 (by norm_num) t ht, hρf z.2 hz.2 t ht]
  refine ⟨σ, H, ψ, ν, hσ, hσf, hH, hψ, ?_, hconj, ?_⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := hρ.bijOn.surjOn hy
    rw [← hσρ z hz, hconj z hz 0 (by norm_num),
      hσρ (ψ z) (hψ.bijOn.mapsTo hz), hσρ z hz]
    exact hρ.bijOn.invOn_invFunOn.2 (hu.bijOn.mapsTo (hρ.bijOn.mapsTo hz))
  · intro r hr
    refine ⟨(hν r hr).1, (hν r hr).2, ?_⟩
    intro z hz v hv
    have hrI : r ∈ Icc (0 : ℝ) 1 := by rcases hr with rfl | rfl <;> norm_num
    rw [hconj (z, r) ⟨hz, hrI⟩ v hv, (hν r hr).2 z hz]
end

section
open Set

theorem IsCylindricalDiagram.exists_seam_volume_correction_of_surface_sides
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : (ℝ × ℝ) × ℝ → E} {R P N W : Set E}
    (hf : IsCylindricalDiagram f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) R)
    (hends : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f (p, 0) = f (p, 1))
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifoldWithBoundary 2 L)
    (hAL : f '' ((Icc (0 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1) ⊆ L.space)
    {d : ℝ} (hd : 0 < d) {ρ : (Fin 3 → ℝ) × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ (stdSimplexBoundary 2 ×ˢ Icc (-d) d) W)
    (hWL : W ⊆ L.space)
    (hzero : ∀ s ∈ Icc (0 : ℝ) 1, ρ (stdTriangleLoop s, 0) = f ((1 / 2, 0), s))
    (hpos : ρ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) d) ⊆ P)
    (hneg : ρ '' (stdSimplexBoundary 2 ×ˢ Icc (-d) 0) ⊆ N)
    (hAP : (f '' ((Icc (0 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1)) ∩ P =
      f '' ((Icc (1 / 2 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1))
    (hAN : (f '' ((Icc (0 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1)) ∩ N =
      f '' ((Icc (0 : ℝ) (1 / 2) ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1)) :
    ∃ (e : ℝ) (H : E → E) (σ : ((Fin 3 → ℝ) × ℝ) × ℝ → E)
      (ψ : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) × ℝ) (ν : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)),
      0 < e ∧ e ≤ d ∧ e ≤ 1 ∧ IsPLHomeomorphOn H R R ∧
      IsPLHomeomorphOn σ ((stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) R ∧
      (∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        σ ((stdTriangleLoop t, a), b) = f ((a, b), t)) ∧
      IsPLHomeomorphOn ψ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
        H (σ (z, v)) = σ (ψ z, v)) ∧
      (H '' (f '' ((Icc (0 : ℝ) (1 / 2) ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1)) =
        f '' ((Icc (0 : ℝ) (1 / 2) ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1)) ∧
      (H '' (f '' ((Icc (1 / 2 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1)) =
        f '' ((Icc (1 / 2 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1)) ∧
      (∀ t ∈ Icc (-e) e, ∀ s ∈ Icc (0 : ℝ) 1,
        H (f ((t / 2 + 1 / 2, 0), s)) = ρ (stdTriangleLoop s, t)) ∧
      ∀ r ∈ ({0, 1} : Set ℝ), IsPLHomeomorphOn (ν r) (stdSimplexBoundary 2)
        (stdSimplexBoundary 2) ∧
        (∀ z ∈ stdSimplexBoundary 2, ψ (z, r) = (ν r z, r)) ∧
        ∀ z ∈ stdSimplexBoundary 2, ∀ v ∈ Icc (0 : ℝ) 1,
          H (σ ((z, r), v)) = σ ((ν r z, r), v) := by
  obtain ⟨φ, hφ, hφf, hφneg, hφpos, hφlevel⟩ :=
    hf.exists_square_annulus_seam_chart hends
  have hcore (z) (hz : z ∈ stdSimplexBoundary 2) : ρ (z, 0) = φ (z, 0) := by
    obtain ⟨s, hs, rfl⟩ := stdTriangleLoop_image.symm.subset hz
    have hh := hφf 0 (by norm_num) s hs
    norm_num at hh
    exact (hzero s hs).trans hh.symm
  obtain ⟨e, F, he, hed, he1, hF, -, hFrim, hFN, hFP, hmatch⟩ :=
    hφ.exists_bicollar_matching_from_surface_sides L hL hAL hd hρ hWL hcore hpos hneg
      (hAP.trans hφpos.symm) (hAN.trans hφneg.symm)
  have hFrim' (r : ℝ) (hr : r ∈ ({0, 1} : Set ℝ)) :
      F '' (f '' ({(r, 0)} ×ˢ Icc (0 : ℝ) 1)) =
        f '' ({(r, 0)} ×ˢ Icc (0 : ℝ) 1) := by
    rcases hr with rfl | rfl
    · have hh := hFrim (-1) (by simp)
      rw [hφlevel (-1) (by norm_num)] at hh
      norm_num at hh ⊢
      exact hh
    · have hh := hFrim 1 (by simp)
      rw [hφlevel 1 (by norm_num)] at hh
      norm_num at hh ⊢
      exact hh
  obtain ⟨σ, H, ψ, ν, hσ, hσf, hH, hψ, hHF, hconj, hν⟩ :=
    hf.exists_volume_extension_preserving_annulus_rims hends hF hFrim'
  refine ⟨e, H, σ, ψ, ν, he, hed, he1, hH, hσ, hσf, hψ, hconj, ?_, ?_, ?_, hν⟩
  · have hsub : f '' ((Icc (0 : ℝ) (1 / 2) ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1) ⊆
        f '' ((Icc (0 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1) :=
      image_mono (prod_mono_left (prod_mono_left
        (Icc_subset_Icc le_rfl (by norm_num))))
    exact (hHF.mono hsub).image_eq.trans (hAN ▸ hFN)
  · have hsub : f '' ((Icc (1 / 2 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1) ⊆
        f '' ((Icc (0 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1) :=
      image_mono (prod_mono_left (prod_mono_left
        (Icc_subset_Icc (by norm_num) le_rfl)))
    exact (hHF.mono hsub).image_eq.trans (hAP ▸ hFP)
  · intro t ht s hs
    have htI : t ∈ Icc (-1 : ℝ) 1 :=
      Icc_subset_Icc (neg_le_neg he1) he1 ht
    have hloop := stdTriangleLoop_image.subset (mem_image_of_mem stdTriangleLoop hs)
    rw [← hφf t htI s hs]
    exact (hHF (hφ.bijOn.mapsTo ⟨hloop, htI⟩)).trans
      (hmatch (stdTriangleLoop s) hloop t ht)
end

section
open Set

theorem image_rectangle_region_of_circle_product_conjugacy
    {E : Type*} {f : (ℝ × ℝ) × ℝ → E} {σ : ((Fin 3 → ℝ) × ℝ) × ℝ → E}
    {H : E → E} {ψ : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) × ℝ}
    (hσf : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      σ ((stdTriangleLoop t, u), v) = f ((u, v), t))
    (hconj : ∀ z ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      H (σ (z, v)) = σ (ψ z, v))
    {K V : Set ℝ} (hK : K ⊆ Icc (0 : ℝ) 1) (hV : V ⊆ Icc (0 : ℝ) 1)
    (hψK : ψ '' (stdSimplexBoundary 2 ×ˢ K) = stdSimplexBoundary 2 ×ˢ K) :
    H '' (f '' ((K ×ˢ V) ×ˢ Icc (0 : ℝ) 1)) =
      f '' ((K ×ˢ V) ×ˢ Icc (0 : ℝ) 1) := by
  have heq : σ '' ((stdSimplexBoundary 2 ×ˢ K) ×ˢ V) =
      f '' ((K ×ˢ V) ×ˢ Icc (0 : ℝ) 1) := by
    apply Subset.antisymm
    · rintro y ⟨⟨⟨z, u⟩, v⟩, ⟨⟨hz, hu⟩, hv⟩, rfl⟩
      obtain ⟨t, ht, rfl⟩ := stdTriangleLoop_image.symm.subset hz
      exact ⟨((u, v), t), ⟨⟨hu, hv⟩, ht⟩, (hσf u (hK hu) v (hV hv) t ht).symm⟩
    · rintro y ⟨⟨⟨u, v⟩, t⟩, ⟨⟨hu, hv⟩, ht⟩, rfl⟩
      exact ⟨((stdTriangleLoop t, u), v),
        ⟨⟨stdTriangleLoop_image.subset (mem_image_of_mem stdTriangleLoop ht), hu⟩, hv⟩,
        hσf u (hK hu) v (hV hv) t ht⟩
  have hEq : EqOn (H ∘ σ) (σ ∘ Prod.map ψ id)
      ((stdSimplexBoundary 2 ×ˢ K) ×ˢ V) := fun z hz =>
    hconj z.1 ⟨hz.1.1, hK hz.1.2⟩ z.2 (hV hz.2)
  rw [← heq, ← image_comp, hEq.image_eq, image_comp, prodMap_image_prod, hψK, image_id]

theorem image_square_face_eq_of_annulus_product_conjugacy
    {E : Type*} {f : (ℝ × ℝ) × ℝ → E} {σ : ((Fin 3 → ℝ) × ℝ) × ℝ → E}
    {H : E → E} {ψ : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) × ℝ}
    (hσf : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      σ ((stdTriangleLoop t, u), v) = f ((u, v), t))
    (hconj : ∀ z ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      H (σ (z, v)) = σ (ψ z, v))
    (hψ : ψ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) =
      stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
    (hψrim : ∀ r ∈ ({0, 1} : Set ℝ),
      ψ '' (stdSimplexBoundary 2 ×ˢ {r}) = stdSimplexBoundary 2 ×ˢ {r})
    {K : Set ℝ} (hK : K ⊆ Icc (0 : ℝ) 1)
    (hψK : ψ '' (stdSimplexBoundary 2 ×ˢ K) = stdSimplexBoundary 2 ×ˢ K)
    {B : Set (ℝ × ℝ)} (hB : B ⊆ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hbottom : B ∩ (Icc (0 : ℝ) 1 ×ˢ {0}) = K ×ˢ {0})
    (htop : Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ)} ⊆ B ∨
      Disjoint B (Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ)})) :
    H '' (f '' (B ×ˢ Icc (0 : ℝ) 1)) = f '' (B ×ˢ Icc (0 : ℝ) 1) := by
  let I := Icc (0 : ℝ) 1
  have hsingle (r : ℝ) (hr : r ∈ ({0, 1} : Set ℝ)) : {r} ⊆ I := by
    apply singleton_subset_iff.mpr
    rcases hr with rfl | rfl <;> norm_num [I]
  have hbottom' : H '' (f '' ((B ∩ (I ×ˢ {0})) ×ˢ I)) =
      f '' ((B ∩ (I ×ˢ {0})) ×ˢ I) := by
    rw [hbottom]
    exact image_rectangle_region_of_circle_product_conjugacy hσf hconj hK
      (hsingle 0 (by simp)) hψK
  have htop' : H '' (f '' ((B ∩ (I ×ˢ {1})) ×ˢ I)) =
      f '' ((B ∩ (I ×ˢ {1})) ×ˢ I) := by
    rcases htop with htop | htop
    · rw [inter_eq_right.mpr htop]
      exact image_rectangle_region_of_circle_product_conjugacy hσf hconj Subset.rfl
        (hsingle 1 (by simp)) hψ
    · rw [disjoint_iff_inter_eq_empty.mp htop, empty_prod, image_empty, image_empty]
  have hvertical (r : ℝ) (hr : r ∈ ({0, 1} : Set ℝ)) :
      H '' (f '' ((B ∩ ({r} ×ˢ I)) ×ˢ I)) = f '' ((B ∩ ({r} ×ˢ I)) ×ˢ I) := by
    let V := {v ∈ I | (r, v) ∈ B}
    have heq : B ∩ ({r} ×ˢ I) = {r} ×ˢ V := by
      ext p
      constructor
      · rintro ⟨hpB, hp⟩
        exact ⟨hp.1, hp.2, (show p.1 = r from hp.1) ▸ hpB⟩
      · rintro ⟨hp, hv, hB⟩
        have heq : (r, p.2) = p := Prod.ext (show r = p.1 from hp.symm) rfl
        exact ⟨heq ▸ hB, hp, hv⟩
    rw [heq]
    exact image_rectangle_region_of_circle_product_conjugacy hσf hconj (hsingle r hr)
      (fun _ hv => hv.1) (hψrim r hr)
  have hcover : B = (B ∩ (I ×ˢ {0})) ∪ (B ∩ (I ×ˢ {1})) ∪
      (B ∩ ({0} ×ˢ I)) ∪ (B ∩ ({1} ×ˢ I)) := by
    apply Subset.antisymm
    · intro p hp
      have hpf := hB hp
      rw [frontier_prod_eq, isClosed_Icc.closure_eq,
        frontier_Icc (zero_le_one' ℝ)] at hpf
      rcases hpf with ⟨ht, hr⟩ | ⟨hr, ht⟩
      · rcases hr with hr | hr
        · exact Or.inl (Or.inl (Or.inl ⟨hp, ht, hr⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hp, ht, hr⟩))
      · rcases hr with hr | hr
        · exact Or.inl (Or.inr ⟨hp, hr, ht⟩)
        · exact Or.inr ⟨hp, hr, ht⟩
    · exact union_subset (union_subset (union_subset inter_subset_left inter_subset_left)
        inter_subset_left) inter_subset_left
  change H '' (f '' (B ×ˢ I)) = f '' (B ×ˢ I)
  conv_lhs => rw [hcover]
  simp only [union_prod, image_union, hbottom', htop', hvertical 0 (by simp),
    hvertical 1 (by simp)]
  rw [← image_union, ← image_union, ← image_union, ← union_prod, ← union_prod,
    ← union_prod, ← hcover]
end

section
open Set

private theorem concat_with_half_images
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A B : Set E} {α β : ℝ → E}
    (hα : IsPLHomeomorphOn α (Icc 0 1) A) (hβ : IsPLHomeomorphOn β (Icc 0 1) B)
    (hjoin : β 0 = α 1) (hAB : A ∩ B = {α 1}) :
    ∃ γ : ℝ → E, IsPLHomeomorphOn γ (Icc 0 1) (A ∪ B) ∧
      γ 0 = α 0 ∧ γ (1 / 2) = α 1 ∧ γ 1 = β 1 ∧
      γ '' Icc (0 : ℝ) (1 / 2) = A ∧ γ '' Icc (1 / 2 : ℝ) 1 = B := by
  have h₀ := isPLHomeomorphOn_mul_add_Icc (two_pos : (0 : ℝ) < 2)
    (show (2 : ℝ) * 0 + 0 = 0 by ring) (show (2 : ℝ) * (1 / 2) + 0 = 1 by ring)
  have h₁ := isPLHomeomorphOn_mul_add_Icc (two_pos : (0 : ℝ) < 2)
    (show (2 : ℝ) * (1 / 2) + -1 = 0 by ring) (show (2 : ℝ) * 1 + -1 = 1 by ring)
  have hfirst := h₀.trans hα
  have hsecond := h₁.trans hβ
  have hinter : Icc (0 : ℝ) (1 / 2) ∩ Icc (1 / 2) 1 = {1 / 2} := by
    ext t
    simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨-, h₀⟩, h₁, -⟩
      exact le_antisymm h₀ h₁
    · rintro rfl
      norm_num
  obtain ⟨γ, hγ, hleft, hright⟩ := exists_isPLHomeomorphOn_union
    isHPolytope_Icc.isPolyhedron isHPolytope_Icc.isPolyhedron hfirst hsecond
    (by
      rw [hinter]
      rintro t rfl
      simpa using hjoin.symm)
    (by
      rw [hinter, hAB]
      rintro y rfl
      exact ⟨1 / 2, rfl, by norm_num⟩)
  rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at hγ
  refine ⟨γ, hγ, ?_, ?_, ?_, hleft.image_eq.trans hfirst.image_eq,
    hright.image_eq.trans hsecond.image_eq⟩
  · simpa using hleft (by norm_num : (0 : ℝ) ∈ Icc 0 (1 / 2))
  · simpa using hleft (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 (1 / 2))
  · have h := hright (by norm_num : (1 : ℝ) ∈ Icc (1 / 2) 1)
    norm_num [Function.comp_apply] at h
    exact h

theorem exists_seam_arc_and_disjoint_compensation_arc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A B : Set E} {δ ε : ℝ → E}
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) A) (hε : IsPLHomeomorphOn ε (Icc 0 1) B)
    (hεzero : ε 0 = δ 0) (hεone : ε 1 = δ 1) (hAB : A ∩ B = {δ 0, δ 1}) :
    ∃ γ : ℝ → E,
      IsPLHomeomorphOn γ (Icc 0 1) (ε '' Icc (0 : ℝ) (1 / 4) ∪ δ '' Icc (0 : ℝ) (1 / 4)) ∧
      γ 0 = ε (1 / 4) ∧ γ (1 / 2) = δ 0 ∧ γ 1 = δ (1 / 4) ∧
      γ '' Icc (0 : ℝ) (1 / 2) = ε '' Icc (0 : ℝ) (1 / 4) ∧
      γ '' Icc (1 / 2 : ℝ) 1 = δ '' Icc (0 : ℝ) (1 / 4) ∧
      Disjoint (γ '' Icc (0 : ℝ) 1) (δ '' Icc (1 / 2 : ℝ) (3 / 4)) ∧
      δ 1 ∉ γ '' Icc (0 : ℝ) 1 ∧
      Disjoint (δ '' Icc (1 / 2 : ℝ) (3 / 4)) ({δ 0, δ 1} : Set E) := by
  have hδs := isPLHomeomorphOn_comp_mul_add_Icc hδ (a := 0) (b := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have hεs := isPLHomeomorphOn_comp_mul_add_Icc hε (a := 0) (b := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have hδin {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 4)) : t ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [ht.1, ht.2]
  have hδmid {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) (3 / 4)) : t ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [ht.1, ht.2]
  have hcross {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
      (heq : ε s = δ t) : t = 0 ∨ t = 1 := by
    have hm := hAB.subset ⟨hδ.bijOn.mapsTo ht, heq ▸ hε.bijOn.mapsTo hs⟩
    rcases hm with h | h
    · exact Or.inl (hδ.bijOn.injOn ht (by norm_num) h)
    · exact Or.inr (hδ.bijOn.injOn ht (by norm_num) h)
  have hinter : ε '' Icc (0 : ℝ) (1 / 4) ∩ δ '' Icc (0 : ℝ) (1 / 4) = {δ 0} := by
    apply Subset.antisymm
    · rintro z ⟨⟨s, hs, rfl⟩, t, ht, heq⟩
      rcases hcross (hδin hs) (hδin ht) heq.symm with h | h
      · exact heq.symm.trans (congrArg δ h)
      · linarith [ht.2]
    · rintro z rfl
      exact ⟨⟨0, by norm_num, hεzero⟩, ⟨0, by norm_num, rfl⟩⟩
  obtain ⟨γ, hγ, hγzero, hγmid, hγone, hγleft, hγright⟩ := concat_with_half_images
    (isPLHomeomorphOn_comp_one_sub hεs) hδs (by simpa using hεzero.symm)
    (by simpa [hεzero] using hinter)
  refine ⟨γ, hγ, ?_, ?_, ?_, hγleft, hγright, ?_, ?_, ?_⟩
  · simpa using hγzero
  · simpa [hεzero] using hγmid
  · simpa using hγone
  · rw [hγ.image_eq]
    apply disjoint_left.mpr
    rintro z (hz | hz) ⟨t, ht, rfl⟩
    · obtain ⟨s, hs, heq⟩ := hz
      rcases hcross (hδin hs) (hδmid ht) heq with h | h <;> linarith [ht.1, ht.2]
    · obtain ⟨s, hs, heq⟩ := hz
      have he := hδ.bijOn.injOn (hδin hs) (hδmid ht) heq
      linarith [hs.2, ht.1]
  · rw [hγ.image_eq]
    rintro (⟨t, ht, heq⟩ | ⟨t, ht, heq⟩)
    · have he := hε.bijOn.injOn (hδin ht) (by norm_num) (heq.trans hεone.symm)
      linarith [ht.2]
    · have he := hδ.bijOn.injOn (hδin ht) (by norm_num) heq
      linarith [ht.2]
  · apply disjoint_left.mpr
    rintro z ⟨t, ht, rfl⟩ (h | h)
    · have he := hδ.bijOn.injOn (hδmid ht) (by norm_num) h
      linarith [ht.1]
    · have he := hδ.bijOn.injOn (hδmid ht) (by norm_num) h
      linarith [ht.2]
end

section
open Set Topology

private theorem square_frontier_mem {p : ℝ × ℝ} :
    p ∈ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ↔
      (p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ ({0, 1} : Set ℝ)) ∨
        (p.1 ∈ ({0, 1} : Set ℝ) ∧ p.2 ∈ Icc (0 : ℝ) 1) := by
  rw [frontier_prod_eq, isClosed_Icc.closure_eq, frontier_Icc (zero_le_one' ℝ)]
  rfl

theorem IsPLHomeomorphOn.image_vertical_subarc_mem_nhdsWithin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {θ : ℝ × ℝ → E} {P B : Set E}
    (hθ : IsPLHomeomorphOn θ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) P)
    (hB : θ '' frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = B)
    {r s a b : ℝ} (hr : r ∈ ({0, 1} : Set ℝ)) (has : a < s) (hsb : s < b)
    (ha : 0 ≤ a) (hb : b ≤ 1) :
    θ '' ({r} ×ˢ Icc a b) ∈ 𝓝[B] (θ (r, s)) := by
  let Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let τ := Function.invFunOn θ Q
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨ha.trans has.le, hsb.le.trans hb⟩
  have hrI : r ∈ Icc (0 : ℝ) 1 := by rcases hr with rfl | rfl <;> norm_num
  have hleft : τ (θ (r, s)) = (r, s) := hθ.bijOn.invOn_invFunOn.1 ⟨hrI, hs⟩
  have hBP : B ⊆ P := by
    rw [← hB]
    exact (image_mono isPLBall_unit_square.isPolyhedron.isClosed.frontier_subset).trans
      hθ.image_eq.subset
  have hyp : θ (r, s) ∈ B := hB.subset ⟨(r, s), square_frontier_mem.mpr (Or.inr ⟨hr, hs⟩), rfl⟩
  have hcont := (hθ.symm.isPiecewiseAffineOn.continuousOn.mono hBP) _ hyp
  have hopen : IsOpen {p : ℝ × ℝ | |p.1 - r| < 1 / 2 ∧ p.2 ∈ Ioo a b} :=
    (isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const))
      continuous_const).inter (isOpen_Ioo.preimage continuous_snd)
  have hmem : τ (θ (r, s)) ∈ {p : ℝ × ℝ | |p.1 - r| < 1 / 2 ∧ p.2 ∈ Ioo a b} := by
    rw [hleft]
    exact ⟨by norm_num, has, hsb⟩
  filter_upwards [hcont.preimage_mem_nhdsWithin (hopen.mem_nhds hmem),
    self_mem_nhdsWithin] with y hy hyB
  obtain ⟨p, hp, rfl⟩ := hB.symm.subset hyB
  have hpQ : p ∈ Q := isPLBall_unit_square.isPolyhedron.isClosed.frontier_subset hp
  change |(τ (θ p)).1 - r| < 1 / 2 ∧ (τ (θ p)).2 ∈ Ioo a b at hy
  have hpInv : τ (θ p) = p := hθ.bijOn.invOn_invFunOn.1 hpQ
  rw [hpInv] at hy
  have hpedge : p.1 ∈ ({0, 1} : Set ℝ) := by
    rcases square_frontier_mem.mp hp with h | h
    · rcases h.2 with hzero | hone
      · have he : p.2 = 0 := hzero
        linarith [hy.2.1]
      · have he : p.2 = 1 := hone
        linarith [hy.2.2]
    · exact h.1
  have hpr : p.1 = r := by
    rcases hpedge with hpzero | hpone <;> rcases hr with hrzero | hrone
    · exact hpzero.trans hrzero.symm
    · have he : p.1 - r = -1 := by rw [hpzero, hrone]; norm_num
      rw [he] at hy
      norm_num at hy
    · have he : p.1 - r = 1 := by rw [hpone, hrzero]; norm_num
      rw [he] at hy
      norm_num at hy
    · exact hpone.trans hrone.symm
  exact ⟨p, ⟨hpr, hy.2.1.le, hy.2.2.le⟩, rfl⟩

theorem IsPLHomeomorphOn.image_horizontal_subarc_mem_nhdsWithin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {θ : ℝ × ℝ → E} {P B : Set E}
    (hθ : IsPLHomeomorphOn θ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) P)
    (hB : θ '' frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = B)
    {r s a b : ℝ} (hr : r ∈ ({0, 1} : Set ℝ)) (has : a < s) (hsb : s < b)
    (ha : 0 ≤ a) (hb : b ≤ 1) :
    θ '' (Icc a b ×ˢ {r}) ∈ 𝓝[B] (θ (s, r)) := by
  have hswap : IsPLHomeomorphOn (Prod.swap : ℝ × ℝ → ℝ × ℝ)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
      isPLBall_unit_square.isPolyhedron
      (isPiecewiseAffineOn_of_affine_of_isHPolytope
        (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap.toAffineMap
        (isHPolytope_Icc.prod isHPolytope_Icc))
      ⟨fun _ hp => ⟨hp.2, hp.1⟩, Prod.swap_injective.injOn,
        fun p hp => ⟨p.swap, ⟨hp.2, hp.1⟩, Prod.swap_swap p⟩⟩
  have hswapFront : Prod.swap '' frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =
      frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hswap.image_frontier rfl isPLBall_unit_square.isPolyhedron.isClosed
      isPLBall_unit_square.isPolyhedron.isClosed
  have hB' : (θ ∘ Prod.swap) '' frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = B := by
    rw [image_comp, hswapFront, hB]
  have h := (hswap.trans hθ).image_vertical_subarc_mem_nhdsWithin hB' hr has hsb ha hb
  change (θ ∘ Prod.swap) '' ({r} ×ˢ Icc a b) ∈ 𝓝[B] (θ (s, r)) at h
  simpa only [image_comp, image_swap_prod] using h

open Classical in
theorem exists_square_chart_of_two_boundary_arcs
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLBall 2 K.space)
    {A B : Set E} {δ ε : ℝ → E}
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) A) (hε : IsPLHomeomorphOn ε (Icc 0 1) B)
    (hεzero : ε 0 = δ 0) (hεone : ε 1 = δ 1)
    (hcover : A ∪ B = (boundaryComplex 2 K).space) (hAB : A ∩ B = {δ 0, δ 1}) :
    ∃ (θ : ℝ × ℝ → E) (r s : ℝ),
      IsPLHomeomorphOn θ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) K.space ∧
      θ (1 / 2, 0) = δ 0 ∧
      θ '' (Icc (0 : ℝ) 1 ×ˢ {0}) =
        ε '' Icc (0 : ℝ) (1 / 4) ∪ δ '' Icc (0 : ℝ) (1 / 4) ∧
      θ '' (Icc (0 : ℝ) (1 / 2) ×ˢ {0}) = ε '' Icc (0 : ℝ) (1 / 4) ∧
      θ '' (Icc (1 / 2 : ℝ) 1 ×ˢ {0}) = δ '' Icc (0 : ℝ) (1 / 4) ∧
      θ '' (Icc (0 : ℝ) 1 ×ˢ {1}) = δ '' Icc (1 / 2 : ℝ) (3 / 4) ∧
      Disjoint (θ '' (Icc (0 : ℝ) 1 ×ˢ {1})) ({δ 0, δ 1} : Set E) ∧
      θ '' (Icc (1 / 4 : ℝ) (3 / 4) ×ˢ {0}) ∈
        𝓝[(boundaryComplex 2 K).space] (δ 0) ∧
      r ∈ ({0, 1} : Set ℝ) ∧ s ∈ Ioo (0 : ℝ) 1 ∧ θ (r, s) = δ 1 ∧
      θ '' ({r} ×ˢ Icc (s / 2) ((s + 1) / 2)) ∈
        𝓝[(boundaryComplex 2 K).space] (δ 1) := by
  obtain ⟨γ, hγ, -, hγmid, -, hγleft, hγright, hdis, hybot, hdisEnds⟩ :=
    exists_seam_arc_and_disjoint_compensation_arc hδ hε hεzero hεone hAB
  have hAK : A ⊆ (boundaryComplex 2 K).space := hcover ▸ subset_union_left
  have hBK : B ⊆ (boundaryComplex 2 K).space := hcover ▸ subset_union_right
  have hsmall : Icc (0 : ℝ) (1 / 4) ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hmid : Icc (1 / 2 : ℝ) (3 / 4) ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hfirst : γ '' Icc (0 : ℝ) 1 ⊆ (boundaryComplex 2 K).space := by
    rw [hγ.image_eq]
    exact union_subset ((image_mono hsmall).trans (hε.image_eq.subset.trans hBK))
      ((image_mono hsmall).trans (hδ.image_eq.subset.trans hAK))
  have hlast : δ '' Icc (1 / 2 : ℝ) (3 / 4) ⊆ (boundaryComplex 2 K).space :=
    (image_mono hmid).trans (hδ.image_eq.subset.trans hAK)
  have hlastBall : IsPLBall 1 (δ '' Icc (1 / 2 : ℝ) (3 / 4)) :=
    (isPLBall_Icc (by norm_num : (1 / 2 : ℝ) < 3 / 4)).of_isPLHomeomorphOn
      (hδ.restrict isHPolytope_Icc.isPolyhedron hmid)
  obtain ⟨θ, hθ, hbottom, htop⟩ := exists_isPLHomeomorphOn_rectangle_map_ends
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) K hK
    hfirst hlastBall hlast hdis (by rw [hγ.image_eq]; exact hγ)
  have hbottomImage : θ '' (Icc (0 : ℝ) 1 ×ˢ {0}) = γ '' Icc (0 : ℝ) 1 := by
    rw [prod_singleton, image_image]
    exact image_congr hbottom
  have hbottomSub (I : Set ℝ) (hI : I ⊆ Icc (0 : ℝ) 1) :
      θ '' (I ×ˢ {0}) = γ '' I := by
    rw [prod_singleton, image_image]
    exact image_congr (fun t ht => hbottom t (hI ht))
  have hbd : θ '' frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =
      (boundaryComplex 2 K).space := by
    obtain ⟨q, hq⟩ := isPLBall_unit_square
    rw [← hq.image_stdSimplexBoundary_eq_frontier_real_prod, ← image_comp]
    exact (hq.trans hθ).image_stdSimplexBoundary_eq_boundaryComplex K rfl
  have hyK := hAK (hδ.bijOn.mapsTo (show (1 : ℝ) ∈ Icc 0 1 by norm_num))
  obtain ⟨p, hp, hpY⟩ := hbd.symm.subset hyK
  have hpQ := isPLBall_unit_square.isPolyhedron.isClosed.frontier_subset hp
  have hpzero : p.2 ≠ 0 := by
    intro h
    apply hybot
    rw [← hbottomImage]
    exact ⟨p, ⟨hpQ.1, h⟩, hpY⟩
  have hpone : p.2 ≠ 1 := by
    intro h
    apply (disjoint_left.mp hdisEnds) ?_ (by simp : δ 1 ∈ ({δ 0, δ 1} : Set E))
    rw [← htop]
    exact ⟨p, ⟨hpQ.1, h⟩, hpY⟩
  have hs : p.2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hpQ.2.1 hpzero.symm, lt_of_le_of_ne hpQ.2.2 hpone⟩
  have hr : p.1 ∈ ({0, 1} : Set ℝ) := by
    rcases square_frontier_mem.mp hp with h | h
    · exact False.elim (h.2.elim hpzero hpone)
    · exact h.1
  have hcore : θ (1 / 2, 0) = δ 0 := (hbottom _ (by norm_num)).trans hγmid
  refine ⟨θ, p.1, p.2, hθ, hcore, hbottomImage.trans hγ.image_eq,
    (hbottomSub _ (Icc_subset_Icc le_rfl (by norm_num))).trans hγleft,
    (hbottomSub _ (Icc_subset_Icc (by norm_num) le_rfl)).trans hγright, htop,
    htop.symm ▸ hdisEnds, ?_, hr, hs, hpY, ?_⟩
  · rw [← hcore]
    exact hθ.image_horizontal_subarc_mem_nhdsWithin hbd (by simp) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · rw [← hpY]
    exact hθ.image_vertical_subarc_mem_nhdsWithin hbd hr (by linarith [hs.1])
      (by linarith [hs.2]) (by linarith [hs.1]) (by linarith [hs.2])
end

section
open Set

theorem image_eq_of_injective_conjugacy
    {A B : Type*} {S T : Set A} {φ : A → B} {ψ : A → A} {H : B → B}
    (hTS : T ⊆ S) (hφ : InjOn φ S) (hψ : MapsTo ψ S S)
    (hconj : ∀ x ∈ S, H (φ x) = φ (ψ x))
    (hH : H '' (φ '' T) = φ '' T) : ψ '' T = T := by
  apply (hφ.image_eq_image_iff (fun _ hx => by
    obtain ⟨x, hx, rfl⟩ := hx
    exact hψ (hTS hx)) hTS).mp
  rw [← image_comp, ← EqOn.image_eq (show EqOn (H ∘ φ) (φ ∘ ψ) T from
    fun x hx => hconj x (hTS hx)), image_comp, hH]

theorem IsPLHomeomorphOn.image_circle_region_of_preserved_bottom_annulus
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (ℝ × ℝ) × ℝ → E} {R : Set E} {σ : ((Fin 3 → ℝ) × ℝ) × ℝ → E}
    (hσ : IsPLHomeomorphOn σ
      ((stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) R)
    (hσf : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      σ ((stdTriangleLoop t, u), v) = f ((u, v), t))
    {H : E → E} {ψ : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) × ℝ}
    (hψ : IsPLHomeomorphOn ψ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
      (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hconj : ∀ z ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      H (σ (z, v)) = σ (ψ z, v))
    {K : Set ℝ} (hK : K ⊆ Icc (0 : ℝ) 1)
    (hH : H '' (f '' ((K ×ˢ {(0 : ℝ)}) ×ˢ Icc (0 : ℝ) 1)) =
      f '' ((K ×ˢ {(0 : ℝ)}) ×ˢ Icc (0 : ℝ) 1)) :
    ψ '' (stdSimplexBoundary 2 ×ˢ K) = stdSimplexBoundary 2 ×ˢ K := by
  let κ : (Fin 3 → ℝ) × ℝ → E := fun z => σ (z, 0)
  have hκ : InjOn κ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    exact congrArg Prod.fst (hσ.bijOn.injOn ⟨hx, by norm_num⟩ ⟨hy, by norm_num⟩ hxy)
  have heq : κ '' (stdSimplexBoundary 2 ×ˢ K) =
      f '' ((K ×ˢ {(0 : ℝ)}) ×ˢ Icc (0 : ℝ) 1) := by
    apply Subset.antisymm
    · rintro y ⟨⟨z, u⟩, ⟨hz, hu⟩, rfl⟩
      obtain ⟨t, ht, rfl⟩ := stdTriangleLoop_image.symm.subset hz
      exact ⟨((u, 0), t), ⟨⟨hu, rfl⟩, ht⟩,
        (hσf u (hK hu) 0 (by norm_num) t ht).symm⟩
    · rintro y ⟨⟨⟨u, v⟩, t⟩, ⟨⟨hu, hv⟩, ht⟩, rfl⟩
      change v = 0 at hv
      subst v
      exact ⟨(stdTriangleLoop t, u),
        ⟨stdTriangleLoop_image.subset (mem_image_of_mem stdTriangleLoop ht), hu⟩,
        hσf u (hK hu) 0 (by norm_num) t ht⟩
  apply image_eq_of_injective_conjugacy (prod_mono_right hK) hκ hψ.bijOn.mapsTo
    (fun x hx => hconj x hx 0 (by norm_num))
  rwa [heq]
end

section
open Set

theorem inter_initial_arcs_of_common_ends
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ ε : ℝ → E} {A B : Set E}
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) A) (hε : IsPLHomeomorphOn ε (Icc 0 1) B)
    (hεzero : ε 0 = δ 0) (hεone : ε 1 = δ 1) (hAB : A ∩ B = {δ 0, δ 1}) :
    (ε '' Icc (0 : ℝ) (1 / 4) ∪ δ '' Icc (0 : ℝ) (1 / 4)) ∩ A =
      δ '' Icc (0 : ℝ) (1 / 4) ∧
    (ε '' Icc (0 : ℝ) (1 / 4) ∪ δ '' Icc (0 : ℝ) (1 / 4)) ∩ B =
      ε '' Icc (0 : ℝ) (1 / 4) ∧
    Disjoint (δ '' Icc (1 / 2 : ℝ) (3 / 4)) B := by
  have hs : Icc (0 : ℝ) (1 / 4) ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hz : (0 : ℝ) ∈ Icc 0 (1 / 4) := by norm_num
  have ho : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  have hzI : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have hδs := (image_mono hs).trans hδ.image_eq.subset
  have hεs := (image_mono hs).trans hε.image_eq.subset
  refine ⟨Subset.antisymm ?_ (fun x hx => ⟨Or.inr hx, hδs hx⟩),
    Subset.antisymm ?_ (fun x hx => ⟨Or.inl hx, hεs hx⟩), ?_⟩
  · rintro x ⟨hx | hx, hxA⟩
    · have he := hAB.subset ⟨hxA, hεs hx⟩
      rcases he with he | he
      · exact he.symm ▸ mem_image_of_mem δ hz
      · obtain ⟨t, ht, htε⟩ := hx
        have hti := hε.bijOn.injOn (hs ht) ho (htε.trans (he.trans hεone.symm))
        linarith [ht.2]
    · exact hx
  · rintro x ⟨hx | hx, hxB⟩
    · exact hx
    · have he := hAB.subset ⟨hδs hx, hxB⟩
      rcases he with he | he
      · exact (he.trans hεzero.symm).symm ▸ mem_image_of_mem ε hz
      · obtain ⟨t, ht, htδ⟩ := hx
        have hti := hδ.bijOn.injOn (hs ht) ho (htδ.trans he)
        linarith [ht.2]
  · apply disjoint_left.mpr
    rintro x ⟨t, ht, rfl⟩ hxB
    have htI : t ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [ht.1, ht.2]
    have he := hAB.subset ⟨hδ.bijOn.mapsTo htI, hxB⟩
    rcases he with he | he
    · have hti := hδ.bijOn.injOn htI hzI he
      linarith [ht.1]
    · have hti := hδ.bijOn.injOn htI ho he
      linarith [ht.2]
end

section
open Set

theorem IsPLHomeomorphOn.seam_face_coordinates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℝ × ℝ → E} {P A B : Set E} {δ ε : ℝ → E}
    (hθ : IsPLHomeomorphOn θ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) P)
    (hθbd : θ '' frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = A ∪ B)
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) A) (hε : IsPLHomeomorphOn ε (Icc 0 1) B)
    (hεzero : ε 0 = δ 0) (hεone : ε 1 = δ 1) (hAB : A ∩ B = {δ 0, δ 1})
    (hbottom : θ '' (Icc (0 : ℝ) 1 ×ˢ {0}) =
      ε '' Icc (0 : ℝ) (1 / 4) ∪ δ '' Icc (0 : ℝ) (1 / 4))
    (hleft : θ '' (Icc (0 : ℝ) (1 / 2) ×ˢ {0}) = ε '' Icc (0 : ℝ) (1 / 4))
    (hright : θ '' (Icc (1 / 2 : ℝ) 1 ×ˢ {0}) = δ '' Icc (0 : ℝ) (1 / 4))
    (htop : θ '' (Icc (0 : ℝ) 1 ×ˢ {1}) = δ '' Icc (1 / 2 : ℝ) (3 / 4)) :
    let U := frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ θ ⁻¹' A
    let V := frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ θ ⁻¹' B
    θ '' U = A ∧ θ '' V = B ∧
      U ∩ (Icc (0 : ℝ) 1 ×ˢ {0}) = Icc (1 / 2 : ℝ) 1 ×ˢ {0} ∧
      V ∩ (Icc (0 : ℝ) 1 ×ˢ {0}) = Icc (0 : ℝ) (1 / 2) ×ˢ {0} ∧
      Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ)} ⊆ U ∧
      Disjoint V (Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ)}) := by
  let I := Icc (0 : ℝ) 1
  let Q := I ×ˢ I
  let U := frontier Q ∩ θ ⁻¹' A
  let V := frontier Q ∩ θ ⁻¹' B
  change θ '' U = A ∧ θ '' V = B ∧
    U ∩ (I ×ˢ {0}) = Icc (1 / 2 : ℝ) 1 ×ˢ {0} ∧
    V ∩ (I ×ˢ {0}) = Icc (0 : ℝ) (1 / 2) ×ˢ {0} ∧
    I ×ˢ {(1 : ℝ)} ⊆ U ∧ Disjoint V (I ×ˢ {(1 : ℝ)})
  obtain ⟨hA, hB, hdis⟩ := inter_initial_arcs_of_common_ends hδ hε hεzero hεone hAB
  have hrim (r : ℝ) (hr : r ∈ ({0, 1} : Set ℝ)) : I ×ˢ {r} ⊆ frontier Q := by
    intro p hp
    change p ∈ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    rw [frontier_prod_eq, isClosed_Icc.closure_eq, frontier_Icc (zero_le_one' ℝ)]
    exact Or.inl ⟨hp.1, hp.2.symm ▸ hr⟩
  have hfront : frontier Q ⊆ Q :=
    (isClosed_Icc.prod isClosed_Icc).frontier_subset
  have hhalf {C : Set E} {T : Set (ℝ × ℝ)} (hT : T ⊆ I ×ˢ {(0 : ℝ)})
      (himage : θ '' T = θ '' (I ×ˢ {(0 : ℝ)}) ∩ C) :
      (frontier Q ∩ θ ⁻¹' C) ∩ (I ×ˢ {(0 : ℝ)}) = T := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨y, hy, hyx⟩ := himage.symm.subset ⟨⟨x, hx.2, rfl⟩, hx.1.2⟩
      have heq := hθ.bijOn.injOn (hfront (hrim 0 (by simp) (hT hy)))
        (hfront hx.1.1) hyx
      exact heq ▸ hy
    · intro x hx
      exact ⟨⟨hrim 0 (by simp) (hT hx), (himage.subset ⟨x, hx, rfl⟩).2⟩, hT hx⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change θ '' (frontier Q ∩ θ ⁻¹' A) = A
    rw [image_inter_preimage, hθbd]
    exact inter_eq_right.mpr subset_union_left
  · change θ '' (frontier Q ∩ θ ⁻¹' B) = B
    rw [image_inter_preimage, hθbd]
    exact inter_eq_right.mpr subset_union_right
  · apply hhalf (prod_mono_left (Icc_subset_Icc (by norm_num) le_rfl))
    rw [hright, hbottom, hA]
  · apply hhalf (prod_mono_left (Icc_subset_Icc le_rfl (by norm_num)))
    rw [hleft, hbottom, hB]
  · intro x hx
    refine ⟨hrim 1 (by simp) hx, ?_⟩
    have hxδ := htop.subset ⟨x, hx, rfl⟩
    exact ((image_mono (Icc_subset_Icc (by norm_num) (by norm_num))).trans
      hδ.image_eq.subset) hxδ
  · apply disjoint_left.mpr
    intro x hxV hx
    exact disjoint_left.mp hdis (htop.subset ⟨x, hx, rfl⟩) hxV.2
end

section
open Set Filter
open scoped Topology

open Classical in
theorem IsCylindricalDiagram.exists_one_seam_volume_correction
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLBall 2 K.space)
    {A B : Set E} {δ ε : ℝ → E}
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) A) (hε : IsPLHomeomorphOn ε (Icc 0 1) B)
    (hεzero : ε 0 = δ 0) (hεone : ε 1 = δ 1)
    (hcover : A ∪ B = (boundaryComplex 2 K).space) (hAB : A ∩ B = {δ 0, δ 1})
    {g : E × ℝ → F} {R : Set F} (hg : IsCylindricalDiagram g K.space R)
    (hends : ∀ p ∈ K.space, g (p, 0) = g (p, 1))
    (L : Geometry.SimplicialComplex ℝ F) [Finite L.faces]
    (hL : IsCombinatorialManifoldWithBoundary 2 L)
    (hboundary : g '' ((boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1) = L.space)
    {d : ℝ} (hd : 0 < d) {ρ : (Fin 3 → ℝ) × ℝ → F} {W : Set F}
    (hρ : IsPLHomeomorphOn ρ (stdSimplexBoundary 2 ×ˢ Icc (-d) d) W)
    (hWL : W ⊆ L.space)
    (hzero : ∀ t ∈ Icc (0 : ℝ) 1, ρ (stdTriangleLoop t, 0) = g (δ 0, t))
    (hpos : ρ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) d) ⊆
      g '' (A ×ˢ Icc (0 : ℝ) 1))
    (hneg : ρ '' (stdSimplexBoundary 2 ×ˢ Icc (-d) 0) ⊆
      g '' (B ×ˢ Icc (0 : ℝ) 1)) :
    ∃ (θ : ℝ × ℝ → E) (r s e : ℝ) (H : F → F)
      (κ : (Fin 3 → ℝ) × E → F) (ν : (Fin 3 → ℝ) → (Fin 3 → ℝ)),
      IsPLHomeomorphOn θ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) K.space ∧
      θ (1 / 2, 0) = δ 0 ∧ r ∈ ({0, 1} : Set ℝ) ∧ s ∈ Ioo (0 : ℝ) 1 ∧
      θ (r, s) = δ 1 ∧
      θ '' ({r} ×ˢ Icc (s / 2) ((s + 1) / 2)) ∈
        𝓝[(boundaryComplex 2 K).space] (δ 1) ∧
      0 < e ∧ e ≤ d ∧ e ≤ 1 ∧ IsPLHomeomorphOn H R R ∧
      H '' (g '' (A ×ˢ Icc (0 : ℝ) 1)) = g '' (A ×ˢ Icc (0 : ℝ) 1) ∧
      H '' (g '' (B ×ˢ Icc (0 : ℝ) 1)) = g '' (B ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ p ∈ K.space, ∀ t ∈ Icc (0 : ℝ) 1, κ (stdTriangleLoop t, p) = g (p, t)) ∧
      (∀ z ∈ stdSimplexBoundary 2, ∀ t ∈ Icc (-e) e,
        H (κ (z, θ (t / 2 + 1 / 2, 0))) = ρ (z, t)) ∧
      IsPLHomeomorphOn ν (stdSimplexBoundary 2) (stdSimplexBoundary 2) ∧
      ∀ z ∈ stdSimplexBoundary 2,
        ∀ p ∈ θ '' ({r} ×ˢ Icc (s / 2) ((s + 1) / 2)),
          H (κ (z, p)) = κ (ν z, p) := by
  obtain ⟨θ, r, s, hθ, hθcore, hθbot, hθneg, hθpos, hθtop, -, -, hr, hs,
    hθother, hotherN⟩ := exists_square_chart_of_two_boundary_arcs K hK hδ hε hεzero hεone
      hcover hAB
  let Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hθbd : θ '' frontier Q = (boundaryComplex 2 K).space := by
    obtain ⟨q, hq⟩ := isPLBall_unit_square
    rw [← hq.image_stdSimplexBoundary_eq_frontier_real_prod, ← image_comp]
    exact (hq.trans hθ).image_stdSimplexBoundary_eq_boundaryComplex K rfl
  have hAbd : A ⊆ (boundaryComplex 2 K).space := hcover ▸ subset_union_left
  have hBbd : B ⊆ (boundaryComplex 2 K).space := hcover ▸ subset_union_right
  have hAK := hAbd.trans (boundaryComplex_space_subset 2 K)
  have hBK := hBbd.trans (boundaryComplex_space_subset 2 K)
  have hsmall : Icc (0 : ℝ) (1 / 4) ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hbotK : θ '' (Icc (0 : ℝ) 1 ×ˢ {0}) ⊆ K.space := by
    exact (image_mono (prod_mono_right (by norm_num : ({0} : Set ℝ) ⊆ Icc 0 1))).trans
      hθ.image_eq.subset
  have hbotbd : θ '' (Icc (0 : ℝ) 1 ×ˢ {0}) ⊆ (boundaryComplex 2 K).space := by
    rw [hθbot]
    exact union_subset ((image_mono hsmall).trans (hε.image_eq.subset.trans hBbd))
      ((image_mono hsmall).trans (hδ.image_eq.subset.trans hAbd))
  let f := g ∘ Prod.map θ id
  have hf : IsCylindricalDiagram f Q R := hg.precomp_base_equivalence hθ
  have hfends (p) (hp : p ∈ Q) : f (p, 0) = f (p, 1) :=
    hends (θ p) (hθ.bijOn.mapsTo hp)
  have himage (V : Set (ℝ × ℝ)) : f '' (V ×ˢ Icc (0 : ℝ) 1) =
      g '' ((θ '' V) ×ˢ Icc (0 : ℝ) 1) := by
    rw [show f = g ∘ Prod.map θ id from rfl, image_comp, prodMap_image_prod, image_id]
  have hAL : f '' ((Icc (0 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1) ⊆ L.space := by
    rw [himage]
    exact (image_mono (prod_mono_left hbotbd)).trans hboundary.subset
  obtain ⟨hbaseA, hbaseB, -⟩ := inter_initial_arcs_of_common_ends hδ hε
    hεzero hεone hAB
  have hAP : (f '' ((Icc (0 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1)) ∩
      (g '' (A ×ˢ Icc (0 : ℝ) 1)) =
        f '' ((Icc (1 / 2 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1) := by
    rw [himage, himage, hg.inter_images_base_regions hends hbotK hAK,
      hθbot, hθpos, hbaseA]
  have hAN : (f '' ((Icc (0 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1)) ∩
      (g '' (B ×ˢ Icc (0 : ℝ) 1)) =
        f '' ((Icc (0 : ℝ) (1 / 2) ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1) := by
    rw [himage, himage, hg.inter_images_base_regions hends hbotK hBK,
      hθbot, hθneg, hbaseB]
  obtain ⟨e, H, σ, ψ, ν, he, hed, he1, hH, hσ, hσf, hψ, hconj,
    hHneg, hHpos, hmatch, hν⟩ :=
    hf.exists_seam_volume_correction_of_surface_sides hfends L hL hAL hd hρ hWL
      (by
        intro t ht
        change ρ (stdTriangleLoop t, 0) = g (θ (1 / 2, 0), t)
        rw [hθcore]
        exact hzero t ht) hpos hneg hAP hAN
  have hleft : Icc (0 : ℝ) (1 / 2) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc le_rfl (by norm_num)
  have hright : Icc (1 / 2 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (by norm_num) le_rfl
  have hψneg := hσ.image_circle_region_of_preserved_bottom_annulus hσf hψ hconj
    hleft hHneg
  have hψpos := hσ.image_circle_region_of_preserved_bottom_annulus hσf hψ hconj
    hright hHpos
  have hψrim (q : ℝ) (hq : q ∈ ({0, 1} : Set ℝ)) :
      ψ '' (stdSimplexBoundary 2 ×ˢ {q}) = stdSimplexBoundary 2 ×ˢ {q} := by
    conv_lhs => rw [prod_singleton, image_image]
    calc
      (fun z => ψ (z, q)) '' stdSimplexBoundary 2 =
          (fun z => (ν q z, q)) '' stdSimplexBoundary 2 := image_congr (hν q hq).2.1
      _ = stdSimplexBoundary 2 ×ˢ {q} := by
        rw [show (fun z => (ν q z, q)) = (fun z => (z, q)) ∘ ν q from rfl,
          image_comp, (hν q hq).1.image_eq, ← prod_singleton]
  obtain ⟨hUA, hVB, hUbot, hVbot, hUtop, hVtop⟩ := hθ.seam_face_coordinates
    (hθbd.trans hcover.symm) hδ hε hεzero hεone hAB hθbot hθneg hθpos hθtop
  have hfaceA := image_square_face_eq_of_annulus_product_conjugacy hσf hconj
    hψ.image_eq hψrim hright hψpos inter_subset_left hUbot (Or.inl hUtop)
  have hfaceB := image_square_face_eq_of_annulus_product_conjugacy hσf hconj
    hψ.image_eq hψrim hleft hψneg inter_subset_left hVbot (Or.inr hVtop)
  rw [himage, hUA] at hfaceA
  rw [himage, hVB] at hfaceB
  let κ : (Fin 3 → ℝ) × E → F := fun z =>
    σ ((z.1, (Function.invFunOn θ Q z.2).1), (Function.invFunOn θ Q z.2).2)
  have hκθ (z : Fin 3 → ℝ) (p : ℝ × ℝ) (hp : p ∈ Q) :
      κ (z, θ p) = σ ((z, p.1), p.2) := by
    change σ ((z, (Function.invFunOn θ Q (θ p)).1),
      (Function.invFunOn θ Q (θ p)).2) = _
    rw [hθ.bijOn.invOn_invFunOn.1 hp]
  have hκg (p) (hp : p ∈ K.space) (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      κ (stdTriangleLoop t, p) = g (p, t) := by
    obtain ⟨q, hq, rfl⟩ := hθ.bijOn.surjOn hp
    rw [hκθ _ q hq, hσf q.1 hq.1 q.2 hq.2 t ht]
    rfl
  refine ⟨θ, r, s, e, H, κ, ν r, hθ, hθcore, hr, hs, hθother, hotherN,
    he, hed, he1, hH, ?_, ?_, hκg, ?_, (hν r hr).1, ?_⟩
  · exact hfaceA
  · exact hfaceB
  · intro z hz t ht
    obtain ⟨q, hq, rfl⟩ := stdTriangleLoop_image.symm.subset hz
    have hp : (t / 2 + 1 / 2, (0 : ℝ)) ∈ Q := by
      constructor
      · constructor <;> linarith [ht.1, ht.2, he1]
      · norm_num
    rw [hκg _ (hθ.bijOn.mapsTo hp) q hq]
    exact hmatch t ht q hq
  · intro z hz p hp
    obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ := hp
    have hur : u = r := hu
    subst u
    have hrI : r ∈ Icc (0 : ℝ) 1 := by rcases hr with rfl | rfl <;> norm_num
    have hvI : v ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [hv.1, hv.2, hs.1, hs.2]
    rw [hκθ z (r, v) ⟨hrI, hvI⟩, hκθ (ν r z) (r, v) ⟨hrI, hvI⟩]
    exact (hν r hr).2.2 z hz v hvI
end

section
open Set Topology

open Classical in
theorem IsCylindricalDiagram.exists_paired_seam_volume_correction
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLBall 2 K.space)
    {A B : Set E} {δ ε : ℝ → E}
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) A) (hε : IsPLHomeomorphOn ε (Icc 0 1) B)
    (hεzero : ε 0 = δ 0) (hεone : ε 1 = δ 1)
    (hcover : A ∪ B = (boundaryComplex 2 K).space) (hAB : A ∩ B = {δ 0, δ 1})
    {g : E × ℝ → F} {R : Set F} (hg : IsCylindricalDiagram g K.space R)
    (hends : ∀ p ∈ K.space, g (p, 0) = g (p, 1))
    (L : Geometry.SimplicialComplex ℝ F) [Finite L.faces]
    (hL : IsCombinatorialManifoldWithBoundary 2 L)
    (hboundary : g '' ((boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1) = L.space)
    {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (hd₁ : 0 < d₁)
    {ρ₀ ρ₁ : (Fin 3 → ℝ) × ℝ → F} {W₀ W₁ : Set F}
    (hρ₀ : IsPLHomeomorphOn ρ₀ (stdSimplexBoundary 2 ×ˢ Icc (-d₀) d₀) W₀)
    (hρ₁ : IsPLHomeomorphOn ρ₁ (stdSimplexBoundary 2 ×ˢ Icc (-d₁) d₁) W₁)
    (hW₀ : W₀ ⊆ L.space) (hW₁ : W₁ ⊆ L.space)
    (hzero₀ : ∀ t ∈ Icc (0 : ℝ) 1, ρ₀ (stdTriangleLoop t, 0) = g (δ 0, t))
    (hzero₁ : ∀ t ∈ Icc (0 : ℝ) 1, ρ₁ (stdTriangleLoop t, 0) = g (δ 1, t))
    (hpos₀ : ρ₀ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) d₀) ⊆
      g '' (A ×ˢ Icc (0 : ℝ) 1))
    (hneg₀ : ρ₀ '' (stdSimplexBoundary 2 ×ˢ Icc (-d₀) 0) ⊆
      g '' (B ×ˢ Icc (0 : ℝ) 1))
    (hpos₁ : ρ₁ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) d₁) ⊆
      g '' (A ×ˢ Icc (0 : ℝ) 1))
    (hneg₁ : ρ₁ '' (stdSimplexBoundary 2 ×ˢ Icc (-d₁) 0) ⊆
      g '' (B ×ˢ Icc (0 : ℝ) 1)) :
    ∃ (H : F → F) (κ : (Fin 3 → ℝ) × E → F) (θ₀ θ₁ : ℝ × ℝ → E)
      (e₀ e₁ : ℝ) (ν₀ ν₁ : (Fin 3 → ℝ) → (Fin 3 → ℝ)),
      IsPLHomeomorphOn H R R ∧ IsCylindricalDiagram (H ∘ g) K.space R ∧
      H '' (g '' (A ×ˢ Icc (0 : ℝ) 1)) = g '' (A ×ˢ Icc (0 : ℝ) 1) ∧
      H '' (g '' (B ×ˢ Icc (0 : ℝ) 1)) = g '' (B ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ p ∈ K.space, ∀ t ∈ Icc (0 : ℝ) 1, κ (stdTriangleLoop t, p) = g (p, t)) ∧
      IsPLHomeomorphOn θ₀ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) K.space ∧
      IsPLHomeomorphOn θ₁ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) K.space ∧
      θ₀ (1 / 2, 0) = δ 0 ∧ θ₁ (1 / 2, 0) = δ 1 ∧
      0 < e₀ ∧ e₀ ≤ d₀ ∧ e₀ ≤ 1 ∧ 0 < e₁ ∧ e₁ ≤ d₁ ∧ e₁ ≤ 1 ∧
      IsPLHomeomorphOn ν₀ (stdSimplexBoundary 2) (stdSimplexBoundary 2) ∧
      IsPLHomeomorphOn ν₁ (stdSimplexBoundary 2) (stdSimplexBoundary 2) ∧
      (∀ z ∈ stdSimplexBoundary 2, ∀ t ∈ Icc (-e₀) e₀,
        H (κ (z, θ₀ (t / 2 + 1 / 2, 0))) = ρ₀ (ν₀ z, t)) ∧
      ∀ z ∈ stdSimplexBoundary 2, ∀ t ∈ Icc (-e₁) e₁,
        H (κ (z, θ₁ (t / 2 + 1 / 2, 0))) = ρ₁ (ν₁ z, t) := by
  obtain ⟨θ₀, r₀, s₀, c₀, H₀, κ₀, μ₀, hθ₀, hθ₀zero, hr₀, hs₀, hθ₀one, -, hc₀,
    hc₀d, hc₀1, hH₀, hH₀A, hH₀B, hκ₀, hmatch₀, hμ₀, hact₀⟩ :=
    hg.exists_one_seam_volume_correction K hK hδ hε hεzero hεone hcover hAB hends L hL
      hboundary hd₀ hρ₀ hW₀ hzero₀ hpos₀ hneg₀
  have hδK (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : δ t ∈ K.space :=
    boundaryComplex_space_subset 2 K
      (hcover.subset (Or.inl (hδ.bijOn.mapsTo ht)))
  have hother : δ 1 ∈ θ₀ '' ({r₀} ×ˢ Icc (s₀ / 2) ((s₀ + 1) / 2)) := by
    refine ⟨(r₀, s₀), ⟨rfl, ?_⟩, hθ₀one⟩
    constructor <;> linarith [hs₀.1, hs₀.2]
  have hρ₁core (z : Fin 3 → ℝ) (hz : z ∈ stdSimplexBoundary 2) :
      ρ₁ (z, 0) = κ₀ (z, δ 1) := by
    obtain ⟨t, ht, rfl⟩ := stdTriangleLoop_image.symm.subset hz
    rw [hzero₁ t ht, hκ₀ (δ 1) (hδK 1 (by norm_num)) t ht]
  let g₁ := H₀ ∘ g
  let ρ₁' := ρ₁ ∘ Prod.map μ₀ id
  let δ' := fun t : ℝ => δ (1 - t)
  let ε' := fun t : ℝ => ε (1 - t)
  have hg₁ : IsCylindricalDiagram g₁ K.space R := hg.postcomp_equivalence hH₀
  have hends₁ (p) (hp : p ∈ K.space) : g₁ (p, 0) = g₁ (p, 1) :=
    congrArg H₀ (hends p hp)
  have hfaces : L.space = g '' (A ×ˢ Icc (0 : ℝ) 1) ∪
      g '' (B ×ˢ Icc (0 : ℝ) 1) := by
    rw [← hboundary, ← hcover, union_prod, image_union]
  have hH₀L : H₀ '' L.space = L.space := by rw [hfaces, image_union, hH₀A, hH₀B]
  have hboundary₁ : g₁ '' ((boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1) = L.space := by
    rw [show g₁ = H₀ ∘ g from rfl, image_comp, hboundary, hH₀L]
  have hρ₁' : IsPLHomeomorphOn ρ₁' (stdSimplexBoundary 2 ×ˢ Icc (-d₁) d₁) W₁ :=
    (hμ₀.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans hρ₁
  have hzero₁' (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      ρ₁' (stdTriangleLoop t, 0) = g₁ (δ' 0, t) := by
    have hz := stdTriangleLoop_image.subset (mem_image_of_mem stdTriangleLoop ht)
    change ρ₁ (μ₀ (stdTriangleLoop t), 0) = H₀ (g (δ (1 - 0), t))
    rw [sub_zero, hρ₁core _ (hμ₀.bijOn.mapsTo hz), ← hact₀ _ hz _ hother,
      hκ₀ (δ 1) (hδK 1 (by norm_num)) t ht]
  have hstrip (I : Set ℝ) : ρ₁' '' (stdSimplexBoundary 2 ×ˢ I) =
      ρ₁ '' (stdSimplexBoundary 2 ×ˢ I) := by
    rw [show ρ₁' = ρ₁ ∘ Prod.map μ₀ id from rfl, image_comp, prodMap_image_prod,
      hμ₀.image_eq, image_id]
  have hpos₁' : ρ₁' '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) d₁) ⊆
      g₁ '' (A ×ˢ Icc (0 : ℝ) 1) := by
    rw [hstrip, show g₁ = H₀ ∘ g from rfl, image_comp, hH₀A]
    exact hpos₁
  have hneg₁' : ρ₁' '' (stdSimplexBoundary 2 ×ˢ Icc (-d₁) 0) ⊆
      g₁ '' (B ×ˢ Icc (0 : ℝ) 1) := by
    rw [hstrip, show g₁ = H₀ ∘ g from rfl, image_comp, hH₀B]
    exact hneg₁
  have hεzero' : ε' 0 = δ' 0 := by simpa only [ε', δ', sub_zero] using hεone
  have hεone' : ε' 1 = δ' 1 := by simpa only [ε', δ', sub_self] using hεzero
  have hAB' : A ∩ B = {δ' 0, δ' 1} := by
    simpa only [δ', sub_zero, sub_self, pair_comm] using hAB
  obtain ⟨θ₁, r₁, s₁, c₁, H₁, κ₁, μ₁, hθ₁, hθ₁zero, -, -, -, hN₁, hc₁,
    hc₁d, hc₁1, hH₁, hH₁A, hH₁B, hκ₁, hmatch₁, hμ₁, hact₁⟩ :=
    hg₁.exists_one_seam_volume_correction K hK (isPLHomeomorphOn_comp_one_sub hδ)
      (isPLHomeomorphOn_comp_one_sub hε) hεzero' hεone' hcover hAB' hends₁ L hL
      hboundary₁ hd₁ hρ₁' hW₁ hzero₁' hpos₁' hneg₁'
  have hκeq (z) (hz : z ∈ stdSimplexBoundary 2) (p) (hp : p ∈ K.space) :
      κ₁ (z, p) = H₀ (κ₀ (z, p)) := by
    obtain ⟨t, ht, rfl⟩ := stdTriangleLoop_image.symm.subset hz
    rw [hκ₁ p hp t ht, hκ₀ p hp t ht]
    rfl
  let γ := fun t : ℝ => θ₀ (t / 2 + 1 / 2, 0)
  have hpath (t) (ht : t ∈ Icc (-c₀) c₀) :
      (t / 2 + 1 / 2, (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    refine ⟨?_, by norm_num⟩
    constructor <;> linarith [ht.1, ht.2]
  have hγcont : ContinuousOn γ (Icc (-c₀) c₀) :=
    hθ₀.isPiecewiseAffineOn.continuousOn.comp (by fun_prop) hpath
  have hθ₀bd : θ₀ '' frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =
      (boundaryComplex 2 K).space := by
    obtain ⟨q, hq⟩ := isPLBall_unit_square
    rw [← hq.image_stdSimplexBoundary_eq_frontier_real_prod, ← image_comp]
    exact (hq.trans hθ₀).image_stdSimplexBoundary_eq_boundaryComplex K rfl
  have hγB : MapsTo γ (Icc (-c₀) c₀) (boundaryComplex 2 K).space := by
    intro t ht
    apply hθ₀bd.subset
    refine ⟨(t / 2 + 1 / 2, 0), ?_, rfl⟩
    rw [frontier_prod_eq, isClosed_Icc.closure_eq, frontier_Icc (zero_le_one' ℝ)]
    exact Or.inl ⟨(hpath t ht).1, by simp⟩
  let N := θ₁ '' ({r₁} ×ˢ Icc (s₁ / 2) ((s₁ + 1) / 2)) ∩ (boundaryComplex 2 K).space
  have hN : N ∈ 𝓝[(boundaryComplex 2 K).space] (γ 0) := by
    have hcore : γ 0 = δ 0 := by simpa only [γ, zero_div, zero_add] using hθ₀zero
    rw [hcore]
    exact Filter.inter_mem (by simpa only [δ', sub_self] using hN₁) self_mem_nhdsWithin
  have hρ₀short := hρ₀.restrict
    (isPolyhedron_stdSimplexBoundary_two.prod isHPolytope_Icc.isPolyhedron)
    (prod_mono_right (Icc_subset_Icc (neg_le_neg hc₀d) hc₀d))
  obtain ⟨e₀, he₀, he₀c, hH, -, hmatch, -⟩ :=
    exists_short_seam_matching_after_uniform_circle_correction hc₀
      (hγcont 0 (by constructor <;> linarith)) hγB hN hH₀ hH₁ hμ₁ hρ₀short hmatch₀
      (by
        intro z hz p hp
        have hpK := boundaryComplex_space_subset 2 K hp.2
        rw [← hκeq z hz p hpK, hact₁ z hz p hp.1,
          hκeq (μ₁ z) (hμ₁.bijOn.mapsTo hz) p hpK])
  have hθ₁core : θ₁ (1 / 2, 0) = δ 1 := by
    simpa only [δ', sub_zero] using hθ₁zero
  refine ⟨H₁ ∘ H₀, κ₀, θ₀, θ₁, e₀, c₁, μ₁, μ₀, hH,
    hg.postcomp_equivalence hH, ?_, ?_, hκ₀, hθ₀, hθ₁, hθ₀zero, hθ₁core,
    he₀, he₀c.trans hc₀d, he₀c.trans hc₀1, hc₁, hc₁d, hc₁1, hμ₁, hμ₀, hmatch, ?_⟩
  · rw [image_comp, hH₀A]
    simpa only [g₁, image_comp, hH₀A] using hH₁A
  · rw [image_comp, hH₀B]
    simpa only [g₁, image_comp, hH₀B] using hH₁B
  · intro z hz t ht
    have htQ : (t / 2 + 1 / 2, (0 : ℝ)) ∈
        Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
      refine ⟨?_, by norm_num⟩
      constructor <;> linarith [ht.1, ht.2]
    change H₁ (H₀ (κ₀ (z, θ₁ (t / 2 + 1 / 2, 0)))) = ρ₁ (μ₀ z, t)
    rw [← hκeq z hz _ (hθ₁.bijOn.mapsTo htQ)]
    exact hmatch₁ z hz t ht
end

open Classical in
theorem exists_paired_seam_correction
    {M : Type*} {P : Set (EuclideanSpace ℝ (Fin 3))}
    {u : EuclideanSpace ℝ (Fin 3) → M} (hu : InjOn u P)
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R) (hRP : R.space ⊆ P)
    {g : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : IsCylindricalDiagram g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) R.space)
    (hends : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, g (p, 0) = g (p, 1))
    (hside : frontier R.space =
      g '' (frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1))
    {As Bs F D : Set M} (hfirst : As ∩ u '' R.space = F)
    (hsecond : Bs ∩ u '' R.space = D)
    {a : Fin 2 → ℝ × ℝ} {A₀ A₁ : Set (ℝ × ℝ)} {δ₀ δ₁ : ℝ → ℝ × ℝ}
    (hδ₀ : IsPLHomeomorphOn δ₀ (Icc 0 1) A₀)
    (hδ₁ : IsPLHomeomorphOn δ₁ (Icc 0 1) A₁)
    (hδ₀₀ : δ₀ 0 = a 0) (hδ₀₁ : δ₀ 1 = a 1)
    (hδ₁₀ : δ₁ 0 = a 0) (hδ₁₁ : δ₁ 1 = a 1)
    (hcover : A₀ ∪ A₁ = frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hinter : A₀ ∩ A₁ = {a 0, a 1})
    (hface₀ : (u ∘ g) '' (A₀ ×ˢ Icc (0 : ℝ) 1) = F)
    (hface₁ : (u ∘ g) '' (A₁ ×ˢ Icc (0 : ℝ) 1) = D)
    {J : Fin 2 → Set M}
    (hPg : ∀ k, (u ∘ g) '' ({a k} ×ˢ Icc (0 : ℝ) 1) = J k)
    {C : Fin 2 → Set (EuclideanSpace ℝ (Fin 3))}
    {f : Fin 2 → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hCP : ∀ k, C k ⊆ P) (hf : ∀ k, IsCylindricalDiagram (f k) spliceSquare (C k))
    (hfends : ∀ k p, p ∈ spliceSquare → f k (p, 0) = f k (p, 1))
    (haxis : ∀ k, u '' (f k '' markedAxis) = J k)
    (hA : ∀ k, u '' (f k '' (markedRibbon 0 ∪ markedRibbon 2)) =
      u '' C k ∩ As)
    (hB : ∀ k, u '' (f k '' (markedRibbon 1 ∪ markedRibbon 3)) =
      u '' C k ∩ Bs)
    (α β : Fin 2 → Bool)
    (hquad : ∀ k, f k '' (crossingQuadrant (α k) (β k) ×ˢ Icc (0 : ℝ) 1) =
      C k ∩ R.space) :
    ∃ (H : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (θ : Fin 2 → ℝ × ℝ → ℝ × ℝ) (e : Fin 2 → ℝ)
      (ν : Fin 2 → (Fin 3 → ℝ) → (Fin 3 → ℝ)),
      IsPLHomeomorphOn H R.space R.space ∧
      IsCylindricalDiagram (H ∘ g) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) R.space ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (H ∘ g) (p, 0) = (H ∘ g) (p, 1)) ∧
      (u ∘ H ∘ g) '' (A₀ ×ˢ Icc (0 : ℝ) 1) = F ∧
      (u ∘ H ∘ g) '' (A₁ ×ˢ Icc (0 : ℝ) 1) = D ∧
      (∀ k, (u ∘ H ∘ g) '' ({a k} ×ˢ Icc (0 : ℝ) 1) = J k) ∧
      ∀ k, IsPLHomeomorphOn (θ k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧ θ k (1 / 2, 0) = a k ∧
        0 < e k ∧ e k ≤ 1 / 2 ∧
        IsPLHomeomorphOn (ν k) (stdSimplexBoundary 2) (stdSimplexBoundary 2) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
          ν k (stdTriangleLoop s) = stdTriangleLoop q →
          ∀ t ∈ Icc (0 : ℝ) (e k), (H ∘ g) (θ k (t / 2 + 1 / 2, 0), s) =
            f k (t • fourSpokeModelLeaf (if α k then 0 else 2), q)) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
          ν k (stdTriangleLoop s) = stdTriangleLoop q →
          ∀ t ∈ Icc (-e k) 0, (H ∘ g) (θ k (t / 2 + 1 / 2, 0), s) =
            f k ((-t) • fourSpokeModelLeaf (if β k then 1 else 3), q) := by
  let _ : DecidableEq (ℝ × ℝ) := Classical.decEq _
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  let Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hAfront : A₀ ⊆ frontier Q := hcover ▸ subset_union_left
  have hBfront : A₁ ⊆ frontier Q := hcover ▸ subset_union_right
  have hA₀Q := hAfront.trans isPLBall_unit_square.isPolyhedron.isClosed.frontier_subset
  have hA₁Q := hBfront.trans isPLBall_unit_square.isPolyhedron.isClosed.frontier_subset
  have haQ (k : Fin 2) : a k ∈ Q := by
    fin_cases k
    · exact hδ₀₀ ▸ hA₀Q (hδ₀.bijOn.mapsTo (by norm_num : (0 : ℝ) ∈ Icc 0 1))
    · exact hδ₀₁ ▸ hA₀Q (hδ₀.bijOn.mapsTo (by norm_num : (1 : ℝ) ∈ Icc 0 1))
  have hgP {V : Set (ℝ × ℝ)} (hV : V ⊆ Q) : g '' (V ×ˢ Icc (0 : ℝ) 1) ⊆ P :=
    ((image_mono (prod_mono_left hV)).trans hg.image_eq.subset).trans hRP
  have hmodel {V Z : Set (EuclideanSpace ℝ (Fin 3))} {T : Set M}
      (hVP : V ⊆ P) (hZP : Z ⊆ P) (hh : u '' V = u '' Z ∩ T) :
      V = Z ∩ u ⁻¹' T := by
    apply (hu.image_eq_image_iff hVP (inter_subset_left.trans hZP)).mp
    rw [image_inter_preimage, hh]
  have hFmodel : u ⁻¹' As ∩ R.space = g '' (A₀ ×ˢ Icc (0 : ℝ) 1) := by
    symm
    have hh : u '' (g '' (A₀ ×ˢ Icc (0 : ℝ) 1)) = u '' R.space ∩ As := by
      rw [← image_comp, hface₀, inter_comm, hfirst]
    exact (hmodel (hgP hA₀Q) hRP hh).trans (inter_comm _ _)
  have hDmodel : u ⁻¹' Bs ∩ R.space = g '' (A₁ ×ˢ Icc (0 : ℝ) 1) := by
    symm
    have hh : u '' (g '' (A₁ ×ˢ Icc (0 : ℝ) 1)) = u '' R.space ∩ Bs := by
      rw [← image_comp, hface₁, inter_comm, hsecond]
    exact (hmodel (hgP hA₁Q) hRP hh).trans (inter_comm _ _)
  have hsheet (k : Fin 2) (i j : Fin 4) :
      f k '' (markedRibbon i ∪ markedRibbon j) ⊆ C k :=
    (image_mono (union_subset (marked_ribbon_subset_cylinder i)
      (marked_ribbon_subset_cylinder j))).trans (hf k).image_eq.subset
  have haxisModel (k : Fin 2) : f k '' markedAxis =
      g '' ({a k} ×ˢ Icc (0 : ℝ) 1) := by
    apply (hu.image_eq_image_iff
      (((image_mono ((marked_axis_subset_ribbon 0).trans
        (marked_ribbon_subset_cylinder 0))).trans (hf k).image_eq.subset).trans
          (hCP k)) (hgP (singleton_subset_iff.mpr (haQ k)))).mp
    rw [haxis k, ← image_comp, hPg k]
  let γ : Fin 2 → ℝ → ℝ × ℝ := ![δ₀, fun t => δ₀ (1 - t)]
  have hγ (k : Fin 2) : IsPLHomeomorphOn (γ k) (Icc 0 1) A₀ := by
    fin_cases k
    · exact hδ₀
    · exact isPLHomeomorphOn_comp_one_sub hδ₀
  have hγzero (k : Fin 2) : γ k 0 = a k := by
    fin_cases k
    · exact hδ₀₀
    · change δ₀ (1 - 0) = a 1
      simpa only [sub_zero] using hδ₀₁
  have hcharts (k : Fin 2) := (hf k).exists_filling_corner_chart_matching_core (hfends k)
    (hmodel ((hsheet k 0 2).trans (hCP k)) (hCP k) (hA k))
    (hmodel ((hsheet k 1 3).trans (hCP k)) (hCP k) (hB k)) (hquad k) hFmodel hDmodel
    hg hends (hγ k) hA₀Q (by rw [hγzero k]; exact haxisModel k)
  choose ρ μ W hρ hμ hW hρcore hρpos hρneg hρp hρn hρpI hρnI using hcharts
  obtain ⟨K, hKfin, hKspace⟩ := isPLBall_unit_square.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLBall 2 K.space := hKspace.symm ▸ isPLBall_unit_square
  have hKbd := frontier_space_eq_boundaryComplex_space_of_finrank
    (by simp : Module.finrank ℝ (ℝ × ℝ) = 2) K hK.isCombinatorialManifoldWithBoundary
  rw [hKspace] at hKbd
  let L := boundaryComplex 3 R
  let _ : Finite L.faces := inferInstanceAs (Finite (boundaryComplex 3 R).faces)
  have hL : IsCombinatorialManifoldWithBoundary 2 L :=
    (isCombinatorialManifold_boundaryComplex R hR).isCombinatorialManifoldWithBoundary
  have hRbd := frontier_space_eq_boundaryComplex_space_of_finrank (by simp) R hR
  have hboundary : g '' ((boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1) = L.space := by
    rw [← hKbd, ← hside]
    exact hRbd
  have hWL (k : Fin 2) : W k ⊆ L.space := by
    apply (hW k).trans
    rw [← hRbd, hside, ← hcover, union_prod, image_union]
  obtain ⟨H, κ, θ₀, θ₁, e₀, e₁, ν₀, ν₁, hH, hg', hHA, hHB, hκ, hθ₀, hθ₁,
    hθ₀zero, hθ₁zero, he₀, he₀half, he₀1, he₁, he₁half, he₁1, hν₀, hν₁, hmatch₀,
    hmatch₁⟩ := (hKspace.symm ▸ hg).exists_paired_seam_volume_correction K hK hδ₀ hδ₁
      (hδ₁₀.trans hδ₀₀.symm) (hδ₁₁.trans hδ₀₁.symm) (hcover.trans hKbd)
      (by simpa only [hδ₀₀, hδ₀₁] using hinter) (by simpa only [hKspace] using hends)
      L hL hboundary (by norm_num) (by norm_num) (hρ 0) (hρ 1) (hWL 0) (hWL 1)
      (hρcore 0) (by simpa only [hγzero, hδ₀₁] using hρcore 1)
      (hρpos 0) (hρneg 0) (hρpos 1) (hρneg 1)
  let θ := ![θ₀, θ₁]
  let e := ![e₀, e₁]
  let ν := ![ν₀, ν₁]
  have hθ (k : Fin 2) : IsPLHomeomorphOn (θ k) Q Q := by
    fin_cases k <;> simpa only [θ, Matrix.cons_val_zero, Matrix.cons_val_one, hKspace]
      using (show IsPLHomeomorphOn _ Q K.space from by assumption)
  have hθzero (k : Fin 2) : θ k (1 / 2, 0) = a k := by
    fin_cases k
    · exact hθ₀zero.trans hδ₀₀
    · exact hθ₁zero.trans hδ₀₁
  have he (k : Fin 2) : 0 < e k ∧ e k ≤ 1 / 2 := by fin_cases k <;> exact ⟨by assumption,
    by assumption⟩
  have hν (k : Fin 2) : IsPLHomeomorphOn (ν k) (stdSimplexBoundary 2)
      (stdSimplexBoundary 2) := by fin_cases k <;> assumption
  have hmatch (k : Fin 2) (z) (hz : z ∈ stdSimplexBoundary 2) (t) (ht : t ∈ Icc (-e k) (e k)) :
      H (κ (z, θ k (t / 2 + 1 / 2, 0))) = ρ k (ν k z, t) := by
    fin_cases k
    · exact hmatch₀ z hz t ht
    · exact hmatch₁ z hz t ht
  have hκg (p) (hp : p ∈ Q) (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      κ (stdTriangleLoop t, p) = g (p, t) := hκ p (hKspace.symm ▸ hp) t ht
  have hρzero (k) (s) (hs : s ∈ Icc (0 : ℝ) 1) :
      ρ k (stdTriangleLoop s, 0) = g (a k, s) := by rw [hρcore k s hs, hγzero k]
  have hκimage (p) (hp : p ∈ Q) :
      (fun z => κ (z, p)) '' stdSimplexBoundary 2 = g '' ({p} ×ˢ Icc (0 : ℝ) 1) := by
    rw [← stdTriangleLoop_image, image_image]
    rw [show ({p} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1 =
      (fun t => (p, t)) '' Icc (0 : ℝ) 1 from singleton_prod]
    rw [image_image]
    exact image_congr (hκg p hp)
  have hHcore (k : Fin 2) : H '' (g '' ({a k} ×ˢ Icc (0 : ℝ) 1)) =
      g '' ({a k} ×ˢ Icc (0 : ℝ) 1) := by
    have heq : EqOn (fun z => H (κ (z, a k))) (fun z => ρ k (ν k z, 0))
        (stdSimplexBoundary 2) := by
      intro z hz
      have hh := hmatch k z hz 0 (by constructor <;> linarith [(he k).1])
      simpa only [zero_div, zero_add, hθzero] using hh
    conv_lhs => rw [← hκimage _ (haQ k), image_image, heq.image_eq]
    rw [show (fun z => ρ k (ν k z, 0)) = (fun z => ρ k (z, 0)) ∘ ν k from rfl,
      image_comp, (hν k).image_eq, ← stdTriangleLoop_image, image_image]
    have hh := image_congr (hρzero k)
    rw [singleton_prod, image_image]
    exact hh
  refine ⟨H, θ, e, fun k => μ k ∘ ν k, hH, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hKspace] using hg'
  · exact fun p hp => congrArg H (hends p hp)
  · rw [image_comp, image_comp, hHA, ← image_comp, hface₀]
  · rw [image_comp, image_comp, hHB, ← image_comp, hface₁]
  · intro k
    rw [image_comp, image_comp, hHcore k, ← image_comp, hPg k]
  · intro k
    refine ⟨hθ k, hθzero k, (he k).1, (he k).2, (hν k).trans (hμ k), ?_, ?_⟩
    all_goals
      intro s hs q hq heq t ht
      have hz := stdTriangleLoop_image.subset (mem_image_of_mem stdTriangleLoop hs)
      obtain ⟨v, hv, hvν⟩ := stdTriangleLoop_image.symm.subset ((hν k).bijOn.mapsTo hz)
      have htfull : t ∈ Icc (-e k) (e k) := by constructor <;> linarith [ht.1, ht.2, (he k).1]
      have hp : (t / 2 + 1 / 2, (0 : ℝ)) ∈ Q := by
        constructor
        · constructor <;> linarith [htfull.1, htfull.2, (he k).2]
        · norm_num
      have hh := hmatch k (stdTriangleLoop s) hz t htfull
      rw [hκg _ ((hθ k).bijOn.mapsTo hp) s hs, ← hvν] at hh
      have heq' : μ k (stdTriangleLoop v) = stdTriangleLoop q := by
        rw [hvν]
        exact heq
      change H (g (θ k (t / 2 + 1 / 2, 0), s)) = _
    · exact hh.trans (hρp k v q hq heq' t ⟨ht.1, ht.2.trans (he k).2⟩)
    · exact hh.trans (hρn k v q hq heq' t ⟨by linarith [ht.1, (he k).2], ht.2⟩)

end DifferentialGeometry.Topology.PiecewiseLinear

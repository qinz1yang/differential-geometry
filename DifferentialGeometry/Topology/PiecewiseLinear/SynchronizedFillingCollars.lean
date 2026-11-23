module

public import DifferentialGeometry.Topology.Compactness.Tube
public import DifferentialGeometry.Topology.Order.Interval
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
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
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
public import Mathlib.GroupTheory.PushoutI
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
public import DifferentialGeometry.Topology.PiecewiseLinear.CrossingCornerCollarModel
public import DifferentialGeometry.Topology.PiecewiseLinear.FillingCollarRibbonTraces
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalLocalChart
public import DifferentialGeometry.Topology.PiecewiseLinear.MarkedCellSides
public import DifferentialGeometry.Topology.PiecewiseLinear.CollaredFillingCylinderSquare
public import DifferentialGeometry.Topology.PiecewiseLinear.CrossingCornerCollarExteriorModel

@[expose] public section

section CollarAvoidance

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_short_collar_disjoint_of_closed
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S P : Set X} (hS : IsCompact S) {c : ℝ} (hc : 0 < c)
    {ρ : X × ℝ → X} (hρ : ContinuousOn ρ (S ×ˢ Icc (0 : ℝ) c))
    (hρP : MapsTo ρ (S ×ˢ Icc (0 : ℝ) c) P)
    (hzero : ∀ x ∈ S, ρ (x, 0) = x) {u : X → Y} (hu : ContinuousOn u P)
    {Z : Set Y} (hZ : IsClosed Z) (hdis : Disjoint (u '' S) Z) :
    ∃ d : ℝ, 0 < d ∧ d ≤ c ∧ Disjoint ((u ∘ ρ) '' (S ×ˢ Icc (0 : ℝ) d)) Z := by
  have hO : Zᶜ ∈ 𝓝ˢ[univ] (u '' S) := by
    simpa only [nhdsSetWithin, Filter.principal_univ, inf_top_eq] using
      hZ.isOpen_compl.mem_nhdsSet.mpr (disjoint_left.mp hdis)
  obtain ⟨d, hd, hdc, hsmall⟩ := IsCompact.exists_image_prod_Icc_subset hS hc
    (hu.comp hρ hρP) (mapsTo_univ _ _)
    (fun x hx => by
      change u (ρ (x, 0)) ∈ u '' S
      rw [hzero x hx]
      exact mem_image_of_mem u hx) hO
  exact ⟨d, hd, hdc, disjoint_left.mpr fun x hx => hsmall hx⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end CollarAvoidance

section CylindricalCollarTrace

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem cylindrical_trace_of_collar_level_traces
    {E M X ι : Type*} {u : E → M} {ρ : E × ℝ → E} {F : X × ℝ → M}
    {R W S : Set E} {A : Set M} {B : Set X} {η : ι → ℝ → X} {c : ℝ}
    (hSR : S ⊆ R) (hW : ρ '' (S ×ˢ Icc (0 : ℝ) c) = W)
    (hzero : ∀ x ∈ S, ρ (x, 0) = x)
    (htrace : u '' R ∩ A = F '' (B ×ˢ Icc (0 : ℝ) 1)) (hcore : ∀ k, η k 0 ∈ B)
    (hlevels : ∀ t ∈ Ioc (0 : ℝ) c, (u ∘ ρ) '' (S ×ˢ {t}) ∩ A =
      ⋃ k, F '' ({η k t} ×ˢ Icc (0 : ℝ) 1)) :
    u '' (R ∪ W) ∩ A = F '' ((B ∪ ⋃ k, η k '' Icc (0 : ℝ) c) ×ˢ Icc (0 : ℝ) 1) := by
  have hbase : u '' R ∩ A ⊆
      F '' ((B ∪ ⋃ k, η k '' Icc (0 : ℝ) c) ×ˢ Icc (0 : ℝ) 1) := by
    rw [htrace]
    exact image_mono (prod_mono_left subset_union_left)
  apply Subset.antisymm
  · rintro y ⟨⟨x, hx, rfl⟩, hxA⟩
    rcases hx with hx | hx
    · exact hbase ⟨mem_image_of_mem u hx, hxA⟩
    · obtain ⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩ := hW.symm.subset hx
      by_cases ht0 : t = 0
      · rw [ht0, hzero p hp] at hxA ⊢
        exact hbase ⟨mem_image_of_mem u (hSR hp), hxA⟩
      · have htp : t ∈ Ioc (0 : ℝ) c := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
        have hm := (hlevels t htp).subset
          ⟨⟨(p, t), ⟨hp, rfl⟩, rfl⟩, hxA⟩
        obtain ⟨k, ⟨⟨q, s⟩, ⟨hq, hs⟩, heq⟩⟩ := mem_iUnion.mp hm
        refine ⟨(q, s), ⟨Or.inr (mem_iUnion.mpr ⟨k, ?_⟩), hs⟩, heq⟩
        exact ⟨t, ht, hq.symm⟩
  · rintro y ⟨⟨q, s⟩, ⟨hq, hs⟩, rfl⟩
    rcases hq with hq | hq
    · obtain ⟨hyR, hyA⟩ := htrace.symm.subset (mem_image_of_mem F ⟨hq, hs⟩)
      exact ⟨image_mono subset_union_left hyR, hyA⟩
    · obtain ⟨k, ⟨t, ht, rfl⟩⟩ := mem_iUnion.mp hq
      by_cases ht0 : t = 0
      · subst t
        obtain ⟨hyR, hyA⟩ := htrace.symm.subset (mem_image_of_mem F ⟨hcore k, hs⟩)
        exact ⟨image_mono subset_union_left hyR, hyA⟩
      · have htp : t ∈ Ioc (0 : ℝ) c := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
        have hm := (hlevels t htp).symm.subset
          (mem_iUnion.mpr ⟨k, (η k t, s), ⟨rfl, hs⟩, rfl⟩)
        obtain ⟨⟨⟨p, r⟩, ⟨hp, hr⟩, heq⟩, hyA⟩ := hm
        have hrt : r = t := hr
        subst r
        exact ⟨⟨ρ (p, t), Or.inr (hW.subset (mem_image_of_mem ρ ⟨hp, ht⟩)), heq⟩, hyA⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end CylindricalCollarTrace

section FillingCornerBoundary

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem corner_base_subset_incident_spokes (a b : Bool) :
    cornerBase a b ⊆
      segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf (if a then 0 else 2)) ∪
        segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf (if b then 1 else 3)) := by
  rintro p (⟨hx, hy⟩ | ⟨hx, hy⟩)
  · left
    rw [mem_segment_zero_prod_iff]
    cases a
    · exact ⟨-p.1, by linarith [hx.2], by linarith [hx.1],
        by simp [fourSpokeModelLeaf], by simpa [fourSpokeModelLeaf] using hy⟩
    · exact ⟨p.1, hx.1, by linarith [hx.2], by simp [fourSpokeModelLeaf],
        by simpa [fourSpokeModelLeaf] using hy⟩
  · right
    rw [mem_segment_zero_prod_iff]
    cases b
    · exact ⟨-p.2, by linarith [hy.2], by linarith [hy.1],
        by simpa [fourSpokeModelLeaf] using hx, by simp [fourSpokeModelLeaf]⟩
    · exact ⟨p.2, hy.1, by linarith [hy.2], by simpa [fourSpokeModelLeaf] using hx,
        by simp [fourSpokeModelLeaf]⟩

theorem corner_base_subset_frontier_of_target_contacts
    {E M : Type*} [TopologicalSpace E]
    {P R C : Set E} {u : E → M} (hu : InjOn u P) (hRP : R ⊆ P)
    (hfrontP : frontier R ⊆ P) {As Bs F D : Set M}
    (hfront : u '' frontier R = D ∪ F) (hF : As ∩ u '' R = F) (hD : Bs ∩ u '' R = D)
    {f : (ℝ × ℝ) × ℝ → E}
    (hfirst : u '' (f '' (markedRibbon 0 ∪ markedRibbon 2)) = u '' C ∩ As)
    (hsecond : u '' (f '' (markedRibbon 1 ∪ markedRibbon 3)) = u '' C ∩ Bs)
    (a b : Bool)
    (hquad : f '' (crossingQuadrant a b ×ˢ Icc (0 : ℝ) 1) = C ∩ R) :
    f '' (cornerBase a b ×ˢ Icc (0 : ℝ) 1) ⊆ frontier R := by
  rintro x ⟨⟨p, s⟩, ⟨hp, hs⟩, rfl⟩
  have hxR := (hquad.subset
    ⟨(p, s), ⟨corner_base_subset a b hp, hs⟩, rfl⟩).2
  have huDF : u (f (p, s)) ∈ D ∪ F := by
    rcases corner_base_subset_incident_spokes a b hp with hx | hx
    · right
      apply hF.subset
      refine ⟨?_, mem_image_of_mem u hxR⟩
      apply (hfirst.subset ?_).2
      refine ⟨f (p, s), ⟨(p, s), ?_, rfl⟩, rfl⟩
      cases a
      · exact Or.inr ⟨hx, hs⟩
      · exact Or.inl ⟨hx, hs⟩
    · left
      apply hD.subset
      refine ⟨?_, mem_image_of_mem u hxR⟩
      apply (hsecond.subset ?_).2
      refine ⟨f (p, s), ⟨(p, s), ?_, rfl⟩, rfl⟩
      cases b
      · exact Or.inr ⟨hx, hs⟩
      · exact Or.inl ⟨hx, hs⟩
  obtain ⟨z, hz, heq⟩ := hfront.symm.subset huDF
  exact hu (hfrontP hz) (hRP hxR) heq ▸ hz

end DifferentialGeometry.Topology.PiecewiseLinear
end FillingCornerBoundary

section SynchronizedCollarRadius

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_common_seam_collar_radius
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Fin 2 → (ℝ × ℝ) × ℝ → E} {C : Fin 2 → Set E} {S L : Set E}
    (hf : ∀ k, IsCylindricalDiagram (f k) spliceSquare (C k)) (a b : Fin 2 → Bool)
    (hbase : ∀ k, f k '' (cornerBase (a k) (b k) ×ˢ Icc (0 : ℝ) 1) ⊆ S)
    (hL : ∀ k, L ∈ 𝓝ˢ[S] (f k '' markedAxis))
    {c : ℝ} (hc : 0 < c) (e : Fin 2 → ℝ) (he : ∀ k, 0 < e k) :
    ∃ d : ℝ, 0 < d ∧ d ≤ c ∧ d ≤ 1 ∧ (∀ k, d / 2 ≤ e k) ∧
      ∀ k r, r ∈ Icc (0 : ℝ) d → ∀ s ∈ Icc (0 : ℝ) 1,
        f k ((0, if b k then r / 2 else -r / 2), s) ∈ L ∧
          f k ((if a k then r / 2 else -r / 2, 0), s) ∈ L := by
  choose δ hδ hδ1 hshort using fun k =>
    (hf k).exists_short_corner_strip_in_neighborhood (a k) (b k) (hbase k) (hL k)
  let d := min c (min (min (δ 0) (δ 1)) (2 * min (e 0) (e 1)))
  have hd : 0 < d := lt_min hc
    (lt_min (lt_min (hδ 0) (hδ 1)) (mul_pos (by norm_num) (lt_min (he 0) (he 1))))
  have hdc : d ≤ c := min_le_left _ _
  have hdδ (k : Fin 2) : d ≤ δ k := by
    have hh : d ≤ min (δ 0) (δ 1) :=
      (min_le_right c _).trans (min_le_left (min (δ 0) (δ 1)) _)
    fin_cases k
    · exact hh.trans (min_le_left _ _)
    · exact hh.trans (min_le_right _ _)
  have hde (k : Fin 2) : d / 2 ≤ e k := by
    have hh : d ≤ 2 * min (e 0) (e 1) :=
      (min_le_right c _).trans (min_le_right (min (δ 0) (δ 1)) _)
    fin_cases k
    · change d / 2 ≤ e 0
      linarith [min_le_left (e 0) (e 1)]
    · change d / 2 ≤ e 1
      linarith [min_le_right (e 0) (e 1)]
  refine ⟨d, hd, hdc, (hdδ 0).trans (hδ1 0), hde, ?_⟩
  intro k r hr s hs
  have hp₀ : (0, if b k then (1 : ℝ) / 2 else -1 / 2) ∈
      cornerBase (a k) (b k) := by
    right
    cases b k <;> norm_num
  have hp₁ : (if a k then (1 : ℝ) / 2 else -1 / 2, 0) ∈
      cornerBase (a k) (b k) := by
    left
    cases a k <;> norm_num
  have hh₀ := hshort k _ hp₀ s hs r ⟨hr.1, hr.2.trans (hdδ k)⟩
  have hh₁ := hshort k _ hp₁ s hs r ⟨hr.1, hr.2.trans (hdδ k)⟩
  constructor
  · cases hb : b k <;>
      simpa [hb, Prod.smul_mk, smul_eq_mul, div_eq_mul_inv] using hh₀
  · cases ha : a k <;>
      simpa [ha, Prod.smul_mk, smul_eq_mul, div_eq_mul_inv] using hh₁

end DifferentialGeometry.Topology.PiecewiseLinear
end SynchronizedCollarRadius

section SynchronizedSeamSides

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCylindricalDiagram.image_base_arc_sides_of_signed_seam_formulas
    {E V M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : V × ℝ → E} {Q A₀ A₁ : Set V} {R P C : Set E}
    (hg : IsCylindricalDiagram g Q R) (hends : ∀ p ∈ Q, g (p, 0) = g (p, 1))
    {u : E → M} (hu : InjOn u P) (hRP : R ⊆ P) (hA₀ : A₀ ⊆ Q) (hA₁ : A₁ ⊆ Q)
    {As Bs F D : Set M}
    (hface₀ : (u ∘ g) '' (A₀ ×ˢ Icc (0 : ℝ) 1) = F)
    (hface₁ : (u ∘ g) '' (A₁ ×ˢ Icc (0 : ℝ) 1) = D)
    (hcontact₀ : As ∩ u '' R = F) (hcontact₁ : Bs ∩ u '' R = D)
    {f : (ℝ × ℝ) × ℝ → E}
    (hfirst : u '' (f '' (markedRibbon 0 ∪ markedRibbon 2)) = u '' C ∩ As)
    (hsecond : u '' (f '' (markedRibbon 1 ∪ markedRibbon 3)) = u '' C ∩ Bs)
    {γ : ℝ → V} {e : ℝ} (he : e ≤ 1) (hγ : MapsTo γ (Icc (-e) e) Q)
    {ν : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hν : MapsTo ν (stdSimplexBoundary 2) (stdSimplexBoundary 2)) {a b : Bool}
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
      ν (stdTriangleLoop s) = stdTriangleLoop q → ∀ t ∈ Icc (0 : ℝ) e,
        g (γ t, s) = f (t • fourSpokeModelLeaf (if a then 0 else 2), q))
    (hneg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
      ν (stdTriangleLoop s) = stdTriangleLoop q → ∀ t ∈ Icc (-e) 0,
        g (γ t, s) = f ((-t) • fourSpokeModelLeaf (if b then 1 else 3), q)) :
    γ '' Icc 0 e ⊆ A₀ ∧ γ '' Icc (-e) 0 ⊆ A₁ := by
  have hbase (A : Set V) (S T : Set M) (hAQ : A ⊆ Q)
      (hface : (u ∘ g) '' (A ×ˢ Icc (0 : ℝ) 1) = T) (hcontact : S ∩ u '' R = T)
      {x : V} (hx : x ∈ Q) (hS : u (g (x, 0)) ∈ S) : x ∈ A := by
    have hxR : g (x, 0) ∈ R := hg.image_eq.subset
      (mem_image_of_mem g ⟨hx, by norm_num⟩)
    obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, heq⟩ := hface.symm.subset
      (hcontact.subset ⟨hS, mem_image_of_mem u hxR⟩)
    have hyR : g (y, t) ∈ R := hg.image_eq.subset
      (mem_image_of_mem g ⟨hAQ hy, ht⟩)
    have hxy := hg.fst_eq_of_eq_of_equal_ends hends ⟨hAQ hy, ht⟩ ⟨hx, by norm_num⟩
      (hu (hRP hyR) (hRP hxR) heq)
    change y = x at hxy
    exact hxy ▸ hy
  obtain ⟨q, hq, heq⟩ := stdTriangleLoop_image.symm.subset
    (hν (stdTriangleLoop_image.subset (mem_image_of_mem _ (show (0 : ℝ) ∈ Icc 0 1 by norm_num))))
  have hribbon (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (i : Fin 4) :
      (r • fourSpokeModelLeaf i, q) ∈ markedRibbon i := by
    refine ⟨?_, hq⟩
    rw [segment_eq_image]
    exact ⟨r, hr, by simp⟩
  constructor
  · rintro _ ⟨t, ht, rfl⟩
    have ht' : t ∈ Icc (-e) e := ⟨by linarith [ht.1, ht.2], ht.2⟩
    apply hbase A₀ As F hA₀ hface₀ hcontact₀ (hγ ht')
    rw [hpos 0 (by norm_num) q hq heq.symm t ht]
    apply (hfirst.subset ?_).2
    apply mem_image_of_mem u
    apply mem_image_of_mem f
    have hm := hribbon t ⟨ht.1, ht.2.trans he⟩ (if a then 0 else 2)
    cases a
    · exact Or.inr hm
    · exact Or.inl hm
  · rintro _ ⟨t, ht, rfl⟩
    have ht' : t ∈ Icc (-e) e := ⟨ht.1, by linarith [ht.1, ht.2]⟩
    apply hbase A₁ Bs D hA₁ hface₁ hcontact₁ (hγ ht')
    rw [hneg 0 (by norm_num) q hq heq.symm t ht]
    apply (hsecond.subset ?_).2
    apply mem_image_of_mem u
    apply mem_image_of_mem f
    have hm := hribbon (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (if b then 1 else 3)
    cases b
    · exact Or.inr hm
    · exact Or.inl hm

end DifferentialGeometry.Topology.PiecewiseLinear
end SynchronizedSeamSides

section SynchronizedShellTraces

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem image_cylinder_region_of_circle_reparametrization
    {A B E : Type*} {F : A × ℝ → E} {f : B × ℝ → E} {η : ℝ → A} {v : ℝ → B}
    {ν : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hν : BijOn ν (stdSimplexBoundary 2) (stdSimplexBoundary 2)) {T : Set ℝ}
    (hformula : ∀ r ∈ T, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
      ν (stdTriangleLoop s) = stdTriangleLoop q → F (η r, s) = f (v r, q)) :
    F '' ((η '' T) ×ˢ Icc (0 : ℝ) 1) = f '' ((v '' T) ×ˢ Icc (0 : ℝ) 1) := by
  apply Subset.antisymm
  · rintro y ⟨⟨p, s⟩, ⟨⟨r, hr, rfl⟩, hs⟩, rfl⟩
    have hz := hν.mapsTo (stdTriangleLoop_image.subset (mem_image_of_mem stdTriangleLoop hs))
    obtain ⟨q, hq, heq⟩ := stdTriangleLoop_image.symm.subset hz
    exact ⟨(v r, q), ⟨mem_image_of_mem v hr, hq⟩, (hformula r hr s hs q hq heq.symm).symm⟩
  · rintro y ⟨⟨p, q⟩, ⟨⟨r, hr, rfl⟩, hq⟩, rfl⟩
    obtain ⟨z, hz, hzq⟩ :=
      hν.surjOn (stdTriangleLoop_image.subset (mem_image_of_mem stdTriangleLoop hq))
    obtain ⟨s, hs, rfl⟩ := stdTriangleLoop_image.symm.subset hz
    exact ⟨(η r, s), ⟨mem_image_of_mem η hr, hs⟩, hformula r hr s hs q hq hzq⟩

theorem synchronized_exterior_shell_ribbon_formulas
    {E : Type*} {g H f : (ℝ × ℝ) × ℝ → E} {ρ : E × ℝ → E}
    {γ : ℝ → ℝ × ℝ} {ν : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {L : Set E} {c e : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hce : c / 2 ≤ e)
    (a b : Bool)
    (hγ : MapsTo γ (Icc (-e) e) (frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)))
    (hshell : ∀ p ∈ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1),
      ∀ r ∈ Icc (0 : ℝ) c, ∀ s ∈ Icc (0 : ℝ) 1,
        H (squareShellFlatten c (p, r), s) = ρ (g (p, s), r))
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
      ν (stdTriangleLoop s) = stdTriangleLoop q →
      ∀ t ∈ Icc (0 : ℝ) e, g (γ t, s) = f (t • fourSpokeModelLeaf (if a then 0 else 2), q))
    (hneg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
      ν (stdTriangleLoop s) = stdTriangleLoop q → ∀ t ∈ Icc (-e) 0,
        g (γ t, s) = f ((-t) • fourSpokeModelLeaf (if b then 1 else 3), q))
    (hfeet : ∀ r ∈ Icc (0 : ℝ) c, ∀ q ∈ Icc (0 : ℝ) 1,
      f ((0, if b then r / 2 else -r / 2), q) ∈ L ∧
        f ((if a then r / 2 else -r / 2, 0), q) ∈ L)
    (hread : ∀ p ∈ cornerBase a b, ∀ q ∈ Icc (0 : ℝ) 1,
      f (p, q) ∈ L → ∀ r ∈ Icc (0 : ℝ) c,
        ρ (f (p, q), r) = f (cornerExteriorPush a b (p, r), q)) :
    ∀ r ∈ Icc (0 : ℝ) c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
      ν (stdTriangleLoop s) = stdTriangleLoop q →
      H (squareShellFlatten c (γ (-r / 2), r), s) =
        f ((if a then -r / 2 else r / 2, 0), q) ∧
      H (squareShellFlatten c (γ (r / 2), r), s) =
        f ((0, if b then -r / 2 else r / 2), q) := by
  intro r hr s hs q hq heq
  have he : 0 ≤ e := (div_nonneg hc (by norm_num)).trans hce
  have htp : r / 2 ∈ Icc (0 : ℝ) e := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have htn : -r / 2 ∈ Icc (-e) 0 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hp : (0, if b then r / 2 else -r / 2) ∈ cornerBase a b := by
    right
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_prod,
      mem_singleton_iff, mem_Icc, true_and] <;> constructor <;> linarith [hr.1, hr.2]
  have hn : (if a then r / 2 else -r / 2, 0) ∈ cornerBase a b := by
    left
    cases a <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_prod,
      mem_singleton_iff, mem_Icc, and_true] <;> constructor <;> linarith [hr.1, hr.2]
  have hnegFoot : (-(-r / 2)) • fourSpokeModelLeaf (if b then 1 else 3) =
      (0, if b then r / 2 else -r / 2) := by
    cases b <;> simp [fourSpokeModelLeaf]
    ring
  have hposFoot : (r / 2) • fourSpokeModelLeaf (if a then 0 else 2) =
      (if a then r / 2 else -r / 2, 0) := by
    cases a <;> simp [fourSpokeModelLeaf]
    ring
  constructor
  · rw [hshell _ (hγ ⟨htn.1, htn.2.trans he⟩) r hr s hs,
      hneg s hs q hq heq _ htn, hnegFoot, hread _ hp q hq (hfeet r hr q hq).1 r hr]
    congr 1
    apply Prod.ext
    · apply Prod.ext <;> cases a <;> cases b <;>
        simp [cornerExteriorPush, cornerPush] <;> ring
    · rfl
  · rw [hshell _ (hγ ⟨(neg_nonpos.mpr he).trans htp.1, htp.2⟩) r hr s hs,
      hpos s hs q hq heq _ htp, hposFoot, hread _ hn q hq (hfeet r hr q hq).2 r hr]
    congr 1
    apply Prod.ext
    · apply Prod.ext <;> cases a <;> cases b <;>
        simp [cornerExteriorPush, cornerPush] <;> ring
    · rfl

end DifferentialGeometry.Topology.PiecewiseLinear
end SynchronizedShellTraces

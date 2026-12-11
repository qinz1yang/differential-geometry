module

public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Tactic
public import DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.FineSubdivision
public import DifferentialGeometry.Topology.ContinuousMap.Cutoff
public import DifferentialGeometry.Topology.ContinuousMap.ClosedReplacement

public section

namespace DifferentialGeometry.Topology.Engulfing

open Set Metric _root_.Geometry
open scoped _root_.Topology ContinuousMap

section Blend

variable {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_local_cutoff_blend_neighborhood [NormalSpace X] (g h : C(X, F))
    {A U : Set X} (hA : IsClosed A) (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ (V : Set X) (f : C(X, F)), IsOpen V ∧ A ⊆ V ∧ closure V ⊆ U ∧
      (∀ x ∈ closure V, f x = h x) ∧ (∀ x ∉ U, f x = g x) ∧
      (∀ x, h x = g x → f x = g x) ∧ (∀ x, ‖f x - g x‖ ≤ ‖h x - g x‖) := by
  obtain ⟨V, hV, hAV, hVU⟩ := normal_exists_closure_subset hA hU hAU
  obtain ⟨f, hinner, houter, hfix, hnear, -⟩ :=
    exists_continuous_blend_eqOn_of_isClosed_subset g h isClosed_closure hU hVU
  exact ⟨V, f, hV, hAV, hVU, hinner, houter, hfix, hnear⟩

end Blend

theorem exists_subdivision_faces_near_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) {A U : Set E}
    (hA : IsCompact A) (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.space = K.space ∧
      DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.simplicialRefines L K ∧ ∀ s ∈ L.faces,
        (convexHull ℝ (s : Set E) ∩ A).Nonempty → convexHull ℝ (s : Set E) ⊆ U := by
  classical
  obtain ⟨δ, hδ, hδU⟩ := hA.exists_thickening_subset_open hU hAU
  obtain ⟨L, hL, heq, href, hmesh, -⟩ := DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.exists_fine_subdivision K hK hδ
  refine ⟨L, hL, heq, href, ?_⟩
  intro s hs hmeet x hx
  obtain ⟨a, has, haA⟩ := hmeet
  apply hδU
  apply mem_thickening_iff.mpr
  refine ⟨a, haA, ?_⟩
  exact (dist_le_diam_of_mem (s.finite_toSet.isCompact_convexHull ℝ).isBounded hx has).trans_lt
    (hmesh s hs)

theorem exists_local_replacement_subdivision
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) {A U : Set E}
    (hA : IsCompact A) (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.space = K.space ∧
      DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.simplicialRefines L K ∧ ∀ g h : C(L.space, F), ∃ f : C(L.space, F),
        (∀ x : L.space, x.1 ∉ U → f x = g x) ∧
        (∀ x, h x = g x → f x = g x) ∧ (∀ x, ‖f x - g x‖ ≤ ‖h x - g x‖) ∧
        (∀ s ∈ L.faces, (convexHull ℝ (s : Set E) ∩ A).Nonempty →
          ∀ x : L.space, x.1 ∈ convexHull ℝ (s : Set E) → f x = h x) := by
  classical
  obtain ⟨L, hL, heq, href, hfaces⟩ :=
    exists_subdivision_faces_near_compact K hK hA hU hAU
  refine ⟨L, hL, heq, href, ?_⟩
  intro g h
  let S : Finset (Finset E) := hL.toFinset.filter
    (fun s => (convexHull ℝ (s : Set E) ∩ A).Nonempty)
  let Aarg : Set L.space := ⋃ s ∈ S, Subtype.val ⁻¹' convexHull ℝ (s : Set E)
  have hAarg : IsClosed Aarg := by
    apply isClosed_biUnion_finset
    intro s hs
    exact (s.finite_toSet.isCompact_convexHull ℝ).isClosed.preimage continuous_subtype_val
  have hAargU : Aarg ⊆ Subtype.val ⁻¹' U := by
    intro x hx
    simp only [Aarg, mem_iUnion, exists_prop] at hx
    obtain ⟨s, hs, hxs⟩ := hx
    exact hfaces s (hL.mem_toFinset.mp (Finset.mem_filter.mp hs).1)
      (Finset.mem_filter.mp hs).2 hxs
  obtain ⟨f, hf, hfout, hffix, hfnear, -⟩ :=
    exists_continuous_blend_eqOn_of_isClosed_subset g h hAarg
      (hU.preimage continuous_subtype_val) hAargU
  refine ⟨f, hfout, hffix, hfnear, ?_⟩
  intro s hs hmeet x hx
  exact hf x (mem_iUnion.mpr ⟨s, mem_iUnion.mpr
    ⟨Finset.mem_filter.mpr ⟨hL.mem_toFinset.mpr hs, hmeet⟩, hx⟩⟩)

section ClosedReplacement

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

variable {F : Type*} [TopologicalSpace F]

theorem exists_chart_replacement_on_closed (e : OpenPartialHomeomorph Y F)
    {A : Set X} (hA : IsClosed A) (g : C(X, Y)) (f : C(A, F))
    (hgsource : ∀ x : A, g x ∈ e.source) (hftarget : ∀ x, f x ∈ e.target)
    (hboundary : ∀ x : A, x.1 ∈ frontier A → f x = e (g x)) :
    ∃ G : C(X, Y), (∀ x : A, G x = e.symm (f x)) ∧
      (∀ x ∉ interior A, G x = g x) ∧
      (∀ x : A, G x ∈ e.source ∧ e (G x) = f x) ∧
      (∀ x : A, f x = e (g x) → G x = g x) := by
  let f' : C(A, Y) := ⟨fun x => e.symm (f x),
    e.continuousOn_symm.comp_continuous f.continuous hftarget⟩
  have hboundary' (x : A) (hx : x.1 ∈ frontier A) : f' x = g x := by
    change e.symm (f x) = g x
    rw [hboundary x hx, e.left_inv (hgsource x)]
  obtain ⟨G, hG, hGout⟩ := exists_continuous_eqOn_of_eqOn_frontier hA g f' hboundary'
  refine ⟨G, hG, hGout, ?_, ?_⟩
  · intro x
    rw [hG x]
    exact ⟨e.map_target (hftarget x), e.right_inv (hftarget x)⟩
  · intro x hx
    rw [hG x]
    change e.symm (f x) = g x
    rw [hx, e.left_inv (hgsource x)]

end ClosedReplacement

section ChartBlend

variable {X M F : Type*} [TopologicalSpace X] [NormalSpace X] [TopologicalSpace M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_local_chart_blend (e : OpenPartialHomeomorph M F)
    {A B U : Set X} (hA : IsClosed A) (hB : IsClosed B) (hU : IsOpen U)
    (hBU : B ⊆ U) (hUA : U ⊆ interior A)
    (g : C(X, M)) (f : C(A, F)) (hgsource : ∀ x : A, g x ∈ e.source)
    {S : Set F} (hS : Convex ℝ S) (hStarget : S ⊆ e.target)
    (hgrange : ∀ x : A, e (g x) ∈ S) (hfrange : ∀ x, f x ∈ S) :
    ∃ G : C(X, M),
      (∀ x : A, x.1 ∈ B → G x = e.symm (f x)) ∧
      (∀ x ∉ U, G x = g x) ∧
      (∀ x : A, f x = e (g x) → G x = g x) ∧
      (∀ x : A, G x ∈ e.source ∧
        ‖e (G x) - e (g x)‖ ≤ ‖f x - e (g x)‖) := by
  let : NormalSpace A := hA.isClosedEmbedding_subtypeVal.normalSpace
  let gA : C(A, F) := ⟨fun x => e (g x), e.continuousOn.comp_continuous
    (g.continuous.comp continuous_subtype_val) hgsource⟩
  let Aarg : Set A := Subtype.val ⁻¹' B
  have hAarg : IsClosed Aarg := hB.preimage continuous_subtype_val
  have hUpre : IsOpen (Subtype.val ⁻¹' U : Set A) := hU.preimage continuous_subtype_val
  have hAargU : Aarg ⊆ Subtype.val ⁻¹' U := fun x hx => hBU hx
  obtain ⟨q, hqB, hqout, hqfix, hqnorm, hqconv⟩ :=
    exists_continuous_blend_eqOn_of_isClosed_subset gA f hAarg hUpre hAargU
  have hqtarget (x : A) : q x ∈ e.target := hStarget
    (hqconv S hS x (hgrange x) (hfrange x))
  have hqboundary (x : A) (hx : x.1 ∈ frontier A) : q x = e (g x) :=
    hqout x (fun hxU => hx.2 (hUA hxU))
  obtain ⟨G, hG, hGout, hGcoord, hGfix⟩ := exists_chart_replacement_on_closed
    e hA g q hgsource hqtarget hqboundary
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hG x]
    exact congrArg e.symm (hqB x hx)
  · intro x hxU
    by_cases hxA : x ∈ A
    · exact hGfix ⟨x, hxA⟩ (hqout ⟨x, hxA⟩ hxU)
    · exact hGout x (fun hi => hxA (interior_subset hi))
  · intro x hx
    exact hGfix x (hqfix x hx)
  · intro x
    refine ⟨(hGcoord x).1, ?_⟩
    rw [(hGcoord x).2]
    exact hqnorm x

end ChartBlend

end DifferentialGeometry.Topology.Engulfing

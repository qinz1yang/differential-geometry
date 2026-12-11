/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Data.Nat.Nth
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.NormalCell
public import DifferentialGeometry.Topology.PiecewiseLinear.SingularCrossingPrecomp
public import DifferentialGeometry.Topology.PiecewiseLinear.SingularCrossingSource

@[expose] public section

section
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem mem_seam_of_image_mem_of_injOn
    {Q S B : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hinj : InjOn f Q) (hSQ : S ⊆ Q) (hB : f '' S = B)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Q) (hmem : f x ∈ B) : x ∈ S := by
  rw [← hB] at hmem
  obtain ⟨x', hx', hxx'⟩ := hmem
  exact (hinj (hSQ hx') hx hxx') ▸ hx'

theorem fiber_le_two_of_glue_boundary_arc {D D₁ D₂ : SingularTwoCell M}
    {P Q B : Set (EuclideanSpace ℝ (Fin 2))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf₁ : IsPLHomeomorphOn f₁ P D₁.domain) (hf₂ : IsPLHomeomorphOn f₂ Q D₂.domain)
    (hDP : EqOn D (D₁ ∘ f₁) P) (hDQ : EqOn D (D₂ ∘ f₂) Q)
    (hdom : D.domain = P ∪ Q) (hB : f₂ '' (P ∩ Q) = B)
    (hD₁fib : ∀ y, (D₁.domain ∩ D₁ ⁻¹' {y}).encard ≤ 2)
    (hD₂inj : InjOn D₂ D₂.domain)
    (hD₂disj : ∀ x ∈ D₂.domain, x ∉ B → ∀ z ∈ D₁.domain, D₂ x ≠ D₁ z) :
    ∀ y, (D.domain ∩ D ⁻¹' {y}).encard ≤ 2 := by
  intro y
  rcases Classical.em (∃ x, x ∈ Q ∧ D x = y ∧ f₂ x ∉ B) with ⟨x₀, hx₀Q, hx₀y, hx₀B⟩ | hcase
  · have hx₀val : D₂ (f₂ x₀) = y := (hDQ hx₀Q).symm.trans hx₀y
    have hsub : D.domain ∩ D ⁻¹' {y} ⊆ Q := by
      intro z hz
      have hzd := hz.1
      rw [hdom] at hzd
      rcases hzd with hzP | hzQ
      · exact absurd ((hDP hzP).symm.trans hz.2)
          (fun h => hD₂disj (f₂ x₀) (hf₂.bijOn.mapsTo hx₀Q) hx₀B (f₁ z)
            (hf₁.bijOn.mapsTo hzP) (hx₀val.trans h.symm))
      · exact hzQ
    refine le_trans (Set.encard_le_one_iff.mpr ?_) (by norm_num)
    intro a b ha hb
    have haQ : a ∈ Q := hsub ha
    have hbQ : b ∈ Q := hsub hb
    have h1 : D₂ (f₂ a) = y := (hDQ haQ).symm.trans ha.2
    have h2 : D₂ (f₂ b) = y := (hDQ hbQ).symm.trans hb.2
    have hval : D₂ (f₂ a) = D₂ (f₂ b) := h1.trans h2.symm
    exact hf₂.bijOn.injOn haQ hbQ
      (hD₂inj (hf₂.bijOn.mapsTo haQ) (hf₂.bijOn.mapsTo hbQ) hval)
  · have hall : ∀ x ∈ Q, D x = y → f₂ x ∈ B := by
      intro x hxQ hxy
      by_contra hb
      exact hcase ⟨x, hxQ, hxy, hb⟩
    have hsub : D.domain ∩ D ⁻¹' {y} ⊆ P := by
      intro z hz
      have hzd := hz.1
      rw [hdom] at hzd
      rcases hzd with hzP | hzQ
      · exact hzP
      · exact (mem_seam_of_image_mem_of_injOn hf₂.bijOn.injOn inter_subset_right hB hzQ
          (hall z hzQ hz.2)).1
    have himg : f₁ '' (D.domain ∩ D ⁻¹' {y}) = D₁.domain ∩ D₁ ⁻¹' {y} := by
      apply Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨hf₁.bijOn.mapsTo (hsub hz), (hDP (hsub hz)).symm.trans hz.2⟩
      · rintro w ⟨hwd, hwy⟩
        obtain ⟨z, hzP, rfl⟩ := hf₁.bijOn.surjOn hwd
        refine ⟨z, ⟨?_, ?_⟩, rfl⟩
        · rw [hdom]
          exact Or.inl hzP
        · exact (hDP hzP).trans hwy
    have hcard : (D.domain ∩ D ⁻¹' {y}).encard = (D₁.domain ∩ D₁ ⁻¹' {y}).encard := by
      rw [← himg, (hf₁.bijOn.injOn.mono hsub).encard_image]
    rw [hcard]
    exact hD₁fib y

theorem injOn_of_subset_second_piece {D D₂ : SingularTwoCell M}
    {Q : Set (EuclideanSpace ℝ (Fin 2))}
    {f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf₂ : IsPLHomeomorphOn f₂ Q D₂.domain) (hDQ : EqOn D (D₂ ∘ f₂) Q)
    (hD₂inj : InjOn D₂ D₂.domain) {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : U ⊆ Q) :
    InjOn D U := by
  intro a ha b hb hab
  have haQ : a ∈ Q := hU ha
  have hbQ : b ∈ Q := hU hb
  have hval : D₂ (f₂ a) = D₂ (f₂ b) := ((hDQ haQ).symm.trans hab).trans (hDQ hbQ)
  exact hf₂.bijOn.injOn haQ hbQ
    (hD₂inj (hf₂.bijOn.mapsTo haQ) (hf₂.bijOn.mapsTo hbQ) hval)

theorem locallyInjective_of_glue_boundary_arc {D D₁ D₂ : SingularTwoCell M}
    {P Q B : Set (EuclideanSpace ℝ (Fin 2))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hPball : IsPLBall 2 P)
    (hf₁ : IsPLHomeomorphOn f₁ P D₁.domain) (hf₂ : IsPLHomeomorphOn f₂ Q D₂.domain)
    (hDP : EqOn D (D₁ ∘ f₁) P) (hDQ : EqOn D (D₂ ∘ f₂) Q)
    (hdom : D.domain = P ∪ Q) (hB : f₂ '' (P ∩ Q) = B)
    (hD₁loc : ∀ x ∈ D₁.domain, ∃ V ∈ 𝓝[D₁.domain] x, InjOn D₁ V)
    (hD₂inj : InjOn D₂ D₂.domain)
    (hD₂disj : ∀ x ∈ D₂.domain, x ∉ B → ∀ z ∈ D₁.domain, D₂ x ≠ D₁ z) :
    ∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, InjOn D U := by
  have hPclosed : IsClosed P := hPball.isPolyhedron.isCompact.isClosed
  have hPloc : IsLocallyInjective (P.domRestrict D) := by
    intro x
    obtain ⟨V, hV, hVinj⟩ := hD₁loc (f₁ x) (hf₁.bijOn.mapsTo x.property)
    have hpre : P ∩ f₁ ⁻¹' V ∈ 𝓝[P] (x : EuclideanSpace ℝ (Fin 2)) := by
      have h := mem_nhdsWithin_inter_preimage hf₁ (hf₁.bijOn.mapsTo x.property) hV
      rwa [hf₁.bijOn.invOn_invFunOn.1 x.property] at h
    obtain ⟨W, hWopen, hxW, hWsub⟩ := mem_nhdsWithin.mp hpre
    refine ⟨{z : P | (z : EuclideanSpace ℝ (Fin 2)) ∈ W}, hWopen.preimage continuous_subtype_val, hxW, ?_⟩
    intro a ha b hb hab
    have hfa : f₁ a ∈ V := (hWsub ⟨ha, a.property⟩).2
    have hfb : f₁ b ∈ V := (hWsub ⟨hb, b.property⟩).2
    have hval : D₁ (f₁ a) = D₁ (f₁ b) := ((hDP a.property).symm.trans hab).trans (hDP b.property)
    exact Subtype.ext (hf₁.bijOn.injOn a.property b.property (hVinj hfa hfb hval))
  have hQ : InjOn D Q := by
    intro a ha b hb hab
    have hfa : f₂ a ∈ D₂.domain := hf₂.bijOn.mapsTo ha
    have hfb : f₂ b ∈ D₂.domain := hf₂.bijOn.mapsTo hb
    have hval : D₂ (f₂ a) = D₂ (f₂ b) := (hDQ ha).symm.trans (hab.trans (hDQ hb))
    exact hf₂.bijOn.injOn ha hb (hD₂inj hfa hfb hval)
  have hdisj : Disjoint (D '' P) (D '' (Q \ P)) := by
    rw [Set.disjoint_left]
    rintro y hyP hyQ
    rcases hyP with ⟨a, haP, hay⟩
    rcases hyQ with ⟨b, hbQP, hby⟩
    have hbQ : b ∈ Q := hbQP.1
    have hbP : b ∉ P := hbQP.2
    have hbB : f₂ b ∉ B := fun hmem =>
      hbP (mem_seam_of_image_mem_of_injOn hf₂.bijOn.injOn inter_subset_right hB hbQ hmem).1
    exact hD₂disj (f₂ b) (hf₂.bijOn.mapsTo hbQ) hbB (f₁ a) (hf₁.bijOn.mapsTo haP)
      ((hDQ hbQ).symm.trans (hby.trans (hay.symm.trans (hDP haP))))
  have hloc : IsLocallyInjective (D.domain.domRestrict D) :=
    isLocallyInjective_of_isClosed_union (R := D.domain) hPclosed hdom.symm hPloc hQ hdisj
  intro x hx
  obtain ⟨U, hUne, hUinj⟩ := (isLocallyInjective_iff_nhds.mp hloc) ⟨x, hx⟩
  obtain ⟨u, hu, hsub⟩ := (mem_nhds_subtype D.domain ⟨x, hx⟩ U).mp hUne
  refine ⟨u ∩ D.domain, Filter.inter_mem (mem_nhdsWithin_of_mem_nhds hu) self_mem_nhdsWithin, ?_⟩
  intro a ha b hb hab
  have haU : (⟨a, ha.2⟩ : D.domain) ∈ U := hsub ha.1
  have hbU : (⟨b, hb.2⟩ : D.domain) ∈ U := hsub hb.1
  exact congrArg (fun z : D.domain => (z : EuclideanSpace ℝ (Fin 2))) (hUinj haU hbU hab)

theorem mem_first_piece_of_glue_boundary_arc {D D₁ D₂ : SingularTwoCell M}
    {P Q B : Set (EuclideanSpace ℝ (Fin 2))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf₁ : IsPLHomeomorphOn f₁ P D₁.domain) (hf₂ : IsPLHomeomorphOn f₂ Q D₂.domain)
    (hDP : EqOn D (D₁ ∘ f₁) P) (hDQ : EqOn D (D₂ ∘ f₂) Q) (hB : f₂ '' (P ∩ Q) = B)
    (hD₂inj : InjOn D₂ D₂.domain)
    (hD₂disj : ∀ x ∈ D₂.domain, x ∉ B → ∀ z ∈ D₁.domain, D₂ x ≠ D₁ z)
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ P ∪ Q) (hb : b ∈ P ∪ Q)
    (hab : D a = D b) (hne : a ≠ b) : a ∈ P ∧ b ∈ P := by
  have hcross : ∀ u ∈ P, ∀ v ∈ Q, v ∉ P → D u ≠ D v := by
    intro u huP v hvQ hvP huv
    have hvB : f₂ v ∉ B := fun hmem =>
      hvP (mem_seam_of_image_mem_of_injOn hf₂.bijOn.injOn inter_subset_right hB hvQ hmem).1
    refine hD₂disj (f₂ v) (hf₂.bijOn.mapsTo hvQ) hvB (f₁ u) (hf₁.bijOn.mapsTo huP) ?_
    exact ((hDQ hvQ).symm.trans huv.symm).trans (hDP huP)
  have key : ∀ u ∈ P ∪ Q, ∀ v ∈ P ∪ Q, D u = D v → u ≠ v → u ∈ P := by
    intro u hu v hv huv hne'
    by_contra huP
    have huQ : u ∈ Q := hu.resolve_left huP
    rcases hv with hvP | hvQ
    · exact hcross v hvP u huQ huP huv.symm
    · by_cases hvP : v ∈ P
      · exact hcross v hvP u huQ huP huv.symm
      · exact hne' (injOn_of_subset_second_piece (U := Q \ P) hf₂ hDQ hD₂inj
          (fun z hz => hz.1) ⟨huQ, huP⟩ ⟨hvQ, hvP⟩ huv)
  exact ⟨key a ha b hb hab hne, key b hb a ha hab.symm hne.symm⟩

theorem doublePointSet_of_glue_boundary_arc {D D₁ D₂ : SingularTwoCell M}
    {P Q B : Set (EuclideanSpace ℝ (Fin 2))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf₁ : IsPLHomeomorphOn f₁ P D₁.domain) (hf₂ : IsPLHomeomorphOn f₂ Q D₂.domain)
    (hDP : EqOn D (D₁ ∘ f₁) P) (hDQ : EqOn D (D₂ ∘ f₂) Q)
    (hdom : D.domain = P ∪ Q) (hB : f₂ '' (P ∩ Q) = B)
    (hD₂inj : InjOn D₂ D₂.domain)
    (hD₂disj : ∀ x ∈ D₂.domain, x ∉ B → ∀ z ∈ D₁.domain, D₂ x ≠ D₁ z) :
    doublePointSet D D.domain = doublePointSet D₁ D₁.domain := by
  have hQ : InjOn D Q := by
    intro a ha b hb hab
    have hfa : f₂ a ∈ D₂.domain := hf₂.bijOn.mapsTo ha
    have hfb : f₂ b ∈ D₂.domain := hf₂.bijOn.mapsTo hb
    have hval : D₂ (f₂ a) = D₂ (f₂ b) := (hDQ ha).symm.trans (hab.trans (hDQ hb))
    exact hf₂.bijOn.injOn ha hb (hD₂inj hfa hfb hval)
  have hdisj : Disjoint (D '' P) (D '' (Q \ P)) := by
    rw [Set.disjoint_left]
    rintro y hyP hyQ
    rcases hyP with ⟨a, haP, hay⟩
    rcases hyQ with ⟨b, hbQP, hby⟩
    have hbQ : b ∈ Q := hbQP.1
    have hbP : b ∉ P := hbQP.2
    have hbB : f₂ b ∉ B := fun hmem =>
      hbP (mem_seam_of_image_mem_of_injOn hf₂.bijOn.injOn inter_subset_right hB hbQ hmem).1
    exact hD₂disj (f₂ b) (hf₂.bijOn.mapsTo hbQ) hbB (f₁ a) (hf₁.bijOn.mapsTo haP)
      ((hDQ hbQ).symm.trans (hby.trans (hay.symm.trans (hDP haP))))
  have hDunion : doublePointSet D D.domain = doublePointSet D P := by
    simpa only [doublePointSet, DoublePointSet.doublePointSet] using
      (doublePointSet_eq_of_union (P := P) (Q := Q) (R := D.domain) hdom.symm hQ hdisj)
  have hEq : doublePointSet D P = doublePointSet (D₁ ∘ f₁) P := by
    apply Set.Subset.antisymm
    · rintro y ⟨a, ha, b, hb, hne, hay, hby⟩
      exact ⟨a, ha, b, hb, hne, (hDP ha).symm.trans hay, (hDP hb).symm.trans hby⟩
    · rintro y ⟨a, ha, b, hb, hne, hay, hby⟩
      exact ⟨a, ha, b, hb, hne, (hDP ha).trans hay, (hDP hb).trans hby⟩
  have hcomp : doublePointSet (D₁ ∘ f₁) P = doublePointSet D₁ D₁.domain := by
    simpa only [doublePointSet, DoublePointSet.doublePointSet] using
      (DoublePointSet.doublePointSet_comp_of_bijOn (f := f₁) (g := D₁) hf₁.bijOn)
  rw [hDunion, hEq, hcomp]

def normalSingularSetTriangulationCongr {D D' : SingularTwoCell M} {BdM : Set M}
    (T : NormalSingularSetTriangulation D' BdM)
    (heq : doublePointSet D D.domain = doublePointSet D' D'.domain) :
    NormalSingularSetTriangulation D BdM where
  carrier := T.carrier
  piece := T.piece
  complex := T.complex
  finite_faces := T.finite_faces
  faces_subset := T.faces_subset
  isManifoldWithBoundary := T.isManifoldWithBoundary
  map_space := by rw [heq]; exact T.map_space
  map_boundary := by rw [heq]; exact T.map_boundary

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem crossing_of_glue_boundary_arc {D D₁ D₂ : SingularTwoCell M} {BdM : Set M}
    {P Q B : Set (EuclideanSpace ℝ (Fin 2))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf₁ : IsPLHomeomorphOn f₁ P D₁.domain) (hf₂ : IsPLHomeomorphOn f₂ Q D₂.domain)
    (hDP : EqOn D (D₁ ∘ f₁) P) (hDQ : EqOn D (D₂ ∘ f₂) Q)
    (hdom : D.domain = P ∪ Q) (hB : f₂ '' (P ∩ Q) = B)
    (hD₂inj : InjOn D₂ D₂.domain)
    (hD₂disj : ∀ x ∈ D₂.domain, x ∉ B → ∀ z ∈ D₁.domain, D₂ x ≠ D₁ z)
    (hdisj : Disjoint (doublePointSet D₁ D₁.domain) (D₂ '' D₂.domain))
    (hD₁cross : ∀ y ∈ doublePointSet D₁ D₁.domain,
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (e ∘ D₁) (D₁.domain ∩ D₁ ⁻¹' e.source)
          (e '' (e.source ∩ BdM)) (e y)) :
    ∀ y ∈ doublePointSet D D.domain,
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ D ⁻¹' e.source)
          (e '' (e.source ∩ BdM)) (e y) := by
  have hdouble := doublePointSet_of_glue_boundary_arc hf₁ hf₂ hDP hDQ hdom hB hD₂inj hD₂disj
  have hluneClosed : IsClosed (D₂ '' D₂.domain) :=
    (D₂.isPLBall_domain.isPolyhedron.isCompact.image_of_continuousOn D₂.continuousOn).isClosed
  have hQP : ∀ x ∈ D.domain, D x ∉ D₂ '' D₂.domain → x ∈ P := by
    intro x hx hnot
    rw [hdom] at hx
    rcases hx with hxP | hxQ
    · exact hxP
    · exact absurd ⟨f₂ x, hf₂.bijOn.mapsTo hxQ, (hDQ hxQ).symm⟩ hnot
  intro y hy
  rw [hdouble] at hy
  obtain ⟨e, he, hye, hcross⟩ := hD₁cross y hy
  have hyO : y ∈ (D₂ '' D₂.domain)ᶜ := Set.disjoint_left.mp hdisj hy
  have hmapsTo : MapsTo f₁ (P ∩ D ⁻¹' e.source) (D₁.domain ∩ D₁ ⁻¹' e.source) := by
    intro x hx
    have hval : D₁ (f₁ x) = D x := (hDP hx.1).symm
    exact ⟨hf₁.bijOn.mapsTo hx.1, by rw [mem_preimage, hval]; exact hx.2⟩
  have hback : ∀ x ∈ P, f₁ x ∈ D₁.domain ∩ D₁ ⁻¹' e.source → x ∈ P ∩ D ⁻¹' e.source := by
    intro x hxP hmem
    exact ⟨hxP, by rw [mem_preimage, hDP hxP]; exact hmem.2⟩
  have hbij : BijOn f₁ (P ∩ D ⁻¹' e.source) (D₁.domain ∩ D₁ ⁻¹' e.source) := by
    refine ⟨hmapsTo, hf₁.bijOn.injOn.mono inter_subset_left, ?_⟩
    rintro w hw
    obtain ⟨x, hxP, rfl⟩ := hf₁.bijOn.surjOn hw.1
    exact ⟨x, hback x hxP hw, rfl⟩
  have hstep1 := hcross.precomp_bijOn_of_isPLHomeomorphOn hf₁ hbij inter_subset_left
    inter_subset_left hback
  have hstep2 : HasPLNormalDoubleCrossingAt (e ∘ D) (P ∩ D ⁻¹' e.source)
      (e '' (e.source ∩ BdM)) (e y) :=
    hstep1.congr_source fun x hx => congrArg e (hDP hx.1).symm
  refine ⟨e, he, hye, hstep2.mono_of_subset ?_ Subset.rfl ?_ ?_⟩
  · intro x hx
    exact ⟨by rw [hdom]; exact Or.inl hx.1, hx.2⟩
  · intro a ha hay
    have haD : D a = y := e.injOn ha.2 hye hay
    have hpre : D ⁻¹' (D₂ '' D₂.domain)ᶜ ∈ 𝓝[D.domain] a := by
      refine (D.continuousOn a (by rw [hdom]; exact Or.inl ha.1)).preimage_mem_nhdsWithin ?_
      rw [haD]
      exact hluneClosed.isOpen_compl.mem_nhds hyO
    obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre
    refine ⟨V, hV, ?_⟩
    rintro x ⟨⟨hxd, hxe⟩, hxV⟩
    exact ⟨hQP x hxd (hVsub ⟨hxV, hxd⟩), hxe⟩
  · have hWopen : IsOpen (e.target ∩ e.symm ⁻¹' (D₂ '' D₂.domain)ᶜ) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target hluneClosed.isOpen_compl
    have hWmem : e y ∈ e.target ∩ e.symm ⁻¹' (D₂ '' D₂.domain)ᶜ := by
      refine ⟨e.map_source hye, ?_⟩
      rw [mem_preimage, e.left_inv hye]
      exact hyO
    filter_upwards [hWopen.mem_nhds hWmem] with z hz x hx
    have hz' : e (D x) = z := hx.2
    have hval : D x = e.symm z := by
      rw [← hz', e.left_inv hx.1.2]
    exact ⟨hQP x hx.1.1 (by rw [hval]; exact hz.2), hx.1.2⟩

end DifferentialGeometry.Topology.PiecewiseLinear

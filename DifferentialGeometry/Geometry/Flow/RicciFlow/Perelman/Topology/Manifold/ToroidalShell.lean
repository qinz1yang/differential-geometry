module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.Affine
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Piecewise

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology
open scoped ContinuousMap

namespace DifferentialGeometry.Topology

private theorem frontier_eq_inter_closure_diff_of_subset_interior
    {Y : Type*} [TopologicalSpace Y] {A B : Set Y}
    (hA : IsClosed A) (hAB : A ⊆ interior B) :
    frontier A = A ∩ closure (B \ A) := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [frontier_eq_closure_inter_closure] at hx
    have hxA : x ∈ A := hA.closure_eq ▸ hx.1
    refine ⟨hxA, ?_⟩
    rw [mem_closure_iff]
    intro U hU hxU
    have hxint : x ∈ interior B := hAB hxA
    have hU' : IsOpen (U ∩ interior B) := hU.inter isOpen_interior
    have hxU' : x ∈ U ∩ interior B := ⟨hxU, hxint⟩
    obtain ⟨y, hyU, hyc⟩ := mem_closure_iff.mp hx.2 (U ∩ interior B) hU' hxU'
    exact ⟨y, hyU.1, ⟨interior_subset hyU.2, hyc⟩⟩
  · intro x hx
    have hxA : x ∈ A := hx.1
    have hxX : x ∈ closure (B \ A) := hx.2
    rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure hxA, ?_⟩
    exact closure_mono (by
      intro y hy
      exact hy.2) hxX

private theorem eq_union_closure_diff_of_isClosed
    {Y : Type*} [TopologicalSpace Y] {A B : Set Y}
    (hB : IsClosed B) (hAB : A ⊆ interior B) :
    B = A ∪ closure (B \ A) := by
  apply Set.Subset.antisymm
  · intro x hx
    by_cases hA : x ∈ A
    · exact Or.inl hA
    · exact Or.inr (subset_closure ⟨hx, hA⟩)
  · intro x hx
    obtain hx | hx := hx
    · exact interior_subset (hAB hx)
    · exact closure_minimal (fun y hy => hy.1) hB hx

open Classical in
private theorem shell_projection_eq_self_on_frontier
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set Y}
    (hfrontier : frontier A = A ∩ closure (B \ A))
    (φ : X × Set.Icc (0 : ℝ) 1 ≃ₜ closure (B \ A))
    (hfront : frontier A = Subtype.val '' (φ '' {p | (p.2 : ℝ) = 0}))
    (z : Set.Icc (0 : ℝ) 1) (hz : (z : ℝ) = 0) :
    ∀ (x : Y) (hx : x ∈ frontier A),
      (φ ((φ.symm (⟨x, hfrontier ▸ hx |>.2⟩ : closure (B \ A))).1, z) : Y) = x := by
  intro x hx
  have hxX : x ∈ closure (B \ A) := (hfrontier ▸ hx).2
  obtain ⟨y, ⟨q, hq, hqφ⟩, hxy⟩ := hfront ▸ hx
  have hy : y = (⟨x, hxX⟩ : closure (B \ A)) := by
    apply Subtype.ext
    exact hxy
  have hqeq : q = φ.symm (⟨x, hxX⟩ : closure (B \ A)) := by
    apply φ.injective
    rw [φ.apply_symm_apply]
    exact hqφ.trans hy
  have hqzero : (q.2 : ℝ) = 0 := hq
  have hqz : q.2 = z := Subtype.ext (hqzero.trans hz.symm)
  have harg : ((φ.symm (⟨x, hxX⟩ : closure (B \ A))).1, z) = q := by
    apply Prod.ext
    · exact (congrArg Prod.fst hqeq).symm
    · exact hqz.symm
  change (φ ((φ.symm (⟨x, hxX⟩ : closure (B \ A))).1, z) : Y) = x
  rw [harg]
  exact (congrArg Subtype.val hqφ).trans hxy

open Classical in
private theorem shell_coordinate_zero_on_frontier
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set Y}
    (hfrontier : frontier A = A ∩ closure (B \ A))
    (φ : X × Set.Icc (0 : ℝ) 1 ≃ₜ closure (B \ A))
    (hfront : frontier A = Subtype.val '' (φ '' {p | (p.2 : ℝ) = 0}))
    (z : Set.Icc (0 : ℝ) 1) (hz : (z : ℝ) = 0)
    (x : Y) (hx : x ∈ frontier A) :
    (φ.symm (⟨x, hfrontier ▸ hx |>.2⟩ : closure (B \ A))).2 = z := by
  have hxX : x ∈ closure (B \ A) := (hfrontier ▸ hx).2
  obtain ⟨y, ⟨q, hq, hqφ⟩, hxy⟩ := hfront ▸ hx
  have hy : y = (⟨x, hxX⟩ : closure (B \ A)) := by
    apply Subtype.ext
    exact hxy
  have hqeq : q = φ.symm (⟨x, hxX⟩ : closure (B \ A)) := by
    apply φ.injective
    rw [φ.apply_symm_apply]
    exact hqφ.trans hy
  apply Subtype.ext
  have hqzero : (q.2 : ℝ) = 0 := hq
  have hzero : ((φ.symm (⟨x, hxX⟩ : closure (B \ A))).2 : ℝ) = 0 := by
    rw [← congrArg Prod.snd hqeq]
    exact hqzero
  exact hzero.trans hz.symm

open Classical in
theorem homotopyEquiv_inclusion_of_isShell
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set Y} (hA : IsClosed A) (hB : IsClosed B) (hAB : A ⊆ interior B)
    (φ : X × Set.Icc (0 : ℝ) 1 ≃ₜ closure (B \ A))
    (hfront : frontier A = Subtype.val '' (φ '' {p | (p.2 : ℝ) = 0}))
    (_hback : frontier B = Subtype.val '' (φ '' {p | (p.2 : ℝ) = 1})) :
    ∃ e : B ≃ₕ A, Function.LeftInverse e
      (⟨Set.inclusion (fun _ hx => interior_subset (hAB hx)),
        continuous_inclusion _⟩ : C(A, B)) := by
  let Shell : Set Y := closure (B \ A)
  let U : Set Y := A ∪ Shell
  let hfrontier : frontier A = A ∩ Shell := by
    exact frontier_eq_inter_closure_diff_of_subset_interior hA hAB
  let hunion : B = U := by
    exact eq_union_closure_diff_of_isClosed hB hAB
  let z : Set.Icc (0 : ℝ) 1 := ⟨0, by constructor <;> norm_num⟩
  let g₀ : C(Shell, Y) :=
    { toFun := fun x => (φ ((φ.symm x).1, z) : Y)
      continuous_toFun := by fun_prop }
  have hg₀ : ∀ x, g₀ x ∈ frontier A := by
    intro x
    rw [hfront]
    exact ⟨φ ((φ.symm x).1, z), ⟨((φ.symm x).1, z), rfl, rfl⟩, rfl⟩
  let f : Y → Y := fun x =>
    if hx : x ∈ Shell then g₀ ⟨x, hx⟩ else x
  have hfX : ContinuousOn f Shell := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : Shell.domRestrict f = g₀ := by
      apply funext
      intro x
      change f (x : Y) = g₀ x
      simp [f]
    rw [heq]
    exact g₀.continuous
  let F : Y → Y :=
    Set.piecewise A id f
  have hFcontU : ContinuousOn F U := by
    apply ContinuousOn.piecewise (s := U) (t := A)
    · intro x hx
      have hxfront : x ∈ frontier A := hx.2
      have hxX : x ∈ Shell := (hfrontier ▸ hxfront).2
      have hfx : f x = g₀ ⟨x, hxX⟩ := by simp [f, hxX]
      rw [hfx]
      exact (shell_projection_eq_self_on_frontier hfrontier φ hfront z rfl x hxfront).symm
    · exact continuous_id.continuousOn
    · have hUX : U ∩ closure Aᶜ ⊆ Shell := by
        intro x hx
        obtain hxA | hxX := hx.1
        · have hxfront : x ∈ frontier A := by
            rw [frontier_eq_closure_inter_closure]
            exact ⟨subset_closure hxA, hx.2⟩
          exact (hfrontier ▸ hxfront).2
        · exact hxX
      exact hfX.mono hUX
  have hFmap : ∀ x ∈ U, F x ∈ A := by
    intro x hx
    by_cases hxA : x ∈ A
    · simp [F, hxA]
    · obtain hxX | hxX := hx
      · exact False.elim (hxA hxX)
      · have hfx : f x = g₀ ⟨x, hxX⟩ := by simp [f, hxX]
        rw [show F x = f x by simp [F, hxA], hfx]
        exact frontier_subset_iff_isClosed.mpr hA (hg₀ _)
  have hFcontB : ContinuousOn F B := by
    rw [hunion]
    exact hFcontU
  let hAB : A ⊆ B := fun x hx => interior_subset (hAB hx)
  let i : C(A, B) :=
    ⟨Set.inclusion hAB, continuous_inclusion hAB⟩
  let r : C(B, A) :=
    { toFun := fun x => ⟨F x, hFmap x.1 (hunion ▸ x.property)⟩
      continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp hFcontB).subtype_mk _ }
  have hri : Function.LeftInverse r i := by
    intro x
    apply Subtype.ext
    change F (x : Y) = x
    simp [F]
  let lerp : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 →
      Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun a b t =>
    ⟨AffineMap.lineMap (a : ℝ) (b : ℝ) (t : ℝ),
      (convex_Icc (0 : ℝ) 1).lineMap_mem a.property b.property t.property⟩
  let H : C(Set.Icc (0 : ℝ) 1 × Shell, Y) :=
    { toFun := fun p =>
        (φ ((φ.symm p.2).1, lerp z (φ.symm p.2).2 p.1) :
          Y)
      continuous_toFun := by
        apply continuous_subtype_val.comp
        apply φ.continuous.comp
        apply Continuous.prodMk
        · exact continuous_fst.comp (φ.symm.continuous.comp continuous_snd)
        · apply Continuous.subtype_mk
          have hb : Continuous fun p : Set.Icc (0 : ℝ) 1 × Shell =>
              ((φ.symm p.2).2 : ℝ) :=
            continuous_subtype_val.comp
              (continuous_snd.comp (φ.symm.continuous.comp continuous_snd))
          have ht : Continuous fun p : Set.Icc (0 : ℝ) 1 × Shell =>
              (p.1 : ℝ) :=
            continuous_subtype_val.comp continuous_fst
          exact AffineMap.lineMap_continuous_uncurry.comp
            (continuous_const.prodMk (hb.prodMk ht)) }
  let eProd : (Set.Icc (0 : ℝ) 1 × Shell) ≃ₜ
      ((Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ Shell) :=
    { toFun := fun p =>
        ⟨(p.1, (p.2 : Y)),
          ⟨Set.mem_univ _, p.2.property⟩⟩
      invFun := fun p =>
        (p.1.1, ⟨p.1.2, p.property.2⟩)
      left_inv := by intro p; rfl
      right_inv := by intro p; apply Subtype.ext; rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let Hf : Set.Icc (0 : ℝ) 1 × Y →
      Y := fun p =>
    if hx : p.2 ∈ Shell then H ⟨p.1, ⟨p.2, hx⟩⟩ else p.2
  have hHf : ContinuousOn Hf ((Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ Shell) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let eProdInv : C(((Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ Shell),
        Set.Icc (0 : ℝ) 1 × Shell) :=
      ⟨eProd.symm, eProd.symm.continuous⟩
    let Hsub : C(((Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ Shell),
        Y) := H.comp eProdInv
    have heq : ((Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ Shell).domRestrict Hf = Hsub := by
      apply funext
      intro p
      change Hf (p : Set.Icc (0 : ℝ) 1 × Y) = Hsub p
      have hpX : ((p : ((Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ Shell)) :
          Set.Icc (0 : ℝ) 1 × Y).2 ∈ Shell := p.property.2
      dsimp [Hsub, eProdInv]
      change Hf (p : Set.Icc (0 : ℝ) 1 × Y) = H (eProd.symm p)
      rw [show Hf (p : Set.Icc (0 : ℝ) 1 × Y) =
          H ((p : Set.Icc (0 : ℝ) 1 × Y).1,
            ⟨(p : Set.Icc (0 : ℝ) 1 × Y).2, hpX⟩) by
        simp [Hf, hpX]]
      congr 1
    rw [heq]
    exact Hsub.continuous
  have hXsub : Shell ⊆ B := by
    exact closure_minimal (fun y hy => hy.1) hB
  let P₁ : Set (Set.Icc (0 : ℝ) 1 × Y) :=
    (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ A
  let W : Set (Set.Icc (0 : ℝ) 1 × Y) :=
    (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ U
  have hWA : W = P₁ ∪ ((Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ Shell) := by
    ext p
    simp only [W, P₁, mem_prod, mem_univ, true_and, mem_union]
    constructor
    · intro hp
      exact hp.elim Or.inl Or.inr
    · intro hp
      exact hp
  let K : Set.Icc (0 : ℝ) 1 × Y →
      Y := Set.piecewise P₁ (fun p => p.2) Hf
  have hKcontW : ContinuousOn K W := by
    apply ContinuousOn.piecewise (s := W) (t := P₁)
    · intro p hp
      have hpfront : p ∈ frontier P₁ := hp.2
      rw [frontier_prod_eq] at hpfront
      have hp2 : p.2 ∈ frontier A := by
        simpa [P₁] using hpfront
      have hpX : p.2 ∈ Shell := (hfrontier ▸ hp2).2
      have hzero : lerp z z p.1 = z := by
        apply Subtype.ext
        simp [lerp]
      have hH : H ⟨p.1, ⟨p.2, hpX⟩⟩ = p.2 := by
        change (φ ((φ.symm (⟨p.2, hpX⟩ : Shell)).1,
          lerp z (φ.symm (⟨p.2, hpX⟩ : Shell)).2 p.1) :
            Y) = p.2
        rw [shell_coordinate_zero_on_frontier hfrontier φ hfront z rfl p.2 hp2]
        have hzero : lerp z z p.1 = z := by
          apply Subtype.ext
          simp [lerp]
        rw [hzero]
        exact shell_projection_eq_self_on_frontier hfrontier φ hfront z rfl p.2 hp2
      change p.2 = Hf p
      rw [show Hf p = H ⟨p.1, ⟨p.2, hpX⟩⟩ by simp [Hf, hpX], hH]
    · exact continuous_snd.continuousOn
    · have hWAcomp : W ∩ closure P₁ᶜ ⊆
          (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ Shell := by
        intro p hp
        have hAc : P₁ᶜ = (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ Aᶜ := by
          ext q
          simp [P₁]
        rw [hAc, closure_prod_eq] at hp
        obtain hpA | hpX := hp.1.2
        · have hpfront : p.2 ∈ frontier A := by
            rw [frontier_eq_closure_inter_closure]
            exact ⟨subset_closure hpA, hp.2.2⟩
          exact ⟨Set.mem_univ _, (hfrontier ▸ hpfront).2⟩
        · exact ⟨Set.mem_univ _, hpX⟩
      exact hHf.mono hWAcomp
  have hKmap : ∀ p ∈ W, K p ∈ B := by
    intro p hp
    by_cases hpA : p.2 ∈ A
    · rw [show K p = p.2 by simp [K, P₁, hpA]]
      exact hAB hpA
    · have hpX : p.2 ∈ Shell := by
        obtain hpU := hp.2
        exact hpU.resolve_left hpA
      have hHX : H ⟨p.1, ⟨p.2, hpX⟩⟩ ∈ Shell := by
        change (φ ((φ.symm (⟨p.2, hpX⟩ : Shell)).1,
          lerp z (φ.symm (⟨p.2, hpX⟩ : Shell)).2 p.1) :
            Y) ∈ Shell
        exact (φ _).property
      rw [show K p = Hf p by simp [K, P₁, hpA]]
      rw [show Hf p = H ⟨p.1, ⟨p.2, hpX⟩⟩ by simp [Hf, hpX]]
      exact hXsub hHX
  let P₂ : Set (Set.Icc (0 : ℝ) 1 × Y) :=
    (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ B
  have hP₂W : P₂ ⊆ W := by
    intro p hp
    exact ⟨Set.mem_univ _, hunion ▸ hp.2⟩
  have hKcontP₂ : ContinuousOn K P₂ := hKcontW.mono hP₂W
  let eP₂ : (Set.Icc (0 : ℝ) 1 × B) ≃ₜ P₂ :=
    { toFun := fun p =>
        ⟨(p.1, (p.2 : Y)),
          ⟨Set.mem_univ _, p.2.property⟩⟩
      invFun := fun p =>
        (p.1.1, ⟨p.1.2, p.property.2⟩)
      left_inv := by intro p; rfl
      right_inv := by intro p; apply Subtype.ext; rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let eP₂CM : C(Set.Icc (0 : ℝ) 1 × B, P₂) :=
    ⟨eP₂, eP₂.continuous⟩
  let KP₂ : C(P₂, Y) :=
    ⟨P₂.domRestrict K, hKcontP₂.domRestrict⟩
  let K₂E : C(Set.Icc (0 : ℝ) 1 × B, Y) :=
    KP₂.comp eP₂CM
  let K₂ : C(Set.Icc (0 : ℝ) 1 × B, B) :=
    { toFun := fun p =>
        ⟨K₂E p, hKmap (eP₂ p) (hP₂W (eP₂ p).property)⟩
      continuous_toFun := K₂E.continuous.subtype_mk _ }
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by constructor <;> norm_num⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by constructor <;> norm_num⟩
  have hKzero : ∀ x : B, K (t₀, (x : Y)) = F x := by
    intro x
    by_cases hxA : (x : Y) ∈ A
    · simp [K, F, P₁, t₀, hxA]
    · have hxX : (x : Y) ∈ Shell := by
        have hxU : (x : Y) ∈ U := by
          rw [← hunion]
          exact x.property
        exact hxU.resolve_left hxA
      have hlerp : lerp z (φ.symm (⟨(x : Y), hxX⟩ : Shell)).2 t₀ = z := by
        apply Subtype.ext
        simp [lerp, t₀]
      have hHzero : H ⟨t₀, ⟨(x : Y), hxX⟩⟩ =
          g₀ ⟨(x : Y), hxX⟩ := by
        change (φ ((φ.symm (⟨(x : Y), hxX⟩ : Shell)).1,
          lerp z (φ.symm (⟨(x : Y), hxX⟩ : Shell)).2 t₀) :
            Y) = g₀ ⟨(x : Y), hxX⟩
        rw [hlerp]
        rfl
      change K (t₀, (x : Y)) = F x
      rw [show K (t₀, (x : Y)) =
          Hf (t₀, (x : Y)) by simp [K, P₁, hxA]]
      rw [show Hf (t₀, (x : Y)) =
          H ⟨t₀, ⟨(x : Y), hxX⟩⟩ by simp [Hf, hxX], hHzero]
      simp [F, f, hxA, hxX]
  have hKone : ∀ x : B, K (t₁, (x : Y)) = x := by
    intro x
    by_cases hxA : (x : Y) ∈ A
    · simp [K, t₁, P₁, hxA]
    · have hxX : (x : Y) ∈ Shell := by
        have hxU : (x : Y) ∈ U := by
          rw [← hunion]
          exact x.property
        exact hxU.resolve_left hxA
      have hlerp : lerp z (φ.symm (⟨(x : Y), hxX⟩ : Shell)).2 t₁ =
          (φ.symm (⟨(x : Y), hxX⟩ : Shell)).2 := by
        apply Subtype.ext
        simp [lerp, t₁]
      have hHone : H ⟨t₁, ⟨(x : Y), hxX⟩⟩ = x := by
        change (φ ((φ.symm (⟨(x : Y), hxX⟩ : Shell)).1,
          lerp z (φ.symm (⟨(x : Y), hxX⟩ : Shell)).2 t₁) :
            Y) = x
        rw [hlerp]
        exact congrArg Subtype.val (φ.apply_symm_apply
          (⟨(x : Y), hxX⟩ : Shell))
      change K (t₁, (x : Y)) = x
      rw [show K (t₁, (x : Y)) =
          Hf (t₁, (x : Y)) by simp [K, P₁, hxA]]
      rw [show Hf (t₁, (x : Y)) =
          H ⟨t₁, ⟨(x : Y), hxX⟩⟩ by simp [Hf, hxX], hHone]
  have hleft : (r.comp i).Homotopic (ContinuousMap.id A) := by
    have heq : r.comp i = ContinuousMap.id A := by
      apply ContinuousMap.ext
      intro x
      exact hri x
    rw [heq]
  have hright : (i.comp r).Homotopic (ContinuousMap.id B) := by
    refine ⟨{
      toFun := fun p => K₂ p
      continuous_toFun := K₂.continuous_toFun
      map_zero_left := by
        intro x
        apply Subtype.ext
        change K (t₀, (x : Y)) =
          (i (r x) : Y)
        rw [hKzero]
        rfl
      map_one_left := by
        intro x
        apply Subtype.ext
        change K (t₁, (x : Y)) =
          (ContinuousMap.id B x : Y)
        rw [hKone]
        rfl }⟩
  let e : B ≃ₕ A :=
    { toFun := r
      invFun := i
      left_inv := hright
      right_inv := hleft }
  refine ⟨e, ?_⟩
  simpa [e, i, hAB] using hri


end DifferentialGeometry.Topology

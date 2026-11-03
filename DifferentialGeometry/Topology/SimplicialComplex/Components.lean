module

public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sum.Order
public import DifferentialGeometry.Topology.PiecewiseLinear.Orientation

@[expose] public section

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem isOrientable_iff_forall_simplicialComponent
    {n : ℕ} (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] :
    IsOrientable n K ↔
      ∀ c : SimplicialComponent K, IsOrientable n (simplicialComponent K c) := by
  constructor
  · intro h c
    exact h.simplicialComponent c
  · intro h
    let componentOrder : LinearOrder (SimplicialComponent K) :=
      linearOrderOfSTO WellOrderingRel
    let _ := componentOrder
    let chosen : ∀ c : SimplicialComponent K,
        CoherentOrientation n (simplicialComponent K c) :=
      fun c => Classical.choice (h c)
    let Key :=
      (SimplicialComponent K ×ₗ (ℕ ×ₗ OrderAmalgamTie E)) ⊕ₗ OrderAmalgamTie E
    let key : E → Key := fun x =>
      if hx : {x} ∈ K.faces then
        toLex (Sum.inl (toLex
          (simplicialComponentOfVertex K ⟨x, hx⟩,
            toLex (finiteOrderRank
              (chosen (simplicialComponentOfVertex K ⟨x, hx⟩)).vertexOrder
              (complexVertexFinset K) x, ⟨x⟩))))
      else toLex (Sum.inr ⟨x⟩)
    let untie : Key → E := fun z =>
      match ofLex z with
      | Sum.inl p => (ofLex (ofLex p).2).2.val
      | Sum.inr x => x.val
    have untie_key (x : E) : untie (key x) = x := by
      simp only [key]
      split <;> rfl
    have key_injective : Function.Injective key := by
      intro x y hxy
      calc
        x = untie (key x) := (untie_key x).symm
        _ = untie (key y) := congrArg untie hxy
        _ = y := untie_key y
    let r : LinearOrder E := LinearOrder.lift' key key_injective
    have key_lt_of_component_lt (c : SimplicialComponent K) {x y : E}
        (hxK : {x} ∈ K.faces) (hyK : {y} ∈ K.faces)
        (hxc : simplicialComponentOfVertex K ⟨x, hxK⟩ = c)
        (hyc : simplicialComponentOfVertex K ⟨y, hyK⟩ = c)
        (hxy : @LT.lt E (chosen c).vertexOrder.toLT x y) :
        key x < key y := by
      have hxV : x ∈ complexVertexFinset K := (mem_complexVertexFinset K x).mpr hxK
      have hrank := finiteOrderRank_lt_of_mem (chosen c).vertexOrder
        (complexVertexFinset K) hxV hxy
      dsimp only [key]
      rw [dite_eq_left hxK, dite_eq_left hyK]
      apply Sum.Lex.inl
      apply Prod.Lex.toLex_lt_toLex.mpr
      refine Or.inr ⟨hxc.trans hyc.symm, ?_⟩
      apply Prod.Lex.toLex_lt_toLex.mpr
      have hxorder :
          (chosen (simplicialComponentOfVertex K ⟨x, hxK⟩)).vertexOrder =
            (chosen c).vertexOrder :=
        congrArg (fun d => (chosen d).vertexOrder) hxc
      have hyorder :
          (chosen (simplicialComponentOfVertex K ⟨y, hyK⟩)).vertexOrder =
            (chosen c).vertexOrder :=
        congrArg (fun d => (chosen d).vertexOrder) hyc
      exact Or.inl (by rw [hxorder, hyorder]; exact hrank)
    have horder (c : SimplicialComponent K) (x y : E)
        (hx : {x} ∈ (simplicialComponent K c).faces)
        (hy : {y} ∈ (simplicialComponent K c).faces) :
        (@LT.lt E r.toLT x y ↔ @LT.lt E (chosen c).vertexOrder.toLT x y) := by
      have hxK : {x} ∈ K.faces := simplicialComponent_faces_subset K c hx
      have hyK : {y} ∈ K.faces := simplicialComponent_faces_subset K c hy
      rcases hx with ⟨hxK', vx, hvx, hvxc⟩
      rcases hy with ⟨hyK', vy, hvy, hvyc⟩
      have hxc : simplicialComponentOfVertex K ⟨x, hxK⟩ = c := by
        have hvxeq : vx = x := Finset.mem_singleton.mp hvx
        subst vx
        exact hvxc
      have hyc : simplicialComponentOfVertex K ⟨y, hyK⟩ = c := by
        have hvyeq : vy = y := Finset.mem_singleton.mp hvy
        subst vy
        exact hvyc
      change key x < key y ↔ _
      constructor
      · intro hkey
        let _ := (chosen c).vertexOrder
        rcases lt_trichotomy x y with hxy | hxy | hyx
        · exact hxy
        · subst y
          exact False.elim (lt_irrefl _ hkey)
        · have hreverse := key_lt_of_component_lt c hyK hxK hyc hxc hyx
          exact False.elim (asymm hkey hreverse)
      · exact key_lt_of_component_lt c hxK hyK hxc hyc
    let oriented : ∀ c : SimplicialComponent K,
        CoherentOrientation n (simplicialComponent K c) :=
      fun c => (chosen c).withVertexOrder r (horder c)
    let sign : Finset E → ℤ := fun s =>
      if hs : s ∈ K.faces then
        (oriented (simplicialComponentOfFace K hs)).sign s
      else 0
    refine ⟨{
      vertexOrder := r
      sign := sign
      sign_top := ?_
      coherent := ?_ }⟩
    · intro s hs hscard
      simp only [sign, dite_eq_left hs]
      exact (oriented (simplicialComponentOfFace K hs)).sign_top s
        (mem_simplicialComponentOfFace K hs) hscard
    · intro t ht htcard hne
      let c := simplicialComponentOfFace K ht
      have htC : t ∈ (simplicialComponent K c).faces :=
        mem_simplicialComponentOfFace K ht
      have hcofaces := faceCofaces_simplicialComponent K c htC (n + 1)
      have hneC : (faceCofaces (simplicialComponent K c) t (n + 1)).card ≠ 1 := by
        rwa [hcofaces]
      have hzero := (oriented c).coherent t htC htcard hneC
      rw [orientedBoundary_eq_sum_faceCofaces] at hzero ⊢
      rw [hcofaces] at hzero
      calc
        (∑ s ∈ faceCofaces K t (n + 1),
            sign s * simplexBoundaryCoefficient r s t) =
            ∑ s ∈ faceCofaces K t (n + 1),
              (oriented c).sign s * simplexBoundaryCoefficient r s t := by
          apply Finset.sum_congr rfl
          intro s hsco
          obtain ⟨hsK, -, -⟩ := (mem_faceCofaces K).mp hsco
          have hscoC : s ∈ faceCofaces (simplicialComponent K c) t (n + 1) := by
            rw [hcofaces]
            exact hsco
          have hsC := (mem_faceCofaces (simplicialComponent K c)).mp hscoC |>.1
          have hc := simplicialComponentOfFace_eq_of_mem K c hsK hsC
          have hsign : (oriented (simplicialComponentOfFace K hsK)).sign s =
              (oriented c).sign s :=
            congrArg (fun d => (oriented d).sign s) hc
          simp only [sign, dite_eq_left hsK]
          rw [hsign]
        _ = 0 := hzero


end DifferentialGeometry.Topology.PiecewiseLinear

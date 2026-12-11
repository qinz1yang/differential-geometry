module

public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.Sum.Order
public import DifferentialGeometry.Topology.PiecewiseLinear.Orientation

public section

namespace DifferentialGeometry.Topology.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem isOrientable_iff_forall_simplicialComponent
    {n : ℕ} (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] :
    PiecewiseLinear.IsOrientable n K ↔
      ∀ c : PiecewiseLinear.SimplicialComponent K, PiecewiseLinear.IsOrientable n (PiecewiseLinear.simplicialComponent K c) := by
  constructor
  · intro h c
    exact h.simplicialComponent c
  · intro h
    let componentOrder : LinearOrder (PiecewiseLinear.SimplicialComponent K) :=
      linearOrderOfSTO WellOrderingRel
    let _ := componentOrder
    let chosen : ∀ c : PiecewiseLinear.SimplicialComponent K,
        PiecewiseLinear.CoherentOrientation n (PiecewiseLinear.simplicialComponent K c) :=
      fun c => Classical.choice (h c)
    let Key :=
      (PiecewiseLinear.SimplicialComponent K ×ₗ (ℕ ×ₗ DifferentialGeometry.Topology.Order.OrderAmalgamTie E)) ⊕ₗ DifferentialGeometry.Topology.Order.OrderAmalgamTie E
    let key : E → Key := fun x =>
      if hx : {x} ∈ K.faces then
        toLex (Sum.inl (toLex
          (PiecewiseLinear.simplicialComponentOfVertex K ⟨x, hx⟩,
            toLex (DifferentialGeometry.Topology.Order.finiteOrderRank
              (chosen (PiecewiseLinear.simplicialComponentOfVertex K ⟨x, hx⟩)).vertexOrder
              (PiecewiseLinear.complexVertexFinset K) x, ⟨x⟩))))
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
    have key_lt_of_component_lt (c : PiecewiseLinear.SimplicialComponent K) {x y : E}
        (hxK : {x} ∈ K.faces) (hyK : {y} ∈ K.faces)
        (hxc : PiecewiseLinear.simplicialComponentOfVertex K ⟨x, hxK⟩ = c)
        (hyc : PiecewiseLinear.simplicialComponentOfVertex K ⟨y, hyK⟩ = c)
        (hxy : @LT.lt E (chosen c).vertexOrder.toLT x y) :
        key x < key y := by
      have hxV : x ∈ PiecewiseLinear.complexVertexFinset K := (PiecewiseLinear.mem_complexVertexFinset K x).mpr hxK
      have hrank := DifferentialGeometry.Topology.Order.finiteOrderRank_lt_of_mem (chosen c).vertexOrder
        (PiecewiseLinear.complexVertexFinset K) hxV hxy
      dsimp only [key]
      rw [dite_eq_left hxK, dite_eq_left hyK]
      apply Sum.Lex.inl
      apply Prod.Lex.toLex_lt_toLex.mpr
      refine Or.inr ⟨hxc.trans hyc.symm, ?_⟩
      apply Prod.Lex.toLex_lt_toLex.mpr
      have hxorder :
          (chosen (PiecewiseLinear.simplicialComponentOfVertex K ⟨x, hxK⟩)).vertexOrder =
            (chosen c).vertexOrder :=
        congrArg (fun d => (chosen d).vertexOrder) hxc
      have hyorder :
          (chosen (PiecewiseLinear.simplicialComponentOfVertex K ⟨y, hyK⟩)).vertexOrder =
            (chosen c).vertexOrder :=
        congrArg (fun d => (chosen d).vertexOrder) hyc
      exact Or.inl (by rw [hxorder, hyorder]; exact hrank)
    have horder (c : PiecewiseLinear.SimplicialComponent K) (x y : E)
        (hx : {x} ∈ (PiecewiseLinear.simplicialComponent K c).faces)
        (hy : {y} ∈ (PiecewiseLinear.simplicialComponent K c).faces) :
        (@LT.lt E r.toLT x y ↔ @LT.lt E (chosen c).vertexOrder.toLT x y) := by
      have hxK : {x} ∈ K.faces := PiecewiseLinear.simplicialComponent_faces_subset K c hx
      have hyK : {y} ∈ K.faces := PiecewiseLinear.simplicialComponent_faces_subset K c hy
      rcases hx with ⟨hxK', vx, hvx, hvxc⟩
      rcases hy with ⟨hyK', vy, hvy, hvyc⟩
      have hxc : PiecewiseLinear.simplicialComponentOfVertex K ⟨x, hxK⟩ = c := by
        have hvxeq : vx = x := Finset.mem_singleton.mp hvx
        subst vx
        exact hvxc
      have hyc : PiecewiseLinear.simplicialComponentOfVertex K ⟨y, hyK⟩ = c := by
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
    let oriented : ∀ c : PiecewiseLinear.SimplicialComponent K,
        PiecewiseLinear.CoherentOrientation n (PiecewiseLinear.simplicialComponent K c) :=
      fun c => (chosen c).withVertexOrder r (horder c)
    let sign : Finset E → ℤ := fun s =>
      if hs : s ∈ K.faces then
        (oriented (PiecewiseLinear.simplicialComponentOfFace K hs)).sign s
      else 0
    refine ⟨{
      vertexOrder := r
      sign := sign
      sign_top := ?_
      coherent := ?_ }⟩
    · intro s hs hscard
      simp only [sign, dite_eq_left hs]
      exact (oriented (PiecewiseLinear.simplicialComponentOfFace K hs)).sign_top s
        (PiecewiseLinear.mem_simplicialComponentOfFace K hs) hscard
    · intro t ht htcard hne
      let c := PiecewiseLinear.simplicialComponentOfFace K ht
      have htC : t ∈ (PiecewiseLinear.simplicialComponent K c).faces :=
        PiecewiseLinear.mem_simplicialComponentOfFace K ht
      have hcofaces := PiecewiseLinear.faceCofaces_simplicialComponent K c htC (n + 1)
      have hneC : (PiecewiseLinear.faceCofaces (PiecewiseLinear.simplicialComponent K c) t (n + 1)).card ≠ 1 := by
        rwa [hcofaces]
      have hzero := (oriented c).coherent t htC htcard hneC
      rw [PiecewiseLinear.orientedBoundary_eq_sum_faceCofaces] at hzero ⊢
      rw [hcofaces] at hzero
      calc
        (∑ s ∈ PiecewiseLinear.faceCofaces K t (n + 1),
            sign s * Homology.simplexBoundaryCoefficient r s t) =
            ∑ s ∈ PiecewiseLinear.faceCofaces K t (n + 1),
              (oriented c).sign s * Homology.simplexBoundaryCoefficient r s t := by
          apply Finset.sum_congr rfl
          intro s hsco
          obtain ⟨hsK, -, -⟩ := (PiecewiseLinear.mem_faceCofaces K).mp hsco
          have hscoC : s ∈ PiecewiseLinear.faceCofaces (PiecewiseLinear.simplicialComponent K c) t (n + 1) := by
            rw [hcofaces]
            exact hsco
          have hsC := (PiecewiseLinear.mem_faceCofaces (PiecewiseLinear.simplicialComponent K c)).mp hscoC |>.1
          have hc := PiecewiseLinear.simplicialComponentOfFace_eq_of_mem K c hsK hsC
          have hsign : (oriented (PiecewiseLinear.simplicialComponentOfFace K hsK)).sign s =
              (oriented c).sign s :=
            congrArg (fun d => (oriented d).sign s) hc
          simp only [sign, dite_eq_left hsK]
          rw [hsign]
        _ = 0 := hzero


end DifferentialGeometry.Topology.SimplicialComplex

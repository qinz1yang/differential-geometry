/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.FundamentalGroup.CollaredClosedCover
public import DifferentialGeometry.Topology.FundamentalGroup.SimplyConnected
public import DifferentialGeometry.Topology.VanKampen.FreeProduct
public import DifferentialGeometry.Topology.VanKampen.OpenCover
public import Mathlib.GroupTheory.SpecificGroups.ZGroup
public import DifferentialGeometry.Topology.VanKampen.TwoSidedCollarCover

public section

universe u

namespace DifferentialGeometry.Topology

open Set VanKampen

private theorem simplyConnectedSpace_or_of_open_cover_of_isMulCommutative
    {X : Type*} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    [PathConnectedSpace U] [PathConnectedSpace V] [SimplyConnectedSpace (↑(U ∩ V))]
    (x : X) (hx : x ∈ U ∩ V) (hcomm : IsMulCommutative (FundamentalGroup X x)) :
    SimplyConnectedSpace U ∨ SimplyConnectedSpace V := by
  classical
  by_contra hn
  obtain ⟨hUn, hVn⟩ := not_or.mp hn
  obtain ⟨a, ha⟩ := exists_fundamentalGroup_ne_one_of_not_simplyConnectedSpace
    hUn (leftBasepoint U x hx.1)
  obtain ⟨b, hb⟩ := exists_fundamentalGroup_ne_one_of_not_simplyConnectedSpace
    hVn (rightBasepoint V x hx.2)
  let G := fundamentalGroupFactor U V x hx
  let wa : Monoid.CoprodI.Word G := Monoid.CoprodI.Word.cons (i := false) a
    .empty (by simp [Monoid.CoprodI.Word.fstIdx, Monoid.CoprodI.Word.empty]) ha
  let wb : Monoid.CoprodI.Word G := Monoid.CoprodI.Word.cons (i := true) b
    .empty (by simp [Monoid.CoprodI.Word.fstIdx, Monoid.CoprodI.Word.empty]) hb
  let wab : Monoid.CoprodI.Word G := Monoid.CoprodI.Word.cons (i := false) a wb
    (by change some true ≠ some false; decide) ha
  let wba : Monoid.CoprodI.Word G := Monoid.CoprodI.Word.cons (i := true) b wa
    (by change some false ≠ some true; decide) hb
  let e := fundamentalGroupEquivFreeProduct U V hU hV hcover x hx
  have hprod : wab.prod = wba.prod := by
    apply e.injective
    simp only [wab, wba, wa, wb, Monoid.CoprodI.Word.prod_cons, map_mul]
    exact isMulCommutative_iff.mp hcomm _ _
  have hw : wab = wba := (Monoid.CoprodI.Word.equiv (M := G)).symm.injective hprod
  have hi := congrArg Monoid.CoprodI.Word.fstIdx hw
  simp only [wab, wba, Monoid.CoprodI.Word.fstIdx_cons, Option.some.injEq,
    Bool.false_eq_true] at hi

theorem VanKampen.TwoSidedCollarSeparation.TwoSidedCollar.simplyConnectedSpace_or_of_closed_cover_of_isMulCommutative
    {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] [SimplyConnectedSpace S]
    {e : S → X} (c : TwoSidedCollarSeparation.TwoSidedCollar e) {P Q : Set X}
    [PathConnectedSpace P] [PathConnectedSpace Q]
    (hcover : P ∪ Q = univ) (hmeet : P ∩ Q = Set.range e)
    (hPcl : closure (P \ Q) = P) (hQcl : closure (Q \ P) = Q)
    (s : S) (hcomm : IsMulCommutative (FundamentalGroup X (e s))) :
    SimplyConnectedSpace P ∨ SimplyConnectedSpace Q := by
  have hP : IsClosed P := hPcl ▸ isClosed_closure
  have hQ : IsClosed Q := hQcl ▸ isClosed_closure
  have hQP : Q ∪ P = univ := (union_comm Q P).trans hcover
  have hPf : frontier P = Set.range e :=
    (frontier_eq_inter_of_closure_sdiff_eq hcover hPcl hQcl).trans hmeet
  have hQf : frontier Q = Set.range e :=
    (frontier_eq_inter_of_closure_sdiff_eq hQP hQcl hPcl).trans
      ((inter_comm Q P).trans hmeet)
  obtain ⟨d, _, hdP, hdrQ, hUV, hUVinter⟩ :=
    c.exists_open_cover_of_closed_cover hcover hmeet hPcl hQcl
  let U := d.domainNeighborhood P
  let V := d.reverse.domainNeighborhood Q
  let _ : PathConnectedSpace U := d.pathConnectedSpace_domainNeighborhood hP hPf.subset hdP
  let _ : PathConnectedSpace V := d.reverse.pathConnectedSpace_domainNeighborhood hQ hQf.subset hdrQ
  let j : d.range ≃ₜ ↑(U ∩ V) := (Homeomorph.setCongr hUVinter).symm
  let _ : SimplyConnectedSpace (↑(U ∩ V)) :=
    (j.symm.toHomotopyEquiv.trans d.rangeHomotopyEquiv).simplyConnectedSpace
  have hx : e s ∈ U ∩ V := hUVinter.symm.subset ⟨(s, 0), d.zero_eq s⟩
  rcases simplyConnectedSpace_or_of_open_cover_of_isMulCommutative U V
      (d.isOpen_domainNeighborhood P) (d.reverse.isOpen_domainNeighborhood Q)
      hUV (e s) hx hcomm with hU | hV
  · let _ := hU
    exact Or.inl (TwoSidedCollarSeparation.TwoSidedCollar.simplyConnectedSpace_of_retract
      (d.domainInclusion hP hPf.subset) (d.domainRetraction hdP)
      (ContinuousMap.ext (d.domainRetraction_leftInverse hP hPf.subset hdP)))
  · let _ := hV
    exact Or.inr (TwoSidedCollarSeparation.TwoSidedCollar.simplyConnectedSpace_of_retract
      (d.reverse.domainInclusion hQ hQf.subset) (d.reverse.domainRetraction hdrQ)
      (ContinuousMap.ext (d.reverse.domainRetraction_leftInverse hQ hQf.subset hdrQ)))


theorem commute_fundamentalGroup_map_of_surjective {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(Y, Z)) (y : Y)
    (hs : Function.Surjective (FundamentalGroup.map f y))
    (z : FundamentalGroup Y y) (hz : ∀ g, g * z = z * g)
    (g : FundamentalGroup Z (f y)) :
    g * FundamentalGroup.map f y z = FundamentalGroup.map f y z * g := by
  obtain ⟨a, rfl⟩ := hs g
  rw [← map_mul, ← map_mul, hz]

namespace Group

theorem commute_of_injective_of_isCyclic {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) [IsCyclic H] (a b : G) : a * b = b * a := by
  apply hf
  rw [map_mul, map_mul]
  exact IsCyclic.commGroup.mul_comm _ _

theorem not_isCyclic_of_injective {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) (hG : ¬ IsCyclic G) : ¬ IsCyclic H :=
  fun _ => hG (isCyclic_of_injective f hf)

end Group

theorem commute_of_openCover {X : Type u} [TopologicalSpace X] (U V : Set X) (hU : IsOpen U)
    (hV : IsOpen V) (hcov : U ∪ V = Set.univ) (x : ↑(U ∩ V))
    [PathConnectedSpace U] [PathConnectedSpace V] [PathConnectedSpace ↑(U ∩ V)]
    (c : FundamentalGroup ↑(U ∩ V) x)
    (hcU : ∀ a : FundamentalGroup U (interToLeft U V x),
      a * FundamentalGroup.map (interToLeft U V) x c =
        FundamentalGroup.map (interToLeft U V) x c * a)
    (hcV : ∀ b : FundamentalGroup V (interToRight U V x),
      b * FundamentalGroup.map (interToRight U V) x c =
        FundamentalGroup.map (interToRight U V) x c * b)
    (g : FundamentalGroup X (subsetToAmbient (U ∩ V) x)) :
    g * FundamentalGroup.map (subsetToAmbient (U ∩ V)) x c =
      FundamentalGroup.map (subsetToAmbient (U ∩ V)) x c * g := by
  let e := fundamentalGroupEquivAmalgamatedProduct U V hU hV hcov x.1 x.2
  let φ := fundamentalGroupAmalgamation U V x.1 x.2
  have hb : FundamentalGroup.map (subsetToAmbient (U ∩ V)) x c =
      e (Monoid.PushoutI.base φ c) :=
    (fundamentalGroupEquivAmalgamatedProduct_base U V hU hV hcov x c).symm
  have hφ0 : φ false c = FundamentalGroup.map (interToLeft U V) x c := by
    change FundamentalGroup.mapOfEq (interToLeft U V)
      (rfl : interToLeft U V x = interToLeft U V x) c = _
    rw [mapOfEq_rfl]
  have hφ1 : φ true c = FundamentalGroup.map (interToRight U V) x c := by
    change FundamentalGroup.mapOfEq (interToRight U V)
      (rfl : interToRight U V x = interToRight U V x) c = _
    rw [mapOfEq_rfl]
  have hof : ∀ i a, Monoid.PushoutI.of (φ := φ) i a * Monoid.PushoutI.base φ c =
      Monoid.PushoutI.base φ c * Monoid.PushoutI.of (φ := φ) i a := by
    intro i a
    rw [← Monoid.PushoutI.of_apply_eq_base φ i c, ← map_mul, ← map_mul]
    congr 1
    cases i
    · rw [hφ0]
      exact hcU a
    · rw [hφ1]
      exact hcV a
  obtain ⟨w, rfl⟩ := e.surjective g
  rw [hb]
  change (e w * e (Monoid.PushoutI.base φ c) : FundamentalGroup X x.1) =
    e (Monoid.PushoutI.base φ c) * e w
  rw [← map_mul, ← map_mul]
  congr 1
  induction w using Monoid.PushoutI.induction_on with
  | of i a => exact hof i a
  | base c' =>
    rw [← Monoid.PushoutI.of_apply_eq_base φ false c']
    exact hof _ _
  | mul a b ha hb' => rw [mul_assoc, hb', ← mul_assoc, ha, mul_assoc]

end DifferentialGeometry.Topology

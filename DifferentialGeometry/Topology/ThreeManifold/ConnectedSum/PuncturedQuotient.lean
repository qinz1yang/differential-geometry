module

public import Mathlib.Topology.ContinuousMap.Basic
public import DifferentialGeometry.Topology.Attachment.AdjunctionHomeomorph
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.FactorBallImage
public import DifferentialGeometry.Topology.Quotient.Closed

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ConnectedSumQuotient

universe u v

abbrev PuncturedQuotient.E3 := EuclideanSpace ℝ (Fin 3)

variable {M : ConnectedClosedOrientedManifold.{u} 3}
  {N : ConnectedClosedOrientedManifold.{v} 3}
  (c : OrientedBallChart M.toClosedOrientedManifold)
  (d : OrientedBallChart N.toClosedOrientedManifold) (a : BoundaryAttachment)

private theorem exists_restricted_sum_quotientMap
    (A : Set M.Carrier) (B : Set N.Carrier)
    (hA : IsOpen A) (hB : IsOpen B)
    (U : Set (ConnectedSumQuotient c.toBallChart d.toBallChart a.1.toHomeomorph))
    (hU : IsOpen U)
    (hL : (inl c.toBallChart d.toBallChart a.1.toHomeomorph) ⁻¹' U =
      {x : c.Punctured | x.val ∈ A})
    (hR : (inr c.toBallChart d.toBallChart a.1.toHomeomorph) ⁻¹' U =
      {x : d.Punctured | x.val ∈ B}) :
    ∃ F : C(({x : c.Punctured | x.val ∉ A} ⊕ {x : d.Punctured | x.val ∉ B}), ↥(Uᶜ)),
      (∀ x, (F (Sum.inl x)).val = inl c.toBallChart d.toBallChart a.1.toHomeomorph x.val) ∧
      (∀ y, (F (Sum.inr y)).val = inr c.toBallChart d.toBallChart a.1.toHomeomorph y.val) ∧
      _root_.Topology.IsQuotientMap F := by
  let L := {x : c.Punctured | x.val ∉ A}
  let R := {x : d.Punctured | x.val ∉ B}
  have hlc : IsClosed L := (hA.preimage continuous_subtype_val).isClosed_compl
  have hrc : IsClosed R := (hB.preimage continuous_subtype_val).isClosed_compl
  let : CompactSpace L := isCompact_iff_compactSpace.mp hlc.isCompact
  let : CompactSpace R := isCompact_iff_compactSpace.mp hrc.isCompact
  let q : c.Punctured ⊕ d.Punctured →
      ConnectedSumQuotient c.toBallChart d.toBallChart a.1.toHomeomorph :=
    ConnectedSumQuotient.mk c.toBallChart d.toBallChart a.1.toHomeomorph
  have hq : _root_.Topology.IsQuotientMap q :=
    ConnectedSumQuotient.isQuotientMap_mk c.toBallChart d.toBallChart a.1.toHomeomorph
  have hc : IsClosedMap q := hq.continuous.isClosedMap
  let eL : L → ↥(q ⁻¹' U)ᶜ := fun x =>
    ⟨Sum.inl x.val, by
      intro hx
      exact x.2 ((Set.ext_iff.mp hL x.val).mp hx)⟩
  have heL : Continuous eL :=
    ((_root_.continuous_inl.comp continuous_subtype_val)).subtype_mk
      (fun x => by
        intro hx
        exact x.2 ((Set.ext_iff.mp hL x.val).mp hx))
  let eR : R → ↥(q ⁻¹' U)ᶜ := fun y =>
    ⟨Sum.inr y.val, by
      intro hy
      exact y.2 ((Set.ext_iff.mp hR y.val).mp hy)⟩
  have heR : Continuous eR :=
    ((_root_.continuous_inr.comp continuous_subtype_val)).subtype_mk
      (fun y => by
        intro hy
        exact y.2 ((Set.ext_iff.mp hR y.val).mp hy))
  let e : L ⊕ R → ↥(q ⁻¹' U)ᶜ := Sum.elim eL eR
  have he_cont : Continuous e := Continuous.sumElim heL heR
  have he_inj : Function.Injective e := by
    rintro (x | y) (x' | y') h
    · have hx : x.val = x'.val := by
        simpa [e, eL] using congrArg Subtype.val h
      exact congrArg Sum.inl (Subtype.ext hx)
    · have hx : Sum.inl x.val = Sum.inr y'.val := by
        simpa [e, eL, eR] using congrArg Subtype.val h
      exact (Sum.inl_ne_inr hx).elim
    · have hx : Sum.inr y.val = Sum.inl x'.val := by
        simpa [e, eL, eR] using congrArg Subtype.val h
      exact (Sum.inr_ne_inl hx).elim
    · have hy : y.val = y'.val := by
        simpa [e, eR] using congrArg Subtype.val h
      exact congrArg Sum.inr (Subtype.ext hy)
  have he_surj : Function.Surjective e := by
    rintro ⟨s, hs⟩
    cases s with
    | inl x =>
      have hxA : x.val ∉ A := by
        intro hxA
        exact hs ((Set.ext_iff.mp hL x).mpr hxA)
      exact ⟨Sum.inl ⟨x, hxA⟩, Subtype.ext rfl⟩
    | inr y =>
      have hyB : y.val ∉ B := by
        intro hyB
        exact hs ((Set.ext_iff.mp hR y).mpr hyB)
      exact ⟨Sum.inr ⟨y, hyB⟩, Subtype.ext rfl⟩
  have he_homeo : IsHomeomorph e := by
    rw [isHomeomorph_iff_continuous_bijective]
    exact ⟨he_cont, he_inj, he_surj⟩
  let q' : ↥(q ⁻¹' U)ᶜ → ↥(Uᶜ) := fun x => ⟨q x.val, x.2⟩
  have hq' : _root_.Topology.IsQuotientMap q' :=
    DifferentialGeometry.Topology.IsQuotientMap.restrict_preimage_compl_of_isClosedMap hq hc hU
  let F : C(L ⊕ R, ↥(Uᶜ)) :=
    { toFun := fun s => q' (e s)
      continuous_toFun := hq'.continuous.comp he_cont }
  have hqF : _root_.Topology.IsQuotientMap F :=
    hq'.comp he_homeo.isQuotientMap
  exact ⟨F, fun _ => rfl, fun _ => rfl, hqF⟩

private theorem exists_orientedBallChart_sum_family_with_complement_quotient {ι κ : Type*}
    (e : ι → OrientedBallChart M.toClosedOrientedManifold)
    (f : κ → OrientedBallChart N.toClosedOrientedManifold)
    (hec : ∀ i x, x ∈ closedBall (0 : PuncturedQuotient.E3) 2 →
      (e i).chart x ∉ c.chart '' closedBall (0 : PuncturedQuotient.E3) 1)
    (hfd : ∀ i x, x ∈ closedBall (0 : PuncturedQuotient.E3) 2 →
      (f i).chart x ∉ d.chart '' closedBall (0 : PuncturedQuotient.E3) 1)
    (he : Pairwise fun i j => Disjoint ((e i).chart '' closedBall (0 : PuncturedQuotient.E3) 2)
      ((e j).chart '' closedBall (0 : PuncturedQuotient.E3) 2))
    (hf : Pairwise fun i j => Disjoint ((f i).chart '' closedBall (0 : PuncturedQuotient.E3) 2)
      ((f j).chart '' closedBall (0 : PuncturedQuotient.E3) 2)) :
    ∃ b : ι ⊕ κ → OrientedBallChart
        (smoothConnectedSum M N c d a).toConnectedClosedOrientedManifold.toClosedOrientedManifold,
      (∀ i x, x ∈ closedBall (0 : PuncturedQuotient.E3) 2 →
        ∃ hx : (e i).chart x ∉ c.chart '' ball (0 : PuncturedQuotient.E3) 1,
          (b (Sum.inl i)).chart x = inl c.toBallChart d.toBallChart a.1.toHomeomorph
            ⟨(e i).chart x, hx⟩) ∧
      (∀ i x, x ∈ closedBall (0 : PuncturedQuotient.E3) 2 →
        ∃ hx : (f i).chart x ∉ d.chart '' ball (0 : PuncturedQuotient.E3) 1,
          (b (Sum.inr i)).chart x = inr c.toBallChart d.toBallChart a.1.toHomeomorph
            ⟨(f i).chart x, hx⟩) ∧
      (Pairwise fun i j => Disjoint ((b i).chart '' closedBall (0 : PuncturedQuotient.E3) 2)
        ((b j).chart '' closedBall (0 : PuncturedQuotient.E3) 2)) ∧
      (∀ (S : Set PuncturedQuotient.E3), S ⊆ closedBall (0 : PuncturedQuotient.E3) 2 →
        (inl c.toBallChart d.toBallChart a.1.toHomeomorph) ⁻¹'
            (⋃ i, (b i).chart '' S) =
          {x : c.Punctured | x.val ∈ ⋃ i, (e i).chart '' S}) ∧
      (∀ (S : Set PuncturedQuotient.E3), S ⊆ closedBall (0 : PuncturedQuotient.E3) 2 →
        (inr c.toBallChart d.toBallChart a.1.toHomeomorph) ⁻¹'
            (⋃ i, (b i).chart '' S) =
          {x : d.Punctured | x.val ∈ ⋃ i, (f i).chart '' S}) ∧
      ∃ F : C(({x : c.Punctured | x.val ∉ ⋃ i, (e i).chart '' ball (0 : PuncturedQuotient.E3) 1} ⊕
          {x : d.Punctured | x.val ∉ ⋃ i, (f i).chart '' ball (0 : PuncturedQuotient.E3) 1}),
          {x : ConnectedSumQuotient c.toBallChart d.toBallChart a.1.toHomeomorph |
            x ∉ ⋃ i, (b i).chart '' ball (0 : PuncturedQuotient.E3) 1}),
        (∀ x, (F (Sum.inl x)).val = inl c.toBallChart d.toBallChart a.1.toHomeomorph x.val) ∧
        (∀ y, (F (Sum.inr y)).val = inr c.toBallChart d.toBallChart a.1.toHomeomorph y.val) ∧
        (∀ x y, F (Sum.inl x) = F (Sum.inl y) ↔ x = y) ∧
        (∀ x y, F (Sum.inr x) = F (Sum.inr y) ↔ x = y) ∧
        (∀ x y, F (Sum.inl x) = F (Sum.inr y) ↔
          ∃ z, c.boundaryMap z = x.val ∧ d.boundaryMap (a.1 z) = y.val) ∧
        _root_.Topology.IsQuotientMap F := by
  obtain ⟨b, hbL, hbR, hbdisj, hL, hR⟩ :=
    exists_orientedBallChart_sum_family_preimage c d a e f hec hfd he hf
  have hball : ball (0 : PuncturedQuotient.E3) 1 ⊆ closedBall (0 : PuncturedQuotient.E3) 2 :=
    ball_subset_closedBall.trans (_root_.Metric.closedBall_subset_closedBall (by norm_num))
  obtain ⟨F, hFL, hFR, hquot⟩ := exists_restricted_sum_quotientMap c d a
    (⋃ i, (e i).chart '' ball (0 : PuncturedQuotient.E3) 1) (⋃ i, (f i).chart '' ball (0 : PuncturedQuotient.E3) 1)
    (isOpen_iUnion fun i => (e i).toBallChart.isOpen_chart_image_ball)
    (isOpen_iUnion fun i => (f i).toBallChart.isOpen_chart_image_ball)
    (⋃ i, (b i).chart '' ball (0 : PuncturedQuotient.E3) 1)
    (isOpen_iUnion fun i => (b i).toBallChart.isOpen_chart_image_ball)
    (hL _ hball) (hR _ hball)
  refine ⟨b, hbL, hbR, hbdisj, hL, hR, F, hFL, hFR, ?_, ?_, ?_, hquot⟩
  · intro x y
    constructor
    · intro h
      apply Subtype.ext
      apply inl_injective c.toBallChart d.toBallChart a.1.toHomeomorph
      exact (hFL x).symm.trans ((congrArg Subtype.val h).trans (hFL y))
    · rintro rfl
      rfl
  · intro x y
    constructor
    · intro h
      apply Subtype.ext
      apply inr_injective c.toBallChart d.toBallChart a.1.toHomeomorph
      exact (hFR x).symm.trans ((congrArg Subtype.val h).trans (hFR y))
    · rintro rfl
      rfl
  · intro x y
    constructor
    · intro h
      apply (inl_eq_inr_iff c.toBallChart d.toBallChart a.1.toHomeomorph x.val y.val).mp
      exact (hFL x).symm.trans ((congrArg Subtype.val h).trans (hFR y))
    · intro h
      apply Subtype.ext
      exact (hFL x).trans
        (((inl_eq_inr_iff c.toBallChart d.toBallChart a.1.toHomeomorph x.val y.val).mpr h).trans
          (hFR y).symm)

theorem exists_orientedBallChart_sum_family_complement_homeomorph {ι κ : Type*}
    (e : ι → OrientedBallChart M.toClosedOrientedManifold)
    (f : κ → OrientedBallChart N.toClosedOrientedManifold)
    (hec : ∀ i x, x ∈ closedBall (0 : PuncturedQuotient.E3) 2 →
      (e i).chart x ∉ c.chart '' closedBall (0 : PuncturedQuotient.E3) 1)
    (hfd : ∀ i x, x ∈ closedBall (0 : PuncturedQuotient.E3) 2 →
      (f i).chart x ∉ d.chart '' closedBall (0 : PuncturedQuotient.E3) 1)
    (he : Pairwise fun i j => Disjoint ((e i).chart '' closedBall (0 : PuncturedQuotient.E3) 2)
      ((e j).chart '' closedBall (0 : PuncturedQuotient.E3) 2))
    (hf : Pairwise fun i j => Disjoint ((f i).chart '' closedBall (0 : PuncturedQuotient.E3) 2)
      ((f j).chart '' closedBall (0 : PuncturedQuotient.E3) 2)) :
    ∃ b : ι ⊕ κ → OrientedBallChart
        (smoothConnectedSum M N c d a).toConnectedClosedOrientedManifold.toClosedOrientedManifold,
      (∀ i x, x ∈ closedBall (0 : PuncturedQuotient.E3) 2 →
        ∃ hx : (e i).chart x ∉ c.chart '' ball (0 : PuncturedQuotient.E3) 1,
          (b (Sum.inl i)).chart x = inl c.toBallChart d.toBallChart a.1.toHomeomorph
            ⟨(e i).chart x, hx⟩) ∧
      (∀ i x, x ∈ closedBall (0 : PuncturedQuotient.E3) 2 →
        ∃ hx : (f i).chart x ∉ d.chart '' ball (0 : PuncturedQuotient.E3) 1,
          (b (Sum.inr i)).chart x = inr c.toBallChart d.toBallChart a.1.toHomeomorph
            ⟨(f i).chart x, hx⟩) ∧
      (Pairwise fun i j => Disjoint ((b i).chart '' closedBall (0 : PuncturedQuotient.E3) 2)
        ((b j).chart '' closedBall (0 : PuncturedQuotient.E3) 2)) ∧
      (∀ (S : Set PuncturedQuotient.E3), S ⊆ closedBall (0 : PuncturedQuotient.E3) 2 →
        (inl c.toBallChart d.toBallChart a.1.toHomeomorph) ⁻¹'
            (⋃ i, (b i).chart '' S) =
          {x : c.Punctured | x.val ∈ ⋃ i, (e i).chart '' S}) ∧
      (∀ (S : Set PuncturedQuotient.E3), S ⊆ closedBall (0 : PuncturedQuotient.E3) 2 →
        (inr c.toBallChart d.toBallChart a.1.toHomeomorph) ⁻¹'
            (⋃ i, (b i).chart '' S) =
          {x : d.Punctured | x.val ∈ ⋃ i, (f i).chart '' S}) ∧
      ∃ (l : C(sphere (0 : PuncturedQuotient.E3) 1,
          {x : c.Punctured | x.val ∉ ⋃ i, (e i).chart '' ball (0 : PuncturedQuotient.E3) 1}))
        (r : C(sphere (0 : PuncturedQuotient.E3) 1,
          {x : d.Punctured | x.val ∉ ⋃ i, (f i).chart '' ball (0 : PuncturedQuotient.E3) 1})),
        (∀ z, (l z).val = c.boundaryMap z) ∧
        (∀ z, (r z).val = d.boundaryMap z) ∧
        ∃ H : AdjunctionSpace l (r ∘ a.1) ≃ₜ
            {x : ConnectedSumQuotient c.toBallChart d.toBallChart a.1.toHomeomorph |
              x ∉ ⋃ i, (b i).chart '' ball (0 : PuncturedQuotient.E3) 1},
          (∀ x, (H (adjunctionCell l (r ∘ a.1) x)).val =
            inl c.toBallChart d.toBallChart a.1.toHomeomorph x.val) ∧
          (∀ y, (H (adjunctionLower (i := l) (r ∘ a.1) y)).val =
            inr c.toBallChart d.toBallChart a.1.toHomeomorph y.val) := by
  obtain ⟨b, hbL, hbR, hbdisj, hL, hR, F, hFL, hFR, hLL, hRR, hLR, hquot⟩ :=
    exists_orientedBallChart_sum_family_with_complement_quotient c d a e f hec hfd he hf
  let L := {x : c.Punctured | x.val ∉ ⋃ i, (e i).chart '' ball (0 : PuncturedQuotient.E3) 1}
  let R := {x : d.Punctured | x.val ∉ ⋃ i, (f i).chart '' ball (0 : PuncturedQuotient.E3) 1}
  have hball : ball (0 : PuncturedQuotient.E3) 1 ⊆ closedBall (0 : PuncturedQuotient.E3) 2 :=
    ball_subset_closedBall.trans (_root_.Metric.closedBall_subset_closedBall (by norm_num))
  have hl (z : sphere (0 : PuncturedQuotient.E3) 1) : c.boundaryMap z ∈ L := by
    intro hz
    obtain ⟨i, x, hx, hxeq⟩ := mem_iUnion.mp hz
    exact hec i x (hball hx) ⟨z, sphere_subset_closedBall z.property, hxeq.symm⟩
  have hr (z : sphere (0 : PuncturedQuotient.E3) 1) : d.boundaryMap z ∈ R := by
    intro hz
    obtain ⟨i, x, hx, hxeq⟩ := mem_iUnion.mp hz
    exact hfd i x (hball hx) ⟨z, sphere_subset_closedBall z.property, hxeq.symm⟩
  let l : C(sphere (0 : PuncturedQuotient.E3) 1, L) :=
    ⟨fun z => ⟨c.boundaryMap z, hl z⟩, c.continuous_boundaryMap.subtype_mk hl⟩
  let r : C(sphere (0 : PuncturedQuotient.E3) 1, R) :=
    ⟨fun z => ⟨d.boundaryMap z, hr z⟩, d.continuous_boundaryMap.subtype_mk hr⟩
  have hcross (x : L) (y : R) : F (Sum.inl x) = F (Sum.inr y) ↔
      ∃ z, l z = x ∧ (r ∘ a.1) z = y := by
    constructor
    · intro h
      obtain ⟨z, hz, hz'⟩ := (hLR x y).mp h
      exact ⟨z, Subtype.ext hz, Subtype.ext hz'⟩
    · rintro ⟨z, hz, hz'⟩
      exact (hLR x y).mpr ⟨z, congrArg Subtype.val hz, congrArg Subtype.val hz'⟩
  let H := adjunctionHomeomorphOfFibers l (r ∘ a.1) F hquot
    (fun x y h => (hLL x y).mp h) (fun x y h => (hRR x y).mp h) hcross
  exact ⟨b, hbL, hbR, hbdisj, hL, hR, l, r, fun _ => rfl, fun _ => rfl,
    H, hFL, hFR⟩

end DifferentialGeometry.Topology.ConnectedSumQuotient

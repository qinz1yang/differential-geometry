module

public import Mathlib.Topology.Homeomorph.Lemmas

public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology

open Set _root_.Topology

lemma mem_iff_of_preimage_image_eq {X Q : Type*} {q : X → Q} {U : Set X}
    (hsat : q ⁻¹' (q '' U) = U) (x : X) : x ∈ U ↔ q x ∈ q '' U := by
  constructor
  · intro hx
    rw [← hsat] at hx
    exact hx
  · intro hx
    rw [← hsat]
    exact hx

theorem _root_.DifferentialGeometry.Quotient.Topology.IsQuotientMap.restrict_compl_of_isClosedMap {X Q : Type*}
    [TopologicalSpace X] [TopologicalSpace Q]
    {q : X → Q} (hq : IsQuotientMap q) (hc : IsClosedMap q) {U : Set X}
    (hU : IsOpen U) (hsat : q ⁻¹' (q '' U) = U) :
    IsQuotientMap (fun x : {x : X // x ∉ U} =>
      (⟨q x, fun hqU => x.2 ((mem_iff_of_preimage_image_eq hsat x.val).mpr hqU)⟩ :
        {y : Q // y ∉ q '' U})) := by
  let q' : {x : X // x ∉ U} → {y : Q // y ∉ q '' U} :=
    fun x => ⟨q x, fun hqU => x.2 ((mem_iff_of_preimage_image_eq hsat x.val).mpr hqU)⟩
  have hcont : Continuous q' :=
    (hq.continuous.comp (continuous_subtype_val : Continuous (Subtype.val : {x : X // x ∉ U} → X))).subtype_mk
      (fun x => fun hqU => x.2 ((mem_iff_of_preimage_image_eq hsat x.val).mpr hqU))
  have hUq : IsOpen (q '' U) :=
    (hq.isOpen_preimage (s := q '' U)).mp (by rwa [hsat])
  have hsurj : Function.Surjective q' := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hq.surjective y
    exact ⟨⟨x, fun hxU => hy ((mem_iff_of_preimage_image_eq hsat x).mp hxU)⟩,
      Subtype.ext rfl⟩
  have hclosed : IsClosedMap q' := by
    intro F hF
    obtain ⟨C, hC, hCF⟩ :=
      (isClosed_induced_iff (f := (Subtype.val : {x : X // x ∉ U} → X))).mp hF
    refine (isClosed_induced_iff (f := (Subtype.val : {y : Q // y ∉ q '' U} → Q))).mpr
      ⟨q '' C, hc C hC, ?_⟩
    ext y
    constructor
    · intro hy
      obtain ⟨c, hcC, hqeq⟩ := hy
      have hcU : c ∉ U := by
        intro hcU
        exact y.2 (hqeq ▸ mem_image_of_mem q hcU)
      refine ⟨⟨c, hcU⟩, ?_, Subtype.ext hqeq⟩
      rw [← hCF]
      exact hcC
    · rintro ⟨x, hxF, rfl⟩
      exact mem_image_of_mem q (by rwa [← hCF] at hxF)
  exact hclosed.isQuotientMap hcont hsurj

theorem _root_.DifferentialGeometry.Quotient.Topology.IsQuotientMap.restrict_preimage_compl_of_isClosedMap {X Q : Type*}
    [TopologicalSpace X] [TopologicalSpace Q] {q : X → Q}
    (hq : IsQuotientMap q) (hc : IsClosedMap q) {V : Set Q} (hV : IsOpen V) :
    IsQuotientMap (fun x : {x : X // x ∉ q ⁻¹' V} =>
      (⟨q x, x.2⟩ : {y : Q // y ∉ V})) := by
  have himage : q '' (q ⁻¹' V) = V := Set.image_preimage_eq _ hq.surjective
  have hsat : q ⁻¹' (q '' (q ⁻¹' V)) = q ⁻¹' V := by
    rw [himage]
  have hcompl : {y : Q | y ∉ q '' (q ⁻¹' V)} = {y : Q | y ∉ V} := by
    ext y
    rw [himage]
  let e : {y : Q // y ∉ q '' (q ⁻¹' V)} ≃ₜ {y : Q // y ∉ V} :=
    Homeomorph.setCongr hcompl
  have h := e.isQuotientMap.comp
    (DifferentialGeometry.Quotient.Topology.IsQuotientMap.restrict_compl_of_isClosedMap hq hc (hV.preimage hq.continuous) hsat)
  convert h using 1
  ext x
  rfl

theorem _root_.DifferentialGeometry.Quotient.Topology.IsQuotientMap.isHomeomorph_compl_of_isClosedMap {X Q : Type*}
    [TopologicalSpace X] [TopologicalSpace Q] {q : X → Q}
    (hq : IsQuotientMap q) (hc : IsClosedMap q) {U : Set X} (hU : IsOpen U)
    (hsat : q ⁻¹' (q '' U) = U) (hinj : Set.InjOn q {x : X | x ∉ U}) :
    IsHomeomorph (fun x : {x : X // x ∉ U} =>
      (⟨q x, fun hqU => x.2 ((mem_iff_of_preimage_image_eq hsat x.val).mpr hqU)⟩ :
        {y : Q // y ∉ q '' U})) := by
  rw [isHomeomorph_iff_isQuotientMap_injective]
  refine ⟨DifferentialGeometry.Quotient.Topology.IsQuotientMap.restrict_compl_of_isClosedMap hq hc hU hsat, ?_⟩
  intro x y h
  exact Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val h))


end DifferentialGeometry.Topology

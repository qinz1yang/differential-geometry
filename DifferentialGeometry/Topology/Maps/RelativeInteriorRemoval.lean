module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

set_option autoImplicit false
open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem mem_image_interior_preimage_val_iff {M : Type*} [TopologicalSpace M] {A S : Set M}
    {x : M} :
    x ∈ (Subtype.val '' interior (Subtype.val ⁻¹' S : Set A)) ↔
      x ∈ A ∧ ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ O ∩ A ⊆ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_interior] at hy
    obtain ⟨t, hts, ht, hyt⟩ := hy
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp ht
    refine ⟨y.2, O, hO, hyt, ?_⟩
    rintro z ⟨hzO, hzA⟩
    exact hts (show (⟨z, hzA⟩ : A) ∈ Subtype.val ⁻¹' O from hzO)
  · rintro ⟨hxA, O, hO, hxO, hOA⟩
    refine ⟨⟨x, hxA⟩, ?_, rfl⟩
    rw [mem_interior]
    refine ⟨Subtype.val ⁻¹' O, fun z hz => hOA ⟨hz, z.2⟩, hO.preimage continuous_subtype_val, hxO⟩

theorem mem_image_interior_inter_iff_of_mem_interior {M : Type*} [TopologicalSpace M] {M₂ X' : Set M}
    {x : M} (hx : x ∈ interior M₂) :
    x ∈ Subtype.val '' interior (Subtype.val ⁻¹' (M₂ ∩ X') : Set M₂) ↔ x ∈ interior X' := by
  rw [mem_image_interior_preimage_val_iff]
  constructor
  · rintro ⟨-, O, hO, hxO, hOA⟩
    refine mem_interior.mpr ⟨O ∩ interior M₂, fun y hy => (hOA ⟨hy.1,
      interior_subset hy.2⟩).2, hO.inter isOpen_interior, hxO, hx⟩
  · intro hxX
    exact ⟨interior_subset hx, interior X', isOpen_interior, hxX,
      fun y hy => ⟨hy.2, interior_subset hy.1⟩⟩

theorem frontier_preimage_eq_preimage_relative_frontier {M Y : Type*} [TopologicalSpace M]
    [TopologicalSpace Y] [T2Space Y] (f : M → Y) (B D K : Set Y) (Z : Set M)
    (hfc : Continuous f) (hUo : IsOpen (f ⁻¹' B)) (hKB : K ⊆ B) (hDB : D ⊆ B)
    (hKc : IsCompact K)
    (hsat : (interior Z)ᶜ ∩ f ⁻¹' B = f ⁻¹' B ∩ f ⁻¹' D)
    (hrel : ∀ {W : Set M}, W ⊆ f ⁻¹' B → IsOpen W →
      ∃ O : Set Y, IsOpen O ∧ O ∩ B = f '' W) :
    frontier (f ⁻¹' (K ∩ D)) = f ⁻¹' ((K ∩ D) \
      Subtype.val '' interior (Subtype.val ⁻¹' (K ∩ D) : Set B)) := by
  have hSeq : f ⁻¹' (K ∩ D) = (interior Z)ᶜ ∩ f ⁻¹' K := by
    apply Set.ext
    intro y
    exact ⟨fun hy => ⟨(hsat.symm.subset ⟨hDB hy.2, hy.2⟩).1, hy.1⟩,
      fun hy => ⟨hy.2, (hsat.subset ⟨hy.1, hKB hy.2⟩).2⟩⟩
  have hScl : IsClosed (f ⁻¹' (K ∩ D)) :=
    hSeq.symm ▸ isOpen_interior.isClosed_compl.inter (hKc.isClosed.preimage hfc)
  have hintS : interior (f ⁻¹' (K ∩ D)) =
      f ⁻¹' (Subtype.val '' interior (Subtype.val ⁻¹' (K ∩ D) : Set B)) := by
    apply Set.ext
    intro z
    constructor
    · intro hz
      obtain ⟨O, hO, hOB⟩ := hrel (W := interior (f ⁻¹' (K ∩ D)))
        (fun y hy => hDB (interior_subset hy).2) isOpen_interior
      have hzB : f z ∈ B := hDB (interior_subset hz).2
      have hzO : f z ∈ O ∩ B := hOB.symm.subset ⟨z, hz, rfl⟩
      refine mem_image_interior_preimage_val_iff.mpr
        ⟨hzB, O, hO, hzO.1, fun w hw => ?_⟩
      obtain ⟨y, hy, rfl⟩ := hOB.subset hw
      exact (interior_subset hy : y ∈ f ⁻¹' (K ∩ D))
    · intro hz
      obtain ⟨hzB, O, hO, hzO, hOD⟩ :=
        mem_image_interior_preimage_val_iff.mp hz
      exact mem_interior.mpr ⟨f ⁻¹' B ∩ f ⁻¹' O,
        fun y hy => hOD ⟨hy.2, hy.1⟩, hUo.inter (hO.preimage hfc), hzB, hzO⟩
  apply Set.ext
  intro z
  exact ⟨fun hz => ⟨(hScl.frontier_eq.subset hz).1,
      fun h => (hScl.frontier_eq.subset hz).2 (hintS.symm.subset h)⟩,
    fun hz => hScl.frontier_eq.symm.subset
      ⟨hz.1, fun h => hz.2 (hintS.subset h)⟩⟩

theorem relInterior_edge_iff_of_cornerModel {Y : Type*} [TopologicalSpace Y]
    {M₂ Medge U : Set Y} (hU : IsOpen U) {F : Y → ℝ × ℝ} (hF : ContinuousOn F U)
    (hopen : ∀ p ∈ U, ∀ W ∈ 𝓝 p, F '' W ∈ 𝓝 (F p))
    (hM₂ : ∀ p ∈ U, p ∈ M₂ ↔ 0 ≤ (F p).2)
    (hE : ∀ p ∈ U, p ∈ Medge ↔ 0 ≤ (F p).2 ∧ (F p).1 ≤ 0) {p : Y} (hp : p ∈ U) :
    p ∈ Subtype.val '' interior (Subtype.val ⁻¹' Medge : Set M₂) ↔
      0 ≤ (F p).2 ∧ (F p).1 < 0 := by
  rw [mem_image_interior_preimage_val_iff]
  constructor
  · rintro ⟨hpM, O, hO, hpO, hOE⟩
    have hpE := (hE p hp).mp (hOE ⟨hpO, hpM⟩)
    refine ⟨hpE.1, lt_of_le_of_ne hpE.2 fun h0 => ?_⟩
    have hW : O ∩ U ∈ 𝓝 p := (hO.inter hU).mem_nhds ⟨hpO, hp⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hopen p hp _ hW)
    have hv : ((F p).1 + r / 2, (F p).2) ∈ Metric.ball (F p) r := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
        add_sub_cancel_left, abs_of_pos (half_pos hr)]
      exact max_lt (half_lt_self hr) hr
    obtain ⟨q, ⟨hqO, hqU⟩, hqF⟩ := hball hv
    have hqM : q ∈ M₂ := by
      rw [hM₂ q hqU, hqF]
      exact hpE.1
    have hqE := (hE q hqU).mp (hOE ⟨hqO, hqM⟩)
    rw [hqF, ← h0] at hqE
    have := hqE.2
    simp only at this
    linarith
  · rintro ⟨hy, hx⟩
    refine ⟨(hM₂ p hp).mpr hy, U ∩ F ⁻¹' {v | v.1 < 0},
      hF.isOpen_inter_preimage hU (isOpen_lt continuous_fst continuous_const), ⟨hp, hx⟩, ?_⟩
    rintro q ⟨⟨hqU, hqx⟩, hqM⟩
    exact (hE q hqU).mpr ⟨(hM₂ q hqU).mp hqM, le_of_lt hqx⟩

theorem subset_interior_of_mapsTo_relInterior
    {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    {f : X → B} (hf : Continuous f) {Bs Kb : Set B} {M₁ Msl R : Set X}
    (hR : IsOpen R)
    (hRK : f '' R ⊆ Subtype.val '' interior (Subtype.val ⁻¹' Kb : Set Bs))
    (hM : M₁ ∩ f ⁻¹' Kb ⊆ Msl) :
    R ∩ M₁ ⊆ Subtype.val '' interior (Subtype.val ⁻¹' Msl : Set M₁) := by
  rintro x ⟨hxR, hxM⟩
  obtain ⟨hxB, O, hO, hxO, hOK⟩ :=
    mem_image_interior_preimage_val_iff.mp (hRK ⟨x, hxR, rfl⟩)
  refine mem_image_interior_preimage_val_iff.mpr
    ⟨hxM, R ∩ f ⁻¹' O, hR.inter (hO.preimage hf), ⟨hxR, hxO⟩, ?_⟩
  rintro y ⟨⟨hyR, hyO⟩, hyM⟩
  have hyB : f y ∈ Bs :=
    (mem_image_interior_preimage_val_iff.mp (hRK ⟨y, hyR, rfl⟩)).1
  exact hM ⟨hyM, hOK ⟨hyO, hyB⟩⟩

theorem relative_interior_removal {M : Type*} [TopologicalSpace M] (Z S : Set M)
    (hSM : S ⊆ (interior Z)ᶜ) (hreg : closure (interior S) = S)
    (hcollar : S ∩ frontier (interior Z)ᶜ ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' S : Set ↥(interior Z)ᶜ)) :
    let M₁ : Set M := (interior Z)ᶜ
    let M₂ : Set M := M₁ \ Subtype.val '' interior (Subtype.val ⁻¹' S : Set M₁)
    IsClosed M₂ ∧ Z ∪ S ∪ M₂ = univ ∧
      frontier M₂ = (frontier M₁ \ S) ∪ (frontier S \ frontier M₁) ∧
      Disjoint (frontier M₁ \ S) (frontier S \ frontier M₁) ∧
      S ∩ M₂ = frontier S \ frontier M₁ ∧
      Disjoint (interior Z) (interior S) ∧ Disjoint (interior S) (interior M₂) ∧
      Disjoint (interior Z) (interior M₂) := by
  intro M₁ M₂
  set rel : Set M := Subtype.val '' interior (Subtype.val ⁻¹' S : Set M₁) with hrel
  have hS : IsClosed S := hreg ▸ isClosed_closure
  have hM₁ : IsClosed M₁ := isOpen_interior.isClosed_compl
  have hrelS : rel ⊆ S := fun x hx => by
    obtain ⟨-, O, -, hxO, hOA⟩ := mem_image_interior_preimage_val_iff.mp hx
    obtain ⟨y, -, rfl⟩ := hx
    exact hOA ⟨hxO, y.2⟩
  have hrelM : rel ⊆ M₁ := fun x hx => (mem_image_interior_preimage_val_iff.mp hx).1
  have hintrel : interior S ⊆ rel := fun x hx =>
    mem_image_interior_preimage_val_iff.mpr
      ⟨hSM (interior_subset hx), interior S, isOpen_interior, hx,
        fun y hy => interior_subset hy.1⟩
  have hfive : S ∩ M₂ = frontier S \ frontier M₁ := by
    ext x
    constructor
    · rintro ⟨hxS, hxM₁, hxrel⟩
      refine ⟨?_, fun hxf => hxrel (hcollar ⟨hxS, hxf⟩)⟩
      rw [hS.frontier_eq]
      exact ⟨hxS, fun hint => hxrel (hintrel hint)⟩
    · rintro ⟨hxf, hxf₁⟩
      rw [hS.frontier_eq] at hxf
      have hxM₁ : x ∈ M₁ := hSM hxf.1
      have hxint₁ : x ∈ interior M₁ := by
        by_contra h
        rw [hM₁.frontier_eq] at hxf₁
        exact hxf₁ ⟨hxM₁, h⟩
      refine ⟨hxf.1, hxM₁, fun hxrel => ?_⟩
      obtain ⟨-, O, hO, hxO, hOA⟩ := mem_image_interior_preimage_val_iff.mp hxrel
      apply hxf.2
      rw [mem_interior]
      exact ⟨O ∩ interior M₁, fun y hy => hOA ⟨hy.1, interior_subset hy.2⟩,
        hO.inter isOpen_interior, hxO, hxint₁⟩
  have hM₂closed : IsClosed M₂ := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    by_cases hxM₁ : x ∈ M₁
    · have hxrel : x ∈ rel := by
        by_contra h
        exact hx ⟨hxM₁, h⟩
      obtain ⟨-, O, hO, hxO, hOA⟩ := mem_image_interior_preimage_val_iff.mp hxrel
      refine ⟨O, fun y hyO hyM₂ => hyM₂.2 ?_, hO, hxO⟩
      exact mem_image_interior_preimage_val_iff.mpr ⟨hyM₂.1, O, hO, hyO, hOA⟩
    · refine ⟨interior Z, fun y hy hyM₂ => hyM₂.1 hy, isOpen_interior, ?_⟩
      by_contra h
      exact hxM₁ h
  refine ⟨hM₂closed, ?_, ?_, ?_, hfive, ?_, ?_, ?_⟩
  · apply eq_univ_of_forall
    intro x
    by_cases hxZ : x ∈ Z
    · exact Or.inl (Or.inl hxZ)
    · have hxM₁ : x ∈ M₁ := fun hint => hxZ (interior_subset hint)
      by_cases hxrel : x ∈ rel
      · exact Or.inl (Or.inr (hrelS hxrel))
      · exact Or.inr ⟨hxM₁, hxrel⟩
  · ext x
    constructor
    · intro hx
      rw [hM₂closed.frontier_eq] at hx
      obtain ⟨hxM₂, hxint⟩ := hx
      by_cases hxf₁ : x ∈ frontier M₁
      · left
        exact ⟨hxf₁, fun hxS => hxM₂.2 (hcollar ⟨hxS, hxf₁⟩)⟩
      · right
        have hxint₁ : x ∈ interior M₁ := by
          by_contra h
          rw [hM₁.frontier_eq] at hxf₁
          exact hxf₁ ⟨hxM₂.1, h⟩
        by_cases hxS : x ∈ S
        · rw [← hfive]
          exact ⟨hxS, hxM₂⟩
        · exfalso
          apply hxint
          rw [mem_interior]
          refine ⟨interior M₁ ∩ Sᶜ, fun y hy => ⟨interior_subset hy.1, fun hyrel => hy.2 (hrelS hyrel)⟩,
            isOpen_interior.inter hS.isOpen_compl, hxint₁, hxS⟩
    · rintro (⟨hxf₁, hxS⟩ | hx)
      · rw [hM₁.frontier_eq] at hxf₁
        rw [hM₂closed.frontier_eq]
        exact ⟨⟨hxf₁.1, fun hrel' => hxS (hrelS hrel')⟩,
          fun hint => hxf₁.2 (interior_mono sdiff_subset hint)⟩
      · have hxSM₂ : x ∈ S ∩ M₂ := by rw [hfive]; exact hx
        rw [hM₂closed.frontier_eq]
        refine ⟨hxSM₂.2, fun hint => ?_⟩
        have hcl : x ∈ closure (interior S) := by rw [hreg]; exact hxSM₂.1
        obtain ⟨y, hy₁, hy₂⟩ := mem_closure_iff.mp hcl (interior M₂) isOpen_interior hint
        exact (interior_subset hy₁).2 (hintrel hy₂)
  · exact Set.disjoint_left.mpr fun x hx hx' => hx'.2 hx.1
  · exact Set.disjoint_left.mpr fun x hxZ hxS => hSM (interior_subset hxS) hxZ
  · exact Set.disjoint_left.mpr fun x hxS hxM₂ => (interior_subset hxM₂).2 (hintrel hxS)
  · exact Set.disjoint_left.mpr fun x hxZ hxM₂ => (interior_subset hxM₂).1 hxZ

theorem isCompact_relative_interior_removal {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (Z S : Set M) :
    IsCompact ((interior Z)ᶜ \
      Subtype.val '' interior (Subtype.val ⁻¹' S : Set ↥(interior Z)ᶜ)) := by
  apply IsClosed.isCompact
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  by_cases hxM₁ : x ∈ (interior Z)ᶜ
  · have hxrel : x ∈ Subtype.val '' interior (Subtype.val ⁻¹' S : Set ↥(interior Z)ᶜ) := by
      by_contra h
      exact hx ⟨hxM₁, h⟩
    obtain ⟨-, O, hO, hxO, hOA⟩ := mem_image_interior_preimage_val_iff.mp hxrel
    refine ⟨O, fun y hyO hyM₂ => hyM₂.2 ?_, hO, hxO⟩
    exact mem_image_interior_preimage_val_iff.mpr ⟨hyM₂.1, O, hO, hyO, hOA⟩
  · refine ⟨interior Z, fun y hy hyM₂ => hyM₂.1 hy, isOpen_interior, ?_⟩
    by_contra h
    exact hxM₁ h

end DifferentialGeometry.Topology

module

public import DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Coordinates.BarycentricChain
public import DifferentialGeometry.Topology.SimplicialComplex.Realization.StandardRealizationCoordinates
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.LocallyFinite

@[expose] public section

section Polyhedral_Quotient_PolyhedralQuotientBody

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Set _root_.Geometry _root_.Topology
open scoped BigOperators

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def abstractBarycentric (P : PreAbstractSimplicialComplex ι) :
    PreAbstractSimplicialComplex (Finset ι) where
  faces := {C | C.Nonempty ∧ DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Coordinates.isFaceChain C ∧ ∀ s ∈ C, s ∈ P.faces}
  isRelLowerSet_faces := by
    intro C hC
    refine ⟨hC.1, fun D hDC hD => ⟨hD, hC.2.1.mono hDC, ?_⟩⟩
    exact fun s hs => hC.2.2 s (hDC hs)

omit [DecidableEq ι] [Fintype ι] in
theorem abstractBarycentric_mono [Finite ι] {P Q : PreAbstractSimplicialComplex ι} (hPQ : P ≤ Q) :
    abstractBarycentric P ≤ abstractBarycentric Q := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  intro C hC
  exact ⟨hC.1, hC.2.1, fun s hs => hPQ (hC.2.2 s hs)⟩

omit [DecidableEq ι] [Fintype ι] [Fintype κ] in
theorem abstractBarycentric_map [Finite ι] [Finite κ] (P : PreAbstractSimplicialComplex ι) (q : ι → κ) :
    abstractBarycentric (P.map q) =
      (abstractBarycentric P).map (fun s : Finset ι => s.image q) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype κ := Fintype.ofFinite κ
  ext C
  constructor
  · intro hC
    obtain ⟨u, hu, hmax⟩ := hC.2.1.exists_largest hC.1
    obtain ⟨s, hs, hsu⟩ := hC.2.2 u hu
    change s.image q = u at hsu
    let pre : Finset κ → Finset ι := fun t => s.filter (fun i => q i ∈ t)
    have hpre : ∀ t ∈ C, (pre t).image q = t := by
      intro t ht
      ext j
      constructor
      · rintro hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        exact (Finset.mem_filter.mp hi).2
      · intro hj
        have hju : j ∈ s.image q := by
          rw [hsu]
          exact hmax t ht hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hju
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hj⟩, rfl⟩
    have hpne : ∀ t ∈ C, (pre t).Nonempty := by
      intro t ht
      exact Finset.image_nonempty.mp (show ((pre t).image q).Nonempty by
        rw [hpre t ht]
        exact hC.2.1.1 t ht)
    refine ⟨C.image pre, ⟨Finset.image_nonempty.mpr hC.1, ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro t ht
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
      exact hpne v hv
    · rintro t ht v hv
      obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨v0, hv0, rfl⟩ := Finset.mem_image.mp hv
      rcases hC.2.1.2 t0 ht0 v0 hv0 with htv | hvt
      · exact Or.inl (fun i hi => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hi).1, htv (Finset.mem_filter.mp hi).2⟩)
      · exact Or.inr (fun i hi => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hi).1, hvt (Finset.mem_filter.mp hi).2⟩)
    · intro t ht
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
      exact (P.isRelLowerSet_faces hs).2 (Finset.filter_subset _ _) (hpne v hv)
    · change (C.image pre).image (fun s : Finset ι => s.image q) = C
      ext t
      constructor
      · intro ht
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
        rwa [hpre v hv]
      · intro ht
        exact Finset.mem_image.mpr ⟨pre t, Finset.mem_image.mpr ⟨t, ht, rfl⟩, hpre t ht⟩
  · rintro ⟨C, hC, rfl⟩
    refine ⟨Finset.image_nonempty.mpr hC.1, ⟨?_, ?_⟩, ?_⟩
    · intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.image_nonempty.mpr (hC.2.1.1 s hs)
    · intro s hs t ht
      obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.mp ht
      exact (hC.2.1.2 s0 hs0 t0 ht0).imp Finset.image_subset_image Finset.image_subset_image
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨t, hC.2.2 t ht, rfl⟩

def fullVertexSubcomplex (P : PreAbstractSimplicialComplex ι) (A : Set ι) :
    PreAbstractSimplicialComplex ι where
  faces := {s | s ∈ P.faces ∧ (s : Set ι) ⊆ A}
  isRelLowerSet_faces := by
    intro s hs
    exact ⟨(P.isRelLowerSet_faces hs.1).1, fun t hts ht =>
      ⟨(P.isRelLowerSet_faces hs.1).2 hts ht, fun _ hi => hs.2 (hts hi)⟩⟩

omit [DecidableEq ι] [Fintype ι] in
theorem abstractBarycentric_subcomplex_full [Finite ι]
    {P D : PreAbstractSimplicialComplex ι} (hDP : D ≤ P) :
    abstractBarycentric D = fullVertexSubcomplex (abstractBarycentric P) D.faces := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  ext C
  constructor
  · intro hC
    exact ⟨⟨hC.1, hC.2.1, fun s hs => hDP (hC.2.2 s hs)⟩, hC.2.2⟩
  · intro hC
    exact ⟨hC.1.1, hC.1.2.1, hC.2⟩

omit [DecidableEq ι] [Fintype ι] in
theorem abstractBarycentric_fullVertexSubcomplex [Finite ι]
    (P : PreAbstractSimplicialComplex ι) (A : Set ι) :
    abstractBarycentric (fullVertexSubcomplex P A) =
      fullVertexSubcomplex (abstractBarycentric P) {s | (s : Set ι) ⊆ A} := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  ext C
  change (C.Nonempty ∧ DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Coordinates.isFaceChain C ∧ ∀ s ∈ C, s ∈ P.faces ∧ (s : Set ι) ⊆ A) ↔
    (C.Nonempty ∧ DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Coordinates.isFaceChain C ∧ ∀ s ∈ C, s ∈ P.faces) ∧ ∀ s ∈ C, (s : Set ι) ⊆ A
  aesop

theorem mem_standardRealization_fullVertexSubcomplex_iff
    (P : PreAbstractSimplicialComplex ι) (A : Set ι) {x : ι → ℝ}
    (hx : x ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization P).space) :
    x ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (fullVertexSubcomplex P A)).space ↔
      ∀ i ∉ A, x i = 0 := by
  classical
  constructor
  · intro h
    obtain ⟨s, hs, hxs⟩ := (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization_mem_space _ _).mp h
    have hzero := (DifferentialGeometry.Topology.SimplicialComplex.Realization.mem_standardFace_iff s x).mp hxs |>.2
    exact fun i hi => hzero i (fun his => hi (hs.2 his))
  · intro hzero
    obtain ⟨s, hs, hxs⟩ := (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization_mem_space _ _).mp hx
    have hcoords := (DifferentialGeometry.Topology.SimplicialComplex.Realization.mem_standardFace_iff s x).mp hxs
    let t := s.filter (fun i => i ∈ A)
    have htzero : ∀ i ∉ t, x i = 0 := by
      intro i hi
      by_cases his : i ∈ s
      · exact hzero i (fun hiA => hi (Finset.mem_filter.mpr ⟨his, hiA⟩))
      · exact hcoords.2 i his
    have htne : t.Nonempty := by
      by_contra hn
      have hte := Finset.not_nonempty_iff_eq_empty.mp hn
      have hall : ∀ i, x i = 0 := fun i => htzero i (by simp [hte])
      have hsum := hcoords.1.2
      simp [hall] at hsum
    apply (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization_mem_space _ _).mpr
    refine ⟨t, ⟨(P.isRelLowerSet_faces hs).2 (Finset.filter_subset _ _) htne,
      fun i hi => (Finset.mem_filter.mp hi).2⟩, ?_⟩
    exact (DifferentialGeometry.Topology.SimplicialComplex.Realization.mem_standardFace_iff t x).mpr ⟨hcoords.1, htzero⟩

def quotientFaceLabel (A : Set ι) (q : ι → κ) (s : Finset ι) :
    Finset κ ⊕ Finset ι := by
  classical
  exact if (s : Set ι) ⊆ A then Sum.inl (s.image q) else Sum.inr s

omit [DecidableEq ι] [Fintype ι] [Fintype κ] in
@[simp] theorem quotientFaceLabel_of_subset [Finite ι] [Finite κ] (A : Set ι) (q : ι → κ)
    {s : Finset ι} (hs : (s : Set ι) ⊆ A) :
    quotientFaceLabel A q s = Sum.inl (s.image q) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype κ := Fintype.ofFinite κ
  simp [quotientFaceLabel, hs]

omit [DecidableEq ι] [Fintype ι] [Fintype κ] in
@[simp] theorem quotientFaceLabel_of_not_subset [Finite ι] [Finite κ] (A : Set ι) (q : ι → κ)
    {s : Finset ι} (hs : ¬ (s : Set ι) ⊆ A) :
    quotientFaceLabel A q s = Sum.inr s := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype κ := Fintype.ofFinite κ
  simp [quotientFaceLabel, hs]

omit [DecidableEq ι] [Fintype ι] [Fintype κ] in
theorem quotientFaceLabel_eq_exterior_iff [Finite ι] [Finite κ] (A : Set ι) (q : ι → κ)
    {s t : Finset ι} (hs : ¬ (s : Set ι) ⊆ A) :
    quotientFaceLabel A q t = quotientFaceLabel A q s ↔ t = s := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype κ := Fintype.ofFinite κ
  by_cases ht : (t : Set ι) ⊆ A
  · have hne : t ≠ s := fun h => hs (h ▸ ht)
    simp [quotientFaceLabel, hs, ht, hne]
  · simp [quotientFaceLabel, hs, ht]

omit [DecidableEq ι] [Fintype ι] [Fintype κ] in
private theorem image_injective_on_subsets [Finite ι] [Finite κ] {q : ι → κ} {S : Set ι}
    (hq : S.InjOn q) {s t : Finset ι} (hs : (s : Set ι) ⊆ S)
    (ht : (t : Set ι) ⊆ S) (h : s.image q = t.image q) : s = t := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype κ := Fintype.ofFinite κ
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp (h ▸ Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    exact hq (ht hj) (hs hi) hji ▸ hj
  · intro hi
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp (h.symm ▸ Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    exact hq (hs hj) (ht hi) hji ▸ hj

omit [DecidableEq ι] [Fintype ι] in
private theorem inside_chain_face_subset_exterior [Finite ι] {C : Finset (Finset ι)}
    (hC : DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Coordinates.isFaceChain C) {A : Set ι} {s u : Finset ι}
    (hs : s ∈ C) (hu : u ∈ C) (hsA : (s : Set ι) ⊆ A)
    (huA : ¬ (u : Set ι) ⊆ A) : s ⊆ u := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  rcases hC.2 s hs u hu with hsu | hus
  · exact hsu
  · exact (huA (fun i hi => hsA (hus hi))).elim

omit [DecidableEq ι] [Fintype ι] [Fintype κ] in
theorem quotientFaceLabel_injOn_chain [Finite ι] [Finite κ]
    (P : PreAbstractSimplicialComplex ι) (A : Set ι) (q : ι → κ)
    (hq : ∀ u ∈ P.faces, ((u : Set ι) ∩ A).InjOn q)
    {C : Finset (Finset ι)} (hC : C ∈ (abstractBarycentric P).faces) :
    (C : Set (Finset ι)).InjOn (quotientFaceLabel A q) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype κ := Fintype.ofFinite κ
  intro s hs t ht hst
  by_cases hsA : (s : Set ι) ⊆ A
  · by_cases htA : (t : Set ι) ⊆ A
    · have heq : s.image q = t.image q := by simpa [quotientFaceLabel, hsA, htA] using hst
      rcases hC.2.1.2 s hs t ht with hsub | hsub
      · exact image_injective_on_subsets (hq t (hC.2.2 t ht))
          (fun i hi => ⟨hsub hi, hsA hi⟩) (fun i hi => ⟨hi, htA hi⟩) heq
      · exact image_injective_on_subsets (hq s (hC.2.2 s hs))
          (fun i hi => ⟨hi, hsA hi⟩) (fun i hi => ⟨hsub hi, htA hi⟩) heq
    · simp [quotientFaceLabel, hsA, htA] at hst
  · exact ((quotientFaceLabel_eq_exterior_iff A q hsA).mp hst.symm).symm

omit [Fintype ι] [Fintype κ] in
theorem quotientFaceLabel_injOn_union_of_common_exterior [Finite ι] [Finite κ]
    (P : PreAbstractSimplicialComplex ι) (A : Set ι) (q : ι → κ)
    (hq : ∀ u ∈ P.faces, ((u : Set ι) ∩ A).InjOn q)
    {C D : Finset (Finset ι)} (hC : C ∈ (abstractBarycentric P).faces)
    (hD : D ∈ (abstractBarycentric P).faces)
    {u : Finset ι} (huC : u ∈ C) (huD : u ∈ D) (huA : ¬ (u : Set ι) ⊆ A) :
    ((C ∪ D : Finset (Finset ι)) : Set (Finset ι)).InjOn (quotientFaceLabel A q) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype κ := Fintype.ofFinite κ
  have hsub : ∀ s ∈ C ∪ D, (s : Set ι) ⊆ A → s ⊆ u := by
    intro s hs hsA
    rcases Finset.mem_union.mp hs with hs | hs
    · exact inside_chain_face_subset_exterior hC.2.1 hs huC hsA huA
    · exact inside_chain_face_subset_exterior hD.2.1 hs huD hsA huA
  intro s hs t ht hst
  by_cases hsA : (s : Set ι) ⊆ A
  · by_cases htA : (t : Set ι) ⊆ A
    · apply image_injective_on_subsets (hq u (hC.2.2 u huC))
        (fun i hi => ⟨hsub s hs hsA hi, hsA hi⟩)
        (fun i hi => ⟨hsub t ht htA hi, htA hi⟩)
      simpa [quotientFaceLabel, hsA, htA] using hst
    · simp [quotientFaceLabel, hsA, htA] at hst
  · exact ((quotientFaceLabel_eq_exterior_iff A q hsA).mp hst.symm).symm

omit [Fintype κ] in
theorem quotientFaceLabel_point_fiber_outside [Finite κ]
    (P : PreAbstractSimplicialComplex ι) (A : Set ι) (q : ι → κ)
    (hq : ∀ u ∈ P.faces, ((u : Set ι) ∩ A).InjOn q)
    {x y : Finset ι → ℝ}
    (hx : x ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric P)).space)
    (hy : y ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric P)).space)
    (hxA : x ∉ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization
      (abstractBarycentric (fullVertexSubcomplex P A))).space)
    (hxy : DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward (quotientFaceLabel A q) x =
      DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward (quotientFaceLabel A q) y) : x = y := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  obtain ⟨C, hC, hxC⟩ := (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization_mem_space _ _).mp hx
  obtain ⟨D, hD, hyD⟩ := (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization_mem_space _ _).mp hy
  have hxcoords := (DifferentialGeometry.Topology.SimplicialComplex.Realization.mem_standardFace_iff C x).mp hxC
  have hycoords := (DifferentialGeometry.Topology.SimplicialComplex.Realization.mem_standardFace_iff D y).mp hyD
  have hex : ∃ u : Finset ι, ¬ (u : Set ι) ⊆ A ∧ x u ≠ 0 := by
    by_contra h
    apply hxA
    rw [abstractBarycentric_fullVertexSubcomplex]
    apply (mem_standardRealization_fullVertexSubcomplex_iff _ _ hx).mpr
    intro u hu
    by_contra hxu
    exact h ⟨u, hu, hxu⟩
  obtain ⟨u, huA, hxu⟩ := hex
  have hunique : ∀ t, quotientFaceLabel A q t = quotientFaceLabel A q u → t = u :=
    fun _ h => (quotientFaceLabel_eq_exterior_iff A q huA).mp h
  have hcoord : x u = y u := by
    have he := congrFun hxy (quotientFaceLabel A q u)
    simpa only [DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward_apply_of_unique _ hunique] using he
  have huC : u ∈ C := by
    by_contra hu
    exact hxu (hxcoords.2 u hu)
  have huD : u ∈ D := by
    by_contra hu
    exact hxu (hcoord.trans (hycoords.2 u hu))
  apply DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward_injective_of_supported (quotientFaceLabel A q)
    (quotientFaceLabel_injOn_union_of_common_exterior P A q hq hC hD huC huD huA)
    (fun i hi => hxcoords.2 i (fun hiC => hi (Finset.mem_union_left _ hiC)))
    (fun i hi => hycoords.2 i (fun hiD => hi (Finset.mem_union_right _ hiD))) hxy

omit [Fintype κ] in
theorem quotientFaceLabel_nontrivial_fiber_inside [Finite κ]
    (P : PreAbstractSimplicialComplex ι) (A : Set ι) (q : ι → κ)
    (hq : ∀ u ∈ P.faces, ((u : Set ι) ∩ A).InjOn q)
    {x y : Finset ι → ℝ}
    (hx : x ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric P)).space)
    (hy : y ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric P)).space)
    (hne : x ≠ y)
    (hxy : DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward (quotientFaceLabel A q) x =
      DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward (quotientFaceLabel A q) y) :
    x ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric (fullVertexSubcomplex P A))).space ∧
      y ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric (fullVertexSubcomplex P A))).space := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  constructor
  · by_contra hxA
    exact hne (quotientFaceLabel_point_fiber_outside P A q hq hx hy hxA hxy)
  · by_contra hyA
    exact hne (quotientFaceLabel_point_fiber_outside P A q hq hy hx hyA hxy.symm).symm

theorem quotientFaceLabel_pushforward_inside
    (P : PreAbstractSimplicialComplex ι) (A : Set ι) (q : ι → κ)
    {x : Finset ι → ℝ}
    (hx : x ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization
      (abstractBarycentric (fullVertexSubcomplex P A))).space) :
    DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward (quotientFaceLabel A q) x =
      DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward Sum.inl (DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward (fun s : Finset ι => s.image q) x) := by
  classical
  rw [abstractBarycentric_fullVertexSubcomplex] at hx
  obtain ⟨C, hC, hxC⟩ := (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization_mem_space _ _).mp hx
  have hzero : ∀ s : Finset ι, ¬ (s : Set ι) ⊆ A → x s = 0 := by
    intro s hs
    exact ((DifferentialGeometry.Topology.SimplicialComplex.Realization.mem_standardFace_iff C x).mp hxC).2 s (fun hsC => hs (hC.2 hsC))
  rw [DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward_comp_apply]
  change (∑ s, x s • Pi.single (quotientFaceLabel A q s) (1 : ℝ)) =
    ∑ s, x s • Pi.single (Sum.inl (s.image q)) (1 : ℝ)
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : (s : Set ι) ⊆ A
  · rw [quotientFaceLabel_of_subset A q hs]
  · rw [hzero s hs]
    simp

omit [Fintype κ] in
theorem quotientFaceLabel_fiber_iff [Finite κ]
    (P : PreAbstractSimplicialComplex ι) (A : Set ι) (q : ι → κ)
    (hq : ∀ u ∈ P.faces, ((u : Set ι) ∩ A).InjOn q)
    {x y : Finset ι → ℝ}
    (hx : x ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric P)).space)
    (hy : y ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric P)).space) :
    DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward (quotientFaceLabel A q) x = DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward (quotientFaceLabel A q) y ↔
      x = y ∨
        (x ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric (fullVertexSubcomplex P A))).space ∧
        y ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric (fullVertexSubcomplex P A))).space ∧
        DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward (fun s : Finset ι => s.image q) x =
          DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward (fun s : Finset ι => s.image q) y) := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  constructor
  · intro hxy
    by_cases heq : x = y
    · exact Or.inl heq
    · obtain ⟨hxA, hyA⟩ := quotientFaceLabel_nontrivial_fiber_inside P A q hq hx hy heq hxy
      refine Or.inr ⟨hxA, hyA, ?_⟩
      rw [quotientFaceLabel_pushforward_inside P A q hxA,
        quotientFaceLabel_pushforward_inside P A q hyA] at hxy
      exact DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward_injective (Sum.inl : Finset κ → Finset κ ⊕ Finset ι)
        Sum.inl_injective hxy
  · rintro (rfl | ⟨hxA, hyA, hxy⟩)
    · rfl
    · rw [quotientFaceLabel_pushforward_inside P A q hxA,
        quotientFaceLabel_pushforward_inside P A q hyA, hxy]

omit [DecidableEq ι] [Fintype ι] in
theorem abstractBarycentric_face_card_le [Finite ι] (P : PreAbstractSimplicialComplex ι) {n : ℕ}
    (hn : ∀ s ∈ P.faces, s.card ≤ n) :
    ∀ C ∈ (abstractBarycentric P).faces, C.card ≤ n := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  intro C hC
  obtain ⟨u, hu, hmax⟩ := hC.2.1.exists_largest hC.1
  have hinj : (C : Set (Finset ι)).InjOn Finset.card := by
    intro s hs t ht hcard
    rcases hC.2.1.2 s hs t ht with hsub | hsub
    · exact Finset.eq_of_subset_of_card_le hsub hcard.ge
    · exact (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
  have hsub : C.image Finset.card ⊆ Finset.Icc 1 u.card := by
    intro k hk
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (hC.2.1.1 s hs),
      Finset.card_le_card (hmax s hs)⟩
  calc
    C.card = (C.image Finset.card).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 u.card).card := Finset.card_le_card hsub
    _ = u.card := by simp
    _ ≤ n := hn u (hC.2.2 u hu)

def polyhedralQuotientComplex (P : PreAbstractSimplicialComplex ι) (A : Set ι) (q : ι → κ) :
    SimplicialComplex ℝ ((Finset κ ⊕ Finset ι) → ℝ) :=
  DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization ((abstractBarycentric P).map (quotientFaceLabel A q))

theorem polyhedralQuotientComplex_finite_faces
    (P : PreAbstractSimplicialComplex ι) (A : Set ι) (q : ι → κ) :
    (polyhedralQuotientComplex P A q).faces.Finite := DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization_finite_faces _

theorem polyhedralQuotientComplex_face_card_le
    (P : PreAbstractSimplicialComplex ι) (A : Set ι) (q : ι → κ) {n : ℕ}
    (hn : ∀ s ∈ P.faces, s.card ≤ n) :
    ∀ s ∈ (polyhedralQuotientComplex P A q).faces, s.card ≤ n := by
  apply DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization_face_card_le
  rintro s ⟨C, hC, rfl⟩
  exact Finset.card_image_le.trans (abstractBarycentric_face_card_le P hn C hC)

def polyhedralQuotientMap (P : PreAbstractSimplicialComplex ι) (A : Set ι) (q : ι → κ) :
    (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric P)).space →
      (polyhedralQuotientComplex P A q).space :=
  DifferentialGeometry.Topology.SimplicialComplex.Realization.standardVertexMap (abstractBarycentric P) (quotientFaceLabel A q)

theorem isQuotientMap_polyhedralQuotientMap
    (P : PreAbstractSimplicialComplex ι) (A : Set ι) (q : ι → κ) :
    IsQuotientMap (polyhedralQuotientMap P A q) := DifferentialGeometry.Topology.SimplicialComplex.Realization.isQuotientMap_standardVertexMap _ _

def polyhedralQuotientHomeomorph (P : PreAbstractSimplicialComplex ι) (A : Set ι) (q : ι → κ) :
    Quotient (Setoid.ker (polyhedralQuotientMap P A q)) ≃ₜ
      (polyhedralQuotientComplex P A q).space :=
  DifferentialGeometry.Topology.SimplicialComplex.Realization.standardVertexQuotientHomeomorph _ _

theorem polyhedralQuotient_inside_image
    (P : PreAbstractSimplicialComplex ι) (A : Set ι) (q : ι → κ) :
    DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward (quotientFaceLabel A q) ''
        (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric (fullVertexSubcomplex P A))).space =
      DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward (Sum.inl : Finset κ → Finset κ ⊕ Finset ι) ''
        (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric ((fullVertexSubcomplex P A).map q))).space := by
  calc
    _ = (DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward (Sum.inl : Finset κ → Finset κ ⊕ Finset ι) ∘
        DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward (fun s : Finset ι => s.image q)) ''
        (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric (fullVertexSubcomplex P A))).space :=
      Set.image_congr (fun _ hx => quotientFaceLabel_pushforward_inside P A q hx)
    _ = _ := by rw [Set.image_comp, DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward_image_space, ← abstractBarycentric_map]

def polyhedralQuotientInsideMap
    (P : PreAbstractSimplicialComplex ι) (A : Set ι) (q : ι → κ) :
    (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric ((fullVertexSubcomplex P A).map q))).space →
      (polyhedralQuotientComplex P A q).space := by
  intro y
  refine ⟨DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward Sum.inl y.val, ?_⟩
  have hy := (polyhedralQuotient_inside_image P A q).symm.subset
    (mem_image_of_mem (DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward (Sum.inl : Finset κ → Finset κ ⊕ Finset ι)) y.property)
  obtain ⟨x, hx, hxy⟩ := hy
  have hxP : x ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric P)).space :=
    DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization_mono (abstractBarycentric_mono
      (show fullVertexSubcomplex P A ≤ P from fun _ hs => hs.1)) hx
  exact hxy ▸ (DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward_image_space (abstractBarycentric P)
    (quotientFaceLabel A q)).subset (mem_image_of_mem _ hxP)

theorem isClosedEmbedding_polyhedralQuotientInsideMap
    (P : PreAbstractSimplicialComplex ι) (A : Set ι) (q : ι → κ) :
    IsClosedEmbedding (polyhedralQuotientInsideMap P A q) := by
  apply Continuous.isClosedEmbedding
  · exact ((DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward (Sum.inl : Finset κ → Finset κ ⊕ Finset ι)).continuous_of_finiteDimensional.comp
      continuous_subtype_val).subtype_mk _
  · intro x y hxy
    exact Subtype.ext (DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward_injective _ Sum.inl_injective (congrArg Subtype.val hxy))

theorem range_polyhedralQuotientInsideMap
    (P : PreAbstractSimplicialComplex ι) (A : Set ι) (q : ι → κ) :
    Set.range (polyhedralQuotientInsideMap P A q) =
      polyhedralQuotientMap P A q ''
        {x | x.val ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization
          (abstractBarycentric (fullVertexSubcomplex P A))).space} := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    have hy := (polyhedralQuotient_inside_image P A q).symm.subset
      (mem_image_of_mem (DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward (Sum.inl : Finset κ → Finset κ ⊕ Finset ι)) y.property)
    obtain ⟨x, hx, hxy⟩ := hy
    have hxP : x ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric P)).space :=
      DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization_mono (abstractBarycentric_mono
        (show fullVertexSubcomplex P A ≤ P from fun _ hs => hs.1)) hx
    exact ⟨⟨x, hxP⟩, hx, Subtype.ext hxy⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := (polyhedralQuotient_inside_image P A q).subset
      (mem_image_of_mem (DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward (quotientFaceLabel A q)) hx)
    exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩

omit [DecidableEq ι] [Fintype ι] [Fintype κ] in
theorem faceImage_injOn_barycentric_subcomplex [Finite ι] [Finite κ]
    (P D : PreAbstractSimplicialComplex ι) (q : ι → κ)
    (hq : ∀ s ∈ D.faces, (s : Set ι).InjOn q) :
    ∀ C ∈ (abstractBarycentric P).faces,
      ((C : Set (Finset ι)) ∩ D.faces).InjOn (fun s : Finset ι => s.image q) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype κ := Fintype.ofFinite κ
  intro C hC s hs t ht heq
  rcases hC.2.1.2 s hs.1 t ht.1 with hsub | hsub
  · exact image_injective_on_subsets (hq t ht.2) hsub (fun _ hi => hi) heq
  · exact image_injective_on_subsets (hq s hs.2) (fun _ hi => hi) hsub heq

def subcomplexQuotientComplex (P D : PreAbstractSimplicialComplex ι) (q : ι → κ) :
    SimplicialComplex ℝ ((Finset (Finset κ) ⊕ Finset (Finset ι)) → ℝ) :=
  polyhedralQuotientComplex (abstractBarycentric P) D.faces (fun s : Finset ι => s.image q)

def subcomplexQuotientMap (P D : PreAbstractSimplicialComplex ι) (q : ι → κ) :
    (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric (abstractBarycentric P))).space →
      (subcomplexQuotientComplex P D q).space :=
  polyhedralQuotientMap (abstractBarycentric P) D.faces (fun s : Finset ι => s.image q)

theorem subcomplexQuotientMap_fiber_iff
    (P D : PreAbstractSimplicialComplex ι) (hDP : D ≤ P) (q : ι → κ)
    (hq : ∀ s ∈ D.faces, (s : Set ι).InjOn q)
    (x y : (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric (abstractBarycentric P))).space) :
    subcomplexQuotientMap P D q x = subcomplexQuotientMap P D q y ↔
      x = y ∨
        (x.val ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric (abstractBarycentric D))).space ∧
        y.val ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric (abstractBarycentric D))).space ∧
        DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward (fun C : Finset (Finset ι) => C.image (fun s => s.image q)) x.val =
          DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward (fun C : Finset (Finset ι) => C.image (fun s => s.image q)) y.val) := by
  rw [Subtype.ext_iff]
  change DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward (quotientFaceLabel D.faces (fun s : Finset ι => s.image q)) x.val =
      DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward (quotientFaceLabel D.faces (fun s : Finset ι => s.image q)) y.val ↔ _
  rw [quotientFaceLabel_fiber_iff (abstractBarycentric P) D.faces _
    (faceImage_injOn_barycentric_subcomplex P D q hq) x.property y.property,
    ← abstractBarycentric_subcomplex_full hDP]
  simp only [Subtype.ext_iff]

theorem subcomplexQuotientComplex_finite_faces
    (P D : PreAbstractSimplicialComplex ι) (q : ι → κ) :
    (subcomplexQuotientComplex P D q).faces.Finite := polyhedralQuotientComplex_finite_faces _ _ _

theorem subcomplexQuotientComplex_face_card_le
    (P D : PreAbstractSimplicialComplex ι) (q : ι → κ) {n : ℕ}
    (hn : ∀ s ∈ P.faces, s.card ≤ n) :
    ∀ s ∈ (subcomplexQuotientComplex P D q).faces, s.card ≤ n :=
  polyhedralQuotientComplex_face_card_le _ _ _ (abstractBarycentric_face_card_le P hn)

theorem isQuotientMap_subcomplexQuotientMap
    (P D : PreAbstractSimplicialComplex ι) (q : ι → κ) :
    IsQuotientMap (subcomplexQuotientMap P D q) := isQuotientMap_polyhedralQuotientMap _ _ _

def subcomplexQuotientHomeomorph
    (P D : PreAbstractSimplicialComplex ι) (q : ι → κ) :
    Quotient (Setoid.ker (subcomplexQuotientMap P D q)) ≃ₜ
      (subcomplexQuotientComplex P D q).space :=
  polyhedralQuotientHomeomorph _ _ _

end

end DifferentialGeometry.Topology.PiecewiseLinear

end Polyhedral_Quotient_PolyhedralQuotientBody

section Polyhedral_Maps_PiecewiseLinearBody

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Set Metric _root_.Topology _root_.Geometry
open scoped ContinuousMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_affineMap_of_affineIndependent {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (w : E → F) :
    ∃ A : E →ᵃ[ℝ] F, ∀ v ∈ s, A v = w v := by
  classical
  obtain ⟨t, hst, ht, htop⟩ := exists_subset_affineIndependent_affineSpan_eq_top hs
  let b : AffineBasis t ℝ E :=
    { toFun := Subtype.val
      ind' := ht
      tot' := by simpa only [Subtype.range_coe] using htop }
  let j : s → t := fun v => ⟨v.1, hst v.2⟩
  have hj : Function.Injective j := fun v u h =>
    Subtype.ext (congrArg (fun z : t => z.1) h)
  let A : E →ᵃ[ℝ] F := ∑ v : s,
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (w v)).toAffineMap.comp (b.coord (j v))
  refine ⟨A, fun v hv => ?_⟩
  let v' : s := ⟨v, hv⟩
  have hc (u : s) : b.coord (j u) v = if u = v' then 1 else 0 := by
    change b.coord (j u) (b (j v')) = _
    rw [b.coord_apply]
    simp only [hj.eq_iff]
  have heval : A v = ∑ u : s, b.coord (j u) v • w u := by
    let ev : (E →ᵃ[ℝ] F) →+ F :=
      { toFun := fun B => B v
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact map_sum ev _ _
  rw [heval]
  simp only [hc, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rfl

variable [FiniteDimensional ℝ E]

structure VertexInterpolation (K : SimplicialComplex ℝ E) (w : E → F) where
  toContinuousMap : C(K.space, F)
  faceMap : K.faces → E →ᵃ[ℝ] F
  faceMap_vertex : ∀ (s : K.faces) (v : E), v ∈ s.1 → faceMap s v = w v
  eq_faceMap : ∀ (s : K.faces) (x : K.space),
    x.1 ∈ convexHull ℝ (s.1 : Set E) → toContinuousMap x = faceMap s x.1

noncomputable def vertexInterpolation (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (w : E → F) : VertexInterpolation K w := by
  classical
  letI : Fintype K.faces := hK.fintype
  choose A hA using (fun s : K.faces => exists_affineMap_of_affineIndependent (K.indep s.2) w)
  have agree (s t : K.faces) {x : E}
      (hs : x ∈ convexHull ℝ (s.1 : Set E)) (ht : x ∈ convexHull ℝ (t.1 : Set E)) :
      A s x = A t x := by
    apply AffineMap.eqOn_affineSpan (s := (s.1 : Set E) ∩ (t.1 : Set E))
      (fun v hv => (hA s v hv.1).trans (hA t v hv.2).symm)
    exact convexHull_subset_affineSpan _ (K.inter_subset_convexHull s.2 t.2 ⟨hs, ht⟩)
  have chooseFace (x : K.space) : ∃ s : K.faces, x.1 ∈ convexHull ℝ (s.1 : Set E) := by
    obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.mp x.2
    exact ⟨⟨s, hs⟩, hx⟩
  choose face hface using chooseFace
  let f : K.space → F := fun x => A (face x) x.1
  have f_eq (s : K.faces) (x : K.space) (hx : x.1 ∈ convexHull ℝ (s.1 : Set E)) :
      f x = A s x.1 := agree (face x) s (hface x) hx
  let C (s : K.faces) : Set K.space := Subtype.val ⁻¹' convexHull ℝ (s.1 : Set E)
  have hcover : ⋃ s, C s = univ := by
    ext x
    exact iff_true_intro (mem_iUnion.mpr ⟨face x, hface x⟩)
  have hclosed (s : K.faces) : IsClosed (C s) :=
    (s.1.finite_toSet.isClosed_convexHull ℝ).preimage continuous_subtype_val
  have hcontinuous (s : K.faces) : ContinuousOn f (C s) :=
    ((A s).continuous_of_finiteDimensional.comp continuous_subtype_val).continuousOn.congr
      (fun x hx => f_eq s x hx)
  have hf : Continuous f :=
    (locallyFinite_of_finite C).continuous hcover hclosed hcontinuous
  exact ⟨⟨f, hf⟩, A, hA, f_eq⟩

noncomputable def interpolateVertices (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (w : E → F) : C(K.space, F) := (vertexInterpolation K hK w).toContinuousMap

theorem interpolateVertices_affineOn (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (w : E → F) (s : K.faces) :
    ∃ A : E →ᵃ[ℝ] F, (∀ v ∈ s.1, A v = w v) ∧
      ∀ x : K.space, x.1 ∈ convexHull ℝ (s.1 : Set E) → interpolateVertices K hK w x = A x.1 :=
  ⟨(vertexInterpolation K hK w).faceMap s,
    (vertexInterpolation K hK w).faceMap_vertex s,
    (vertexInterpolation K hK w).eq_faceMap s⟩

theorem interpolateVertices_vertex (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (w : E → F) (v : E) (hv : v ∈ K.vertices) :
    interpolateVertices K hK w ⟨v, K.vertices_subset_space hv⟩ = w v := by
  obtain ⟨A, hA, hf⟩ := interpolateVertices_affineOn K hK w ⟨{v}, hv⟩
  rw [hf _ (by simp)]
  exact hA v (Finset.mem_singleton_self v)

theorem interpolateVertices_mem_convexHull (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (w : E → F) (s : K.faces) (x : K.space) (hx : x.1 ∈ convexHull ℝ (s.1 : Set E)) :
    interpolateVertices K hK w x ∈ convexHull ℝ (w '' (s.1 : Set E)) := by
  obtain ⟨A, hA, hf⟩ := interpolateVertices_affineOn K hK w s
  rw [hf x hx]
  have heq : A '' (s.1 : Set E) = w '' (s.1 : Set E) := image_congr hA
  rw [← heq, ← A.image_convexHull]
  exact mem_image_of_mem A hx

theorem interpolateVertices_norm_sub_lt_of_face (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (w : E → F) (s : K.faces) (x : K.space)
    (hx : x.1 ∈ convexHull ℝ (s.1 : Set E)) (y : F) {ε : ℝ}
    (hw : ∀ v ∈ s.1, ‖w v - y‖ < ε) :
    ‖interpolateVertices K hK w x - y‖ < ε := by
  have hball : w '' (s.1 : Set E) ⊆ ball y ε := by
    rintro _ ⟨v, hv, rfl⟩
    exact mem_ball_iff_norm.mpr (hw v hv)
  exact mem_ball_iff_norm.mp ((convexHull_min hball (convex_ball y ε))
    (interpolateVertices_mem_convexHull K hK w s x hx))

theorem interpolateVertices_norm_sub_lt (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (w : E → F) (g : C(K.space, F)) {ε δ : ℝ}
    (hw : ∀ (v : E) (hv : v ∈ K.vertices),
      ‖w v - g ⟨v, K.vertices_subset_space hv⟩‖ < ε)
    (hg : ∀ (s : K.faces) (x y : K.space),
      x.1 ∈ convexHull ℝ (s.1 : Set E) → y.1 ∈ convexHull ℝ (s.1 : Set E) →
        ‖g x - g y‖ < δ) (x : K.space) :
    ‖interpolateVertices K hK w x - g x‖ < ε + δ := by
  obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.mp x.2
  apply interpolateVertices_norm_sub_lt_of_face K hK w ⟨s, hs⟩ x hx (g x)
  intro v hv
  have hvv : v ∈ K.vertices := K.down_closed hs
    (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  let v' : K.space := ⟨v, K.vertices_subset_space hvv⟩
  have hv' : v'.1 ∈ convexHull ℝ (s : Set E) := subset_convexHull ℝ _ hv
  calc
    ‖w v - g x‖ ≤ ‖w v - g v'‖ + ‖g v' - g x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε + δ := add_lt_add (hw v hvv) (hg ⟨s, hs⟩ v' x hv' hx)

end DifferentialGeometry.Topology.PiecewiseLinear

end Polyhedral_Maps_PiecewiseLinearBody

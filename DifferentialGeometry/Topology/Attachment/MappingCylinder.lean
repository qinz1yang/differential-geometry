module

public import Mathlib.Topology.UnitInterval
public import DifferentialGeometry.Topology.Attachment.Basic
public import Mathlib.Topology.Homotopy.Equiv

@[expose] public section

open Set Function Topology
set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Topology

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]

abbrev MappingCylinder (f : C(A, X)) :=
  DifferentialGeometry.Topology.AdjunctionSpace
    (fun a : A => (a, (0 : Icc (0 : ℝ) 1))) f

def mappingCylinderOriginal (f : C(A, X)) : C(X, MappingCylinder f) :=
  ⟨DifferentialGeometry.Topology.adjunctionLower f,
    DifferentialGeometry.Topology.continuous_adjunctionLower _ _⟩

def mappingCylinderProduct (f : C(A, X)) : C(A × Icc (0 : ℝ) 1, MappingCylinder f) :=
  ⟨DifferentialGeometry.Topology.adjunctionCell _ f,
    DifferentialGeometry.Topology.continuous_adjunctionCell _ _⟩

theorem mappingCylinder_seam (f : C(A, X)) (a : A) :
    mappingCylinderProduct f (a, 0) = mappingCylinderOriginal f (f a) :=
  DifferentialGeometry.Topology.adjunction_coherence _ _ a

def mappingCylinderRetract (f : C(A, X)) : C(MappingCylinder f, X) := by
  let r : (A × Icc (0 : ℝ) 1) ⊕ X → X := Sum.elim (fun p => f p.1) id
  have hr : ∀ a b, DifferentialGeometry.Topology.adjunctionRel
      (fun a : A => (a, (0 : Icc (0 : ℝ) 1))) f a b → r a = r b := by
    rintro a b ⟨p, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> rfl
  exact ⟨Quot.lift r hr, DifferentialGeometry.Topology.continuous_adjunction_lift _ _ hr
    (Continuous.sumElim (f.continuous.comp continuous_fst) continuous_id)⟩

def mappingCylinderHeight (f : C(A, X)) : C(MappingCylinder f, Icc (0 : ℝ) 1) := by
  let r : (A × Icc (0 : ℝ) 1) ⊕ X → Icc (0 : ℝ) 1 := Sum.elim Prod.snd (fun _ => 0)
  have hr : ∀ a b, DifferentialGeometry.Topology.adjunctionRel
      (fun a : A => (a, (0 : Icc (0 : ℝ) 1))) f a b → r a = r b := by
    rintro a b ⟨p, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> rfl
  exact ⟨Quot.lift r hr, DifferentialGeometry.Topology.continuous_adjunction_lift _ _ hr
    (Continuous.sumElim continuous_snd continuous_const)⟩

@[simp] theorem mappingCylinderRetract_original (f : C(A, X)) (x : X) :
    mappingCylinderRetract f (mappingCylinderOriginal f x) = x := rfl

@[simp] theorem mappingCylinderRetract_product (f : C(A, X)) (p : A × Icc (0 : ℝ) 1) :
    mappingCylinderRetract f (mappingCylinderProduct f p) = f p.1 := rfl

@[simp] theorem mappingCylinderHeight_original (f : C(A, X)) (x : X) :
    mappingCylinderHeight f (mappingCylinderOriginal f x) = 0 := rfl

@[simp] theorem mappingCylinderHeight_product (f : C(A, X)) (p : A × Icc (0 : ℝ) 1) :
    mappingCylinderHeight f (mappingCylinderProduct f p) = p.2 := rfl

theorem isEmbedding_mappingCylinderOriginal (f : C(A, X)) :
    IsEmbedding (mappingCylinderOriginal f) :=
  (show LeftInverse (mappingCylinderRetract f) (mappingCylinderOriginal f) from
    mappingCylinderRetract_original f).isEmbedding
      (mappingCylinderRetract f).continuous (mappingCylinderOriginal f).continuous

theorem mappingCylinder_product_eq_original_iff (f : C(A, X))
    (p : A × Icc (0 : ℝ) 1) (x : X) :
    mappingCylinderProduct f p = mappingCylinderOriginal f x ↔ p.2 = 0 ∧ f p.1 = x := by
  constructor
  · intro h
    exact ⟨congrArg (mappingCylinderHeight f) h, congrArg (mappingCylinderRetract f) h⟩
  · rintro ⟨ht, rfl⟩
    rcases p with ⟨a, t⟩
    dsimp at ht
    subst t
    exact mappingCylinder_seam f a

theorem range_mappingCylinderOriginal (f : C(A, X)) :
    range (mappingCylinderOriginal f) = (mappingCylinderHeight f) ⁻¹' {0} := by
  ext z
  refine Quot.inductionOn z ?_
  intro q
  cases q with
  | inl p =>
      change (∃ x, mappingCylinderOriginal f x = mappingCylinderProduct f p) ↔ p.2 = 0
      constructor
      · rintro ⟨x, hx⟩
        exact ((mappingCylinder_product_eq_original_iff f p x).mp hx.symm).1
      · intro ht
        exact ⟨f p.1, ((mappingCylinder_product_eq_original_iff f p (f p.1)).mpr ⟨ht, rfl⟩).symm⟩
  | inr x =>
      exact iff_of_true ⟨x, rfl⟩ (mem_singleton 0)

theorem isClosedEmbedding_mappingCylinderOriginal (f : C(A, X)) :
    IsClosedEmbedding (mappingCylinderOriginal f) :=
  ⟨isEmbedding_mappingCylinderOriginal f, by
    rw [range_mappingCylinderOriginal]
    exact isClosed_singleton.preimage (mappingCylinderHeight f).continuous⟩

theorem isEmbedding_mappingCylinderProduct (f : C(A, X)) (hf : IsEmbedding f) :
    IsEmbedding (mappingCylinderProduct f) := by
  apply IsEmbedding.of_comp (mappingCylinderProduct f).continuous
    ((mappingCylinderRetract f).continuous.prodMk (mappingCylinderHeight f).continuous)
  exact hf.prodMap IsEmbedding.id

theorem range_mappingCylinderProduct (f : C(A, X)) :
    range (mappingCylinderProduct f) = (mappingCylinderRetract f) ⁻¹' range f := by
  ext z
  refine Quot.inductionOn z ?_
  intro q
  cases q with
  | inl p => exact iff_of_true ⟨p, rfl⟩ ⟨p.1, rfl⟩
  | inr x =>
      change (∃ p, mappingCylinderProduct f p = mappingCylinderOriginal f x) ↔ ∃ a, f a = x
      constructor
      · rintro ⟨p, hp⟩
        exact ⟨p.1, ((mappingCylinder_product_eq_original_iff f p x).mp hp).2⟩
      · rintro ⟨a, rfl⟩
        exact ⟨(a, 0), mappingCylinder_seam f a⟩

theorem isClosedEmbedding_mappingCylinderProduct (f : C(A, X)) (hf : IsClosedEmbedding f) :
    IsClosedEmbedding (mappingCylinderProduct f) :=
  ⟨isEmbedding_mappingCylinderProduct f hf.isEmbedding, by
    rw [range_mappingCylinderProduct]
    exact hf.isClosed_range.preimage (mappingCylinderRetract f).continuous⟩

end DifferentialGeometry.Topology

end

open Set Function Topology
open scoped unitInterval
set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Topology

universe u

namespace DoubleMappingCylinder

def boundaryInclusion (B : Type*) : B ⊕ B → B × unitInterval
  | Sum.inl b => (b, 0)
  | Sum.inr b => (b, 1)

def attachingMap {B : Type*} {K : Type*} {L : Type*} (i : B → K) (j : B → L) :
    B ⊕ B → K ⊕ L
  | Sum.inl b => Sum.inl (i b)
  | Sum.inr b => Sum.inr (j b)

end DoubleMappingCylinder

abbrev DoubleMappingCylinder {B : Type*} {K : Type*} {L : Type*} (i : B → K) (j : B → L) :
    Type _ :=
  AdjunctionSpace (DoubleMappingCylinder.boundaryInclusion B)
    (DoubleMappingCylinder.attachingMap i j)

namespace DoubleMappingCylinder

variable {B : Type*} {K : Type*} {L : Type*}

def leftRaw : (B × unitInterval) ⊕ (K ⊕ L) → Prop
  | Sum.inl p => (p.2 : ℝ) < 2 / 3
  | Sum.inr (Sum.inl _) => True
  | Sum.inr (Sum.inr _) => False

def rightRaw : (B × unitInterval) ⊕ (K ⊕ L) → Prop
  | Sum.inl p => 1 / 3 < (p.2 : ℝ)
  | Sum.inr (Sum.inl _) => False
  | Sum.inr (Sum.inr _) => True

theorem leftRaw_eq_of_rel (i : B → K) (j : B → L)
    {a b : (B × unitInterval) ⊕ (K ⊕ L)}
    (hab : adjunctionRel (boundaryInclusion B) (attachingMap i j) a b) :
    leftRaw a = leftRaw b := by
  rcases hab with ⟨s, hs | hs⟩
  · rcases hs with ⟨rfl, rfl⟩
    cases s with
    | inl b => simp [leftRaw, boundaryInclusion, attachingMap]
    | inr b => simp [leftRaw, boundaryInclusion, attachingMap]; norm_num
  · rcases hs with ⟨rfl, rfl⟩
    cases s with
    | inl b => simp [leftRaw, boundaryInclusion, attachingMap]
    | inr b => simp [leftRaw, boundaryInclusion, attachingMap]; norm_num

theorem rightRaw_eq_of_rel (i : B → K) (j : B → L)
    {a b : (B × unitInterval) ⊕ (K ⊕ L)}
    (hab : adjunctionRel (boundaryInclusion B) (attachingMap i j) a b) :
    rightRaw a = rightRaw b := by
  rcases hab with ⟨s, hs | hs⟩
  · rcases hs with ⟨rfl, rfl⟩
    cases s with
    | inl b => simp [rightRaw, boundaryInclusion, attachingMap]
    | inr b => simp [rightRaw, boundaryInclusion, attachingMap]; norm_num
  · rcases hs with ⟨rfl, rfl⟩
    cases s with
    | inl b => simp [rightRaw, boundaryInclusion, attachingMap]
    | inr b => simp [rightRaw, boundaryInclusion, attachingMap]; norm_num

def leftPiece (i : B → K) (j : B → L) : Set (DoubleMappingCylinder i j) :=
  fun z => Quot.lift (r := adjunctionRel (boundaryInclusion B) (attachingMap i j))
    leftRaw (fun _ _ hab => leftRaw_eq_of_rel i j hab) z

def rightPiece (i : B → K) (j : B → L) : Set (DoubleMappingCylinder i j) :=
  fun z => Quot.lift (r := adjunctionRel (boundaryInclusion B) (attachingMap i j))
    rightRaw (fun _ _ hab => rightRaw_eq_of_rel i j hab) z

@[simp]
theorem adjunctionMk_mem_leftPiece (i : B → K) (j : B → L)
    (x : (B × unitInterval) ⊕ (K ⊕ L)) :
    adjunctionMk (boundaryInclusion B) (attachingMap i j) x ∈ leftPiece i j ↔ leftRaw x :=
  Iff.rfl

@[simp]
theorem adjunctionMk_mem_rightPiece (i : B → K) (j : B → L)
    (x : (B × unitInterval) ⊕ (K ⊕ L)) :
    adjunctionMk (boundaryInclusion B) (attachingMap i j) x ∈ rightPiece i j ↔ rightRaw x :=
  Iff.rfl

variable [TopologicalSpace B] [TopologicalSpace K] [TopologicalSpace L]

theorem isOpen_leftPiece (i : B → K) (j : B → L) : IsOpen (leftPiece i j) := by
  rw [← (isQuotientMap_adjunctionMk (boundaryInclusion B)
    (attachingMap i j)).isCoinducing.isOpen_preimage]
  change IsOpen {x | leftRaw x}
  rw [isOpen_sum_iff]
  constructor
  · change IsOpen {p : B × unitInterval | (p.2 : ℝ) < 2 / 3}
    exact isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  · change IsOpen {x : K ⊕ L | leftRaw (Sum.inr x)}
    rw [isOpen_sum_iff]
    exact ⟨isOpen_univ, isOpen_empty⟩

theorem isOpen_rightPiece (i : B → K) (j : B → L) : IsOpen (rightPiece i j) := by
  rw [← (isQuotientMap_adjunctionMk (boundaryInclusion B)
    (attachingMap i j)).isCoinducing.isOpen_preimage]
  change IsOpen {x | rightRaw x}
  rw [isOpen_sum_iff]
  constructor
  · change IsOpen {p : B × unitInterval | 1 / 3 < (p.2 : ℝ)}
    exact isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
  · change IsOpen {x : K ⊕ L | rightRaw (Sum.inr x)}
    rw [isOpen_sum_iff]
    exact ⟨isOpen_empty, isOpen_univ⟩

end DoubleMappingCylinder

end DifferentialGeometry.Topology

end

open Set Function Topology
open scoped unitInterval
set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Topology

namespace DoubleMappingCylinder

variable {B : Type*} {K : Type*} {L : Type*}
variable [TopologicalSpace B] [TopologicalSpace K] [TopologicalSpace L]
variable {i : B → K} {j : B → L}

abbrev Middle := B × Set.Ioo (1 / 3 : ℝ) (2 / 3 : ℝ)

def middleCylinderInclusion : Middle (B := B) → B × unitInterval :=
  fun p => (p.1, ⟨p.2, by
    constructor
    · exact le_trans (by norm_num : (0 : ℝ) ≤ 1 / 3) p.2.2.1.le
    · exact le_trans p.2.2.2.le (by norm_num : (2 / 3 : ℝ) ≤ 1)⟩)

omit [TopologicalSpace B] in
theorem injective_middleCylinderInclusion : Function.Injective (middleCylinderInclusion (B := B)) := by
  intro p q hpq
  apply Prod.ext
  · exact congrArg (fun z : B × unitInterval => z.1) hpq
  · apply Subtype.ext
    exact congrArg (fun z : B × unitInterval => ((z.2 : unitInterval) : ℝ)) hpq

def middleMap (i : B → K) (j : B → L) : Middle (B := B) → DoubleMappingCylinder i j :=
  adjunctionCell (boundaryInclusion B) (attachingMap i j) ∘ middleCylinderInclusion

theorem continuous_middleMap (i : B → K) (j : B → L) : Continuous (middleMap i j) := by
  apply (continuous_adjunctionCell (boundaryInclusion B) (attachingMap i j)).comp
  exact continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

def middleRawProjection : (B × unitInterval) ⊕ (K ⊕ L) → Option (B × unitInterval)
  | Sum.inl p =>
      if 1 / 3 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 / 3 then some p else none
  | Sum.inr _ => none

omit [TopologicalSpace B] [TopologicalSpace K] [TopologicalSpace L] in
theorem middleRawProjection_eq_of_rel (i : B → K) (j : B → L)
    {a b : (B × unitInterval) ⊕ (K ⊕ L)}
    (hab : adjunctionRel (boundaryInclusion B) (attachingMap i j) a b) :
    middleRawProjection a = middleRawProjection b := by
  rcases hab with ⟨s, hs | hs⟩
  · rcases hs with ⟨rfl, rfl⟩
    cases s with
    | inl b =>
      norm_num [middleRawProjection.eq_def, boundaryInclusion]
    | inr b =>
      norm_num [middleRawProjection.eq_def, boundaryInclusion]
  · rcases hs with ⟨rfl, rfl⟩
    cases s with
    | inl b =>
      norm_num [middleRawProjection.eq_def, boundaryInclusion]
    | inr b =>
      norm_num [middleRawProjection.eq_def, boundaryInclusion]

def middleProjection (i : B → K) (j : B → L) :
    DoubleMappingCylinder i j → Option (B × unitInterval) :=
  Quot.lift (r := adjunctionRel (boundaryInclusion B) (attachingMap i j))
    middleRawProjection (fun _ _ hab => middleRawProjection_eq_of_rel i j hab)

omit [TopologicalSpace B] [TopologicalSpace K] [TopologicalSpace L] in
@[simp]
theorem middleProjection_middleMap (i : B → K) (j : B → L) (p : Middle (B := B)) :
    middleProjection i j (middleMap i j p) = some (middleCylinderInclusion p) := by
  change middleRawProjection (K := K) (L := L) (Sum.inl (middleCylinderInclusion p)) =
    some (middleCylinderInclusion p)
  have h : 1 / 3 < ((middleCylinderInclusion p).2 : ℝ) ∧
      ((middleCylinderInclusion p).2 : ℝ) < 2 / 3 := by
    simpa [middleCylinderInclusion] using p.2.2
  simp only [middleRawProjection.eq_def]
  split
  · rfl
  · rename_i hn
    exact (hn h).elim

omit [TopologicalSpace B] [TopologicalSpace K] [TopologicalSpace L] in
theorem injective_middleMap (i : B → K) (j : B → L) : Function.Injective (middleMap i j) := by
  intro p q hpq
  have h := congrArg (middleProjection i j) hpq
  apply injective_middleCylinderInclusion
  exact Option.some.inj (by simpa using h)

omit [TopologicalSpace B] [TopologicalSpace K] [TopologicalSpace L] in
theorem range_middleMap (i : B → K) (j : B → L) :
    Set.range (middleMap i j) = leftPiece i j ∩ rightPiece i j := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, rfl⟩
    exact ⟨p.2.2.2, p.2.2.1⟩
  · intro z hz
    refine Quot.inductionOn z ?_ hz
    intro x hx
    change leftRaw x ∧ rightRaw x at hx
    rcases x with p | (k | l)
    · let q : Middle (B := B) := (p.1, ⟨p.2, hx.2, hx.1⟩)
      refine ⟨q, ?_⟩
      apply congrArg (adjunctionCell (boundaryInclusion B) (attachingMap i j))
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        rfl
    · exact False.elim hx.2
    · exact False.elim hx.1

def middleIntervalInclusion :
    Set.Ioo (1 / 3 : ℝ) (2 / 3 : ℝ) → unitInterval :=
  fun t => ⟨t, by
    constructor
    · exact le_trans (by norm_num : (0 : ℝ) ≤ 1 / 3) t.2.1.le
    · exact le_trans t.2.2.le (by norm_num : (2 / 3 : ℝ) ≤ 1)⟩

theorem isOpenEmbedding_middleIntervalInclusion :
    IsOpenEmbedding middleIntervalInclusion := by
  let hst : Set.Ioo (1 / 3 : ℝ) (2 / 3 : ℝ) ⊆ Set.Icc 0 1 := by
    intro t ht
    exact ⟨le_trans (by norm_num) ht.1.le, le_trans ht.2.le (by norm_num)⟩
  change IsOpenEmbedding (Set.inclusion hst)
  apply Topology.IsOpenEmbedding.inclusion
  exact isOpen_Ioo.preimage continuous_subtype_val

def middleRawMap : Middle (B := B) → (B × unitInterval) ⊕ (K ⊕ L) :=
  Sum.inl ∘ middleCylinderInclusion

theorem isOpenEmbedding_middleRawMap :
    IsOpenEmbedding (middleRawMap (B := B) (K := K) (L := L)) := by
  have hcyl : IsOpenEmbedding (middleCylinderInclusion (B := B)) := by
    have heq : middleCylinderInclusion (B := B) =
        Prod.map id middleIntervalInclusion := by
      funext p
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        rfl
    rw [heq]
    exact (Topology.IsOpenEmbedding.id.prodMap isOpenEmbedding_middleIntervalInclusion)
  exact Topology.IsOpenEmbedding.inl.comp hcyl

abbrev MiddlePrequotient (i : B → K) (j : B → L) :=
  (adjunctionMk (boundaryInclusion B) (attachingMap i j)) ⁻¹'
    (leftPiece i j ∩ rightPiece i j)

def middlePrequotientMap (i : B → K) (j : B → L) :
    Middle (B := B) → MiddlePrequotient i j :=
  fun p => ⟨middleRawMap p, ⟨p.2.2.2, p.2.2.1⟩⟩

theorem bijective_middlePrequotientMap (i : B → K) (j : B → L) :
    Function.Bijective (middlePrequotientMap i j) := by
  constructor
  · intro p q hpq
    apply (isOpenEmbedding_middleRawMap (B := B) (K := K) (L := L)).injective
    exact congrArg Subtype.val hpq
  · rintro ⟨x, hx⟩
    change leftRaw x ∧ rightRaw x at hx
    rcases x with p | (k | l)
    · let q : Middle (B := B) := ⟨p.1, ⟨p.2, hx.2, hx.1⟩⟩
      refine ⟨q, ?_⟩
      apply Subtype.ext
      change Sum.inl (middleCylinderInclusion q) = Sum.inl p
      congr 1
    · exact False.elim hx.2
    · exact False.elim hx.1

def middlePrequotientHomeomorph (i : B → K) (j : B → L) :
    Middle (B := B) ≃ₜ MiddlePrequotient i j :=
  let hemb : IsEmbedding (middlePrequotientMap i j) :=
    (isOpenEmbedding_middleRawMap (B := B) (K := K) (L := L)).isEmbedding.codRestrict
      (MiddlePrequotient i j) (fun p => (show middleRawMap p ∈ MiddlePrequotient i j from
        ⟨p.2.2.2, p.2.2.1⟩))
  hemb.toHomeomorphOfSurjective (bijective_middlePrequotientMap i j).2

def middleQuotientMap (i : B → K) (j : B → L) :
    MiddlePrequotient i j → ↑(leftPiece i j ∩ rightPiece i j) :=
  (leftPiece i j ∩ rightPiece i j).restrictPreimage
    (adjunctionMk (boundaryInclusion B) (attachingMap i j))

theorem isQuotientMap_middleQuotientMap (i : B → K) (j : B → L) :
    IsQuotientMap (middleQuotientMap i j) :=
  (isQuotientMap_adjunctionMk (boundaryInclusion B)
    (attachingMap i j)).restrictPreimage_isOpen
      ((isOpen_leftPiece i j).inter (isOpen_rightPiece i j))

omit [TopologicalSpace B] [TopologicalSpace K] [TopologicalSpace L] in
theorem injective_middleQuotientMap (i : B → K) (j : B → L) :
    Function.Injective (middleQuotientMap i j) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  apply Subtype.ext
  change leftRaw x ∧ rightRaw x at hx
  change leftRaw y ∧ rightRaw y at hy
  have hxy' : adjunctionMk (boundaryInclusion B) (attachingMap i j) x =
      adjunctionMk (boundaryInclusion B) (attachingMap i j) y :=
    congrArg Subtype.val hxy
  rcases x with p | (k | l)
  · rcases y with q | (k' | l')
    · have hproj := congrArg (middleProjection i j) hxy'
      change middleRawProjection (K := K) (L := L) (Sum.inl p) = middleRawProjection (K := K) (L := L) (Sum.inl q) at hproj
      simp only [middleRawProjection.eq_def] at hproj
      rw [ite_eq_left ⟨hx.2, hx.1⟩, ite_eq_left ⟨hy.2, hy.1⟩] at hproj
      exact congrArg (Sum.inl : B × unitInterval →
        (B × unitInterval) ⊕ (K ⊕ L)) (Option.some.inj hproj)
    · exact False.elim hy.2
    · exact False.elim hy.1
  · exact False.elim hx.2
  · exact False.elim hx.1

def middleQuotientHomeomorph (i : B → K) (j : B → L) :
    MiddlePrequotient i j ≃ₜ ↑(leftPiece i j ∩ rightPiece i j) :=
  IsHomeomorph.homeomorph _
    ((isHomeomorph_iff_isQuotientMap_injective).2
      ⟨isQuotientMap_middleQuotientMap i j,
        injective_middleQuotientMap i j⟩)

def middle_homeomorph (i : B → K) (j : B → L) :
    Middle (B := B) ≃ₜ ↑(leftPiece i j ∩ rightPiece i j) :=
  (middlePrequotientHomeomorph i j).trans (middleQuotientHomeomorph i j)

@[simp]
theorem middle_homeomorph_apply_coe (i : B → K) (j : B → L) (p : Middle (B := B)) :
    ↑(middle_homeomorph i j p) = middleMap i j p :=
  rfl

end DoubleMappingCylinder

end DifferentialGeometry.Topology

end

open Set Function Topology
open scoped ContinuousMap unitInterval
set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Topology

namespace DoubleMappingCylinder

variable {B : Type*} {K : Type*} {L : Type*}
variable [TopologicalSpace B] [TopologicalSpace K] [TopologicalSpace L]
variable {i : B → K} {j : B → L}

abbrev LeftPrequotient (i : B → K) (j : B → L) :=
  (adjunctionMk (boundaryInclusion B) (attachingMap i j)) ⁻¹' leftPiece i j

def leftQuotientMap (i : B → K) (j : B → L) :
    LeftPrequotient i j → ↑(leftPiece i j) :=
  (leftPiece i j).restrictPreimage (adjunctionMk (boundaryInclusion B) (attachingMap i j))

theorem isQuotientMap_leftQuotientMap (i : B → K) (j : B → L) :
    IsQuotientMap (leftQuotientMap i j) :=
  (isQuotientMap_adjunctionMk (boundaryInclusion B)
    (attachingMap i j)).restrictPreimage_isOpen (isOpen_leftPiece i j)

def leftQuotientContinuousMap (i : B → K) (j : B → L) :
    C(LeftPrequotient i j, ↑(leftPiece i j)) :=
  ⟨leftQuotientMap i j, (isQuotientMap_leftQuotientMap i j).continuous⟩

theorem isQuotientMap_leftQuotientContinuousMap (i : B → K) (j : B → L) :
    IsQuotientMap ⇑(leftQuotientContinuousMap i j) :=
  isQuotientMap_leftQuotientMap i j

def leftRawRetractionTotal (i : B → K) (b0 : B) :
    (B × unitInterval) ⊕ (K ⊕ L) → K
  | Sum.inl p => i p.1
  | Sum.inr (Sum.inl k) => k
  | Sum.inr (Sum.inr _) => i b0

theorem continuous_leftRawRetractionTotal (hi : Continuous i) (b0 : B) :
    Continuous (leftRawRetractionTotal (K := K) (L := L) i b0) := by
  have h : Continuous (Sum.elim
      (fun p : B × unitInterval => i p.1)
      (Sum.elim id (fun _ : L => i b0))) := by
    apply Continuous.sumElim
    · exact hi.comp continuous_fst
    · apply Continuous.sumElim
      · exact continuous_id
      · exact continuous_const
  convert h using 1
  funext z
  rcases z with p | (k | l) <;> rfl

def leftRawRetraction (i : B → K) (j : B → L) (b0 : B) :
    LeftPrequotient i j → K :=
  leftRawRetractionTotal i b0 ∘ Subtype.val

theorem continuous_leftRawRetraction (hi : Continuous i) (j : B → L) (b0 : B) :
    Continuous (leftRawRetraction i j b0) :=
  (continuous_leftRawRetractionTotal hi b0).comp continuous_subtype_val

def leftRawRetractionContinuousMap (i : B → K) (hi : Continuous i)
    (j : B → L) (b0 : B) :
    C(LeftPrequotient i j, K) :=
  ⟨leftRawRetraction i j b0, continuous_leftRawRetraction hi j b0⟩

def leftRetractionCodeRaw (i : B → K) :
    (B × unitInterval) ⊕ (K ⊕ L) → Option K
  | Sum.inl p =>
      if (p.2 : ℝ) < 2 / 3 then some (i p.1) else none
  | Sum.inr (Sum.inl k) => some k
  | Sum.inr (Sum.inr _) => none

omit [TopologicalSpace B] [TopologicalSpace K] [TopologicalSpace L] in
theorem leftRetractionCodeRaw_eq_of_rel (i : B → K) (j : B → L)
    {a b : (B × unitInterval) ⊕ (K ⊕ L)}
    (hab : adjunctionRel (boundaryInclusion B) (attachingMap i j) a b) :
    leftRetractionCodeRaw i a = leftRetractionCodeRaw i b := by
  rcases hab with ⟨s, hs | hs⟩
  · rcases hs with ⟨rfl, rfl⟩
    cases s with
    | inl x =>
      norm_num [leftRetractionCodeRaw, boundaryInclusion, attachingMap]
    | inr x =>
      norm_num [leftRetractionCodeRaw, boundaryInclusion, attachingMap]
  · rcases hs with ⟨rfl, rfl⟩
    cases s with
    | inl x =>
      norm_num [leftRetractionCodeRaw, boundaryInclusion, attachingMap]
    | inr x =>
      norm_num [leftRetractionCodeRaw, boundaryInclusion, attachingMap]

def leftRetractionCode (i : B → K) (j : B → L) :
    DoubleMappingCylinder i j → Option K :=
  Quot.lift (r := adjunctionRel (boundaryInclusion B) (attachingMap i j))
    (leftRetractionCodeRaw i)
    (fun _ _ hab => leftRetractionCodeRaw_eq_of_rel i j hab)

omit [TopologicalSpace B] [TopologicalSpace K] [TopologicalSpace L] in
@[simp]
theorem leftRetractionCode_quotientMap (i : B → K) (j : B → L) (b0 : B)
    (z : LeftPrequotient i j) :
    leftRetractionCode i j (leftQuotientMap i j z) =
      some (leftRawRetraction i j b0 z) := by
  rcases z with ⟨z, hz⟩
  change leftRaw z at hz
  rcases z with p | (k | l)
  · change (p.2 : ℝ) < 2 / 3 at hz
    change (if (p.2 : ℝ) < 2 / 3 then some (i p.1) else none) =
      some (i p.1)
    rw [ite_eq_left hz]
  · rfl
  · exact False.elim hz

end DoubleMappingCylinder


namespace DoubleMappingCylinder

variable {B : Type*} {K : Type*} {L : Type*}
variable [TopologicalSpace B] [TopologicalSpace K] [TopologicalSpace L]
variable {i : B → K} {j : B → L}

theorem leftRawRetraction_factorsThrough (i : B → K) (hi : Continuous i)
    (j : B → L) (b0 : B) :
    Function.FactorsThrough
      ⇑(leftRawRetractionContinuousMap i hi j b0)
      ⇑(leftQuotientContinuousMap i j) := by
  intro x y hxy
  apply Option.some.inj
  change some (leftRawRetraction i j b0 x) =
    some (leftRawRetraction i j b0 y)
  rw [← leftRetractionCode_quotientMap i j b0,
    ← leftRetractionCode_quotientMap i j b0]
  exact congrArg (leftRetractionCode i j) (congrArg Subtype.val hxy)

def leftRetraction (i : B → K) (hi : Continuous i) (j : B → L) (b0 : B) :
    C(↑(leftPiece i j), K) :=
  (isQuotientMap_leftQuotientContinuousMap i j).lift
    (leftRawRetractionContinuousMap i hi j b0)
    (leftRawRetraction_factorsThrough i hi j b0)

def leftCoverInclusion (i : B → K) (j : B → L) :
    C(K, ↑(leftPiece i j)) where
  toFun k := ⟨adjunctionLower (attachingMap i j) (Sum.inl k), trivial⟩
  continuous_toFun := Continuous.subtype_mk
    ((continuous_adjunctionLower (i := boundaryInclusion B) (attachingMap i j)).comp
      continuous_inl) _

@[simp]
theorem leftRetraction_inclusion (i : B → K) (hi : Continuous i)
    (j : B → L) (b0 : B) (k : K) :
    leftRetraction i hi j b0 (leftCoverInclusion i j k) = k := by
  let z : LeftPrequotient i j := ⟨Sum.inr (Sum.inl k), trivial⟩
  have hcomp := ContinuousMap.congr_fun
    ((isQuotientMap_leftQuotientContinuousMap i j).lift_comp
      (leftRawRetractionContinuousMap i hi j b0)
      (leftRawRetraction_factorsThrough i hi j b0)) z
  exact hcomp

def leftPushCylinder (s : I) (p : B × unitInterval) : B × unitInterval :=
  ⟨p.1, ⟨(1 - (s : ℝ)) * (p.2 : ℝ), by
    constructor <;> nlinarith [s.2.1, s.2.2, p.2.2.1, p.2.2.2]⟩⟩

theorem continuous_leftPushCylinder :
    Continuous (fun p : I × (B × unitInterval) =>
      leftPushCylinder p.1 p.2) := by
  apply continuous_fst.comp continuous_snd |>.prodMk
  apply Continuous.subtype_mk
  exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    ((continuous_subtype_val.comp continuous_snd).comp continuous_snd)

omit [TopologicalSpace B] in
@[simp]
theorem leftPushCylinder_zero (p : B × unitInterval) :
    leftPushCylinder 0 p = p := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    simp [leftPushCylinder]

omit [TopologicalSpace B] in
@[simp]
theorem leftPushCylinder_one (p : B × unitInterval) :
    leftPushCylinder 1 p = (p.1, 0) := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    simp [leftPushCylinder]

omit [TopologicalSpace B] in
@[simp]
theorem leftPushCylinder_leftEndpoint (s : I) (b : B) :
    leftPushCylinder s (b, 0) = (b, 0) := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    simp [leftPushCylinder]

omit [TopologicalSpace B] in
theorem leftPushCylinder_mem (s : I) (p : B × unitInterval)
    (hp : (p.2 : ℝ) < 2 / 3) :
    ((leftPushCylinder s p).2 : ℝ) < 2 / 3 := by
  change (1 - (s : ℝ)) * (p.2 : ℝ) < 2 / 3
  nlinarith [s.2.1, s.2.2, p.2.2.1]

def leftPushRawTotal (i : B → K) (j : B → L) (b0 : B) :
    I × ((B × unitInterval) ⊕ (K ⊕ L)) → DoubleMappingCylinder i j
  | (s, Sum.inl p) =>
      adjunctionCell (boundaryInclusion B) (attachingMap i j)
        (leftPushCylinder s p)
  | (_, Sum.inr (Sum.inl k)) =>
      adjunctionLower (attachingMap i j) (Sum.inl k)
  | (_, Sum.inr (Sum.inr _)) =>
      adjunctionLower (attachingMap i j) (Sum.inl (i b0))

theorem continuous_leftPushRawTotal (i : B → K) (j : B → L) (b0 : B) :
    Continuous (leftPushRawTotal i j b0) := by
  have hright : Continuous (Sum.elim
      (fun k : K => adjunctionLower (i := boundaryInclusion B) (attachingMap i j) (Sum.inl k))
      (fun _ : L => adjunctionLower (i := boundaryInclusion B) (attachingMap i j) (Sum.inl (i b0)))) := by
    apply Continuous.sumElim
    · exact (continuous_adjunctionLower (i := boundaryInclusion B) (attachingMap i j)).comp
        (continuous_inl)
    · exact continuous_const
  have hsum : Continuous (Sum.elim
      (fun p : I × (B × unitInterval) =>
        adjunctionCell (boundaryInclusion B) (attachingMap i j)
          (leftPushCylinder p.1 p.2))
      (fun p : I × (K ⊕ L) => Sum.elim
        (fun k : K => adjunctionLower (i := boundaryInclusion B) (attachingMap i j) (Sum.inl k))
        (fun _ : L => adjunctionLower (i := boundaryInclusion B) (attachingMap i j) (Sum.inl (i b0))) p.2)) := by
    apply Continuous.sumElim
    · exact (continuous_adjunctionCell (boundaryInclusion B) (attachingMap i j)).comp
        (continuous_leftPushCylinder)
    · exact hright.comp continuous_snd
  let e : I × ((B × unitInterval) ⊕ (K ⊕ L)) ≃ₜ
      (I × (B × unitInterval)) ⊕ (I × (K ⊕ L)) :=
    Homeomorph.prodSumDistrib
  have hcomp := hsum.comp e.continuous
  convert hcomp using 1
  funext p
  rcases p with ⟨s, p | (k | l)⟩ <;> rfl

def leftPushRaw (i : B → K) (j : B → L) (b0 : B) :
    I × LeftPrequotient i j → ↑(leftPiece i j) :=
  fun p => ⟨leftPushRawTotal i j b0 (p.1, p.2.1), by
    rcases p with ⟨s, ⟨z, hz⟩⟩
    change leftRaw z at hz
    rcases z with q | (k | l)
    · exact leftPushCylinder_mem s q hz
    · exact trivial
    · exact False.elim hz⟩

theorem continuous_leftPushRaw (i : B → K) (j : B → L) (b0 : B) :
    Continuous (leftPushRaw i j b0) := by
  apply Continuous.subtype_mk
  exact (continuous_leftPushRawTotal i j b0).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

def leftPushCodeRaw (i : B → K) (j : B → L) (s : I) :
    (B × unitInterval) ⊕ (K ⊕ L) → Option ↑(leftPiece i j)
  | Sum.inl p =>
      if hp : (p.2 : ℝ) < 2 / 3 then
        some ⟨adjunctionCell (boundaryInclusion B) (attachingMap i j)
          (leftPushCylinder s p),
          leftPushCylinder_mem s p hp⟩
      else none
  | Sum.inr (Sum.inl k) =>
      some ⟨adjunctionLower (attachingMap i j) (Sum.inl k), trivial⟩
  | Sum.inr (Sum.inr _) => none

omit [TopologicalSpace B] [TopologicalSpace K] [TopologicalSpace L] in
theorem leftPushCodeRaw_eq_of_rel (i : B → K) (j : B → L) (s : I)
    {a b : (B × unitInterval) ⊕ (K ⊕ L)}
    (hab : adjunctionRel (boundaryInclusion B) (attachingMap i j) a b) :
    leftPushCodeRaw i j s a = leftPushCodeRaw i j s b := by
  rcases hab with ⟨q, hq | hq⟩
  · rcases hq with ⟨rfl, rfl⟩
    cases q with
    | inl b =>
      simp only [leftPushCodeRaw.eq_def]
      split
      · change some _ = some _
        congr 2
        change adjunctionCell (boundaryInclusion B) (attachingMap i j)
            (leftPushCylinder s (b, 0)) = _
        rw [leftPushCylinder_leftEndpoint]
        exact adjunction_coherence (boundaryInclusion B) (attachingMap i j) (Sum.inl b)
      · rename_i h
        norm_num [boundaryInclusion] at h
    | inr b =>
      simp only [leftPushCodeRaw.eq_def]
      split
      · rename_i h
        norm_num [boundaryInclusion] at h
      · simp only [attachingMap]
  · rcases hq with ⟨rfl, rfl⟩
    symm
    cases q with
    | inl b =>
      simp only [leftPushCodeRaw.eq_def]
      split
      · change some _ = some _
        congr 2
        change adjunctionCell (boundaryInclusion B) (attachingMap i j)
            (leftPushCylinder s (b, 0)) = _
        rw [leftPushCylinder_leftEndpoint]
        exact adjunction_coherence (boundaryInclusion B) (attachingMap i j) (Sum.inl b)
      · rename_i h
        norm_num [boundaryInclusion] at h
    | inr b =>
      simp only [leftPushCodeRaw.eq_def]
      split
      · rename_i h
        norm_num [boundaryInclusion] at h
      · simp only [attachingMap]

def leftPushCode (i : B → K) (j : B → L) (s : I) :
    DoubleMappingCylinder i j → Option ↑(leftPiece i j) :=
  Quot.lift (r := adjunctionRel (boundaryInclusion B) (attachingMap i j))
    (leftPushCodeRaw i j s)
    (fun _ _ hab => leftPushCodeRaw_eq_of_rel i j s hab)

omit [TopologicalSpace B] [TopologicalSpace K] [TopologicalSpace L] in
@[simp]
theorem leftPushCode_quotientMap (i : B → K) (j : B → L) (b0 : B) (s : I)
    (z : LeftPrequotient i j) :
    leftPushCode i j s (leftQuotientMap i j z) =
      some (leftPushRaw i j b0 (s, z)) := by
  rcases z with ⟨z, hz⟩
  change leftRaw z at hz
  rcases z with p | (k | l)
  · change (if hp : (p.2 : ℝ) < 2 / 3 then
        some (⟨adjunctionCell (boundaryInclusion B) (attachingMap i j)
          (leftPushCylinder s p),
          leftPushCylinder_mem s p hp⟩ :
            ↑(leftPiece i j))
      else none) =
        some (⟨adjunctionCell (boundaryInclusion B) (attachingMap i j)
          (leftPushCylinder s p),
          leftPushCylinder_mem s p hz⟩ :
            ↑(leftPiece i j))
    split
    · rfl
    · contradiction
  · rfl
  · exact False.elim hz

omit [TopologicalSpace B] [TopologicalSpace K] [TopologicalSpace L] in
theorem leftPushRaw_factorsThrough (i : B → K) (j : B → L) (b0 : B) (s : I) :
    Function.FactorsThrough
      (fun z => leftPushRaw i j b0 (s, z))
      (leftQuotientMap i j) := by
  intro x y hxy
  apply Option.some.inj
  change some (leftPushRaw i j b0 (s, x)) =
    some (leftPushRaw i j b0 (s, y))
  rw [← leftPushCode_quotientMap i j b0 s,
    ← leftPushCode_quotientMap i j b0 s]
  exact congrArg (leftPushCode i j s)
    (congrArg Subtype.val hxy)

def leftPushRawContinuousMap (i : B → K) (j : B → L) (b0 : B) (s : I) :
    C(LeftPrequotient i j, ↑(leftPiece i j)) :=
  ⟨fun z => leftPushRaw i j b0 (s, z),
    (continuous_leftPushRaw i j b0).comp
      (continuous_const.prodMk continuous_id)⟩

theorem leftPushRawContinuousMap_factorsThrough (i : B → K) (j : B → L) (b0 : B)
    (s : I) :
    Function.FactorsThrough
      ⇑(leftPushRawContinuousMap i j b0 s)
      ⇑(leftQuotientContinuousMap i j) :=
  leftPushRaw_factorsThrough i j b0 s

def leftPushAt (i : B → K) (j : B → L) (b0 : B) (s : I) :
    C(↑(leftPiece i j), ↑(leftPiece i j)) :=
  (isQuotientMap_leftQuotientContinuousMap i j).lift
    (leftPushRawContinuousMap i j b0 s)
    (leftPushRawContinuousMap_factorsThrough i j b0 s)

@[simp]
theorem leftPushAt_quotientMap (i : B → K) (j : B → L) (b0 : B) (s : I)
    (z : LeftPrequotient i j) :
    leftPushAt i j b0 s (leftQuotientMap i j z) =
      leftPushRaw i j b0 (s, z) :=
  ContinuousMap.congr_fun
    ((isQuotientMap_leftQuotientContinuousMap i j).lift_comp
        (leftPushRawContinuousMap i j b0 s)
        (leftPushRawContinuousMap_factorsThrough i j b0 s)) z

def leftPush (i : B → K) (j : B → L) (b0 : B) :
    I × ↑(leftPiece i j) → ↑(leftPiece i j) :=
  fun p => leftPushAt i j b0 p.1 p.2

theorem continuous_leftPush (i : B → K) (j : B → L) (b0 : B) :
    Continuous (leftPush i j b0) := by
  apply (isQuotientMap_leftQuotientMap i j).continuous_lift_prod_right
  have heq : (fun p : I × LeftPrequotient i j =>
        leftPush i j b0 (p.1, leftQuotientMap i j p.2)) =
      leftPushRaw i j b0 := by
    funext p
    exact leftPushAt_quotientMap i j b0 p.1 p.2
  rw [heq]
  exact continuous_leftPushRaw i j b0

@[simp]
theorem leftRawRetraction_quotientMap (i : B → K) (hi : Continuous i)
    (j : B → L) (b0 : B) (z : LeftPrequotient i j) :
    leftRetraction i hi j b0 (leftQuotientMap i j z) =
      leftRawRetraction i j b0 z :=
  ContinuousMap.congr_fun
    ((isQuotientMap_leftQuotientContinuousMap i j).lift_comp
        (leftRawRetractionContinuousMap i hi j b0)
        (leftRawRetraction_factorsThrough i hi j b0)) z

omit [TopologicalSpace B] [TopologicalSpace K] [TopologicalSpace L] in
@[simp]
theorem leftPushRaw_zero (i : B → K) (j : B → L) (b0 : B)
    (z : LeftPrequotient i j) :
    leftPushRaw i j b0 (0, z) = leftQuotientMap i j z := by
  apply Subtype.ext
  rcases z with ⟨z, hz⟩
  change leftRaw z at hz
  rcases z with p | (k | l)
  · change adjunctionCell (boundaryInclusion B) (attachingMap i j)
        (leftPushCylinder 0 p) = _
    rw [leftPushCylinder_zero]
    rfl
  · rfl
  · exact False.elim hz

@[simp]
theorem leftPushRaw_one (i : B → K) (j : B → L) (b0 : B)
    (z : LeftPrequotient i j) :
    leftPushRaw i j b0 (1, z) =
      leftCoverInclusion i j (leftRawRetraction i j b0 z) := by
  apply Subtype.ext
  rcases z with ⟨z, hz⟩
  change leftRaw z at hz
  rcases z with p | (k | l)
  · change adjunctionCell (boundaryInclusion B) (attachingMap i j)
        (leftPushCylinder 1 p) =
      adjunctionLower (attachingMap i j) (Sum.inl (i p.1))
    rw [leftPushCylinder_one]
    exact adjunction_coherence (boundaryInclusion B) (attachingMap i j) (Sum.inl p.1)
  · rfl
  · exact False.elim hz

@[simp]
theorem leftPush_zero (i : B → K) (j : B → L) (b0 : B)
    (q : ↑(leftPiece i j)) :
    leftPush i j b0 (0, q) = q := by
  obtain ⟨z, rfl⟩ := (isQuotientMap_leftQuotientMap i j).surjective q
  rw [leftPush, leftPushAt_quotientMap, leftPushRaw_zero]

@[simp]
theorem leftPush_one (i : B → K) (hi : Continuous i) (j : B → L) (b0 : B)
    (q : ↑(leftPiece i j)) :
    leftPush i j b0 (1, q) =
      leftCoverInclusion i j (leftRetraction i hi j b0 q) := by
  obtain ⟨z, rfl⟩ := (isQuotientMap_leftQuotientMap i j).surjective q
  rw [leftPush, leftPushAt_quotientMap, leftPushRaw_one,
    leftRawRetraction_quotientMap]

noncomputable def left_homotopy_equiv_of_basepoint (i : B → K) (hi : Continuous i) (j : B → L)
    (b0 : B) :
    K ≃ₕ ↑(leftPiece i j) where
  toFun := leftCoverInclusion i j
  invFun := leftRetraction i hi j b0
  left_inv := by
    rw [show (leftRetraction i hi j b0).comp (leftCoverInclusion i j) =
      ContinuousMap.id K by
        ext k
        exact leftRetraction_inclusion i hi j b0 k]
  right_inv := by
    let H : ContinuousMap.Homotopy
        (ContinuousMap.id ↑(leftPiece i j))
        ((leftCoverInclusion i j).comp (leftRetraction i hi j b0)) := {
      toContinuousMap := ⟨leftPush i j b0, continuous_leftPush i j b0⟩
      map_zero_left := leftPush_zero i j b0
      map_one_left := leftPush_one i hi j b0
    }
    exact ⟨H.symm⟩

noncomputable def left_homotopy_equiv (i : B → K) (hi : Continuous i) (j : B → L)
    [Nonempty B] :
    K ≃ₕ {z : DoubleMappingCylinder i j // z ∈ leftPiece i j} :=
  left_homotopy_equiv_of_basepoint i hi j (Classical.choice inferInstance)

end DoubleMappingCylinder

end DifferentialGeometry.Topology

end

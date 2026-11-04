module

public import DifferentialGeometry.Topology.MappingTorus.Basic
public import DifferentialGeometry.Topology.Attachment.Basic

@[expose] public section

noncomputable section

open Set Function
open scoped Topology

namespace DifferentialGeometry.Topology

namespace DoubleSlab

abbrev Cylinder (X : Type*) := X × Set.Icc (0 : ℝ) 1

def boundaryInclusion {X : Type*} (p : Bool × X) : Cylinder X :=
  match p.1 with
  | false => (p.2, ⟨0, by norm_num⟩)
  | true => (p.2, ⟨1, by norm_num⟩)

def attachingMap {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (p : Bool × X) : Cylinder X :=
  match p.1 with
  | false => (p.2, ⟨0, by norm_num⟩)
  | true => (f.symm p.2, ⟨1, by norm_num⟩)

abbrev Space {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) :=
  AdjunctionSpace (A := Bool × X) (B := Cylinder X) (X := Cylinder X)
    (boundaryInclusion (X := X)) (attachingMap f)

def core {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) : Cylinder X → Space f :=
  adjunctionLower (attachingMap f)

def band {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) : Cylinder X → Space f :=
  adjunctionCell (boundaryInclusion (X := X)) (attachingMap f)

def coreToMappingTorus {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (p : Cylinder X) :
    MappingTorus f :=
  Quotient.mk _ (p.1, ⟨p.2.val / 2, by constructor <;> linarith [p.2.property.1, p.2.property.2]⟩)

def bandToMappingTorus {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (p : Cylinder X) :
    MappingTorus f :=
  Quotient.mk _ (f.symm p.1,
    ⟨1 - p.2.val / 2, by constructor <;> linarith [p.2.property.1, p.2.property.2]⟩)

theorem toMappingTorus_seam {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    (q : Bool × X) :
    bandToMappingTorus f (boundaryInclusion q) =
      coreToMappingTorus f (attachingMap f q) := by
  rcases q with ⟨b, z⟩
  cases b
  · apply Quotient.sound
    apply Relation.EqvGen.rel
    refine ⟨by norm_num [boundaryInclusion], by norm_num [attachingMap], ?_⟩
    exact (f.apply_symm_apply z).symm
  · change Quotient.mk (mappingTorusSetoid f) (f.symm z, ⟨1 - 1 / 2, _⟩) =
      Quotient.mk (mappingTorusSetoid f) (f.symm z, ⟨1 / 2, _⟩)
    congr 1
    exact Prod.ext rfl (Subtype.ext (by norm_num))

def toMappingTorus {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) : Space f → MappingTorus f :=
  Quot.lift (Sum.elim (bandToMappingTorus f) (coreToMappingTorus f)) (by
    rintro _ _ ⟨q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact toMappingTorus_seam f q
    · exact (toMappingTorus_seam f q).symm)

theorem continuous_toMappingTorus {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) :
    Continuous (toMappingTorus f) := by
  apply continuous_adjunction_lift
  apply continuous_sum_dom.mpr
  constructor
  · exact continuous_quotient_mk'.comp
      ((f.symm.continuous.comp continuous_fst).prodMk
        ((continuous_const.sub ((continuous_subtype_val.comp continuous_snd).div_const 2)).subtype_mk _))
  · exact continuous_quotient_mk'.comp
      (continuous_fst.prodMk (((continuous_subtype_val.comp continuous_snd).div_const 2).subtype_mk _))

def coreClamp {X : Type*} (p : Cylinder X) : Cylinder X :=
  (p.1, ⟨min 1 (2 * p.2.val), le_min (by norm_num) (by nlinarith [p.2.property.1]),
    min_le_left _ _⟩)

def bandClamp {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (p : Cylinder X) : Cylinder X :=
  (f p.1, ⟨min 1 (2 - 2 * p.2.val), le_min (by norm_num) (by nlinarith [p.2.property.2]),
    min_le_left _ _⟩)

def fromRepresentative {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (p : Cylinder X) :
    Space f :=
  if p.2.val ≤ 1 / 2 then core f (coreClamp p) else band f (bandClamp f p)

private theorem fromRepresentative_of_le {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    (p : Cylinder X) (hp : p.2.val ≤ 1 / 2) :
    fromRepresentative f p = core f (p.1, ⟨2 * p.2.val,
      by constructor <;> nlinarith [p.2.property.1]⟩) := by
  simp only [fromRepresentative, ite_eq_left hp, coreClamp,
    min_eq_right (by linarith : 2 * p.2.val ≤ 1)]

private theorem fromRepresentative_of_gt {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    (p : Cylinder X) (hp : 1 / 2 < p.2.val) :
    fromRepresentative f p = band f (f p.1, ⟨2 - 2 * p.2.val,
      by constructor <;> nlinarith [p.2.property.2]⟩) := by
  simp only [fromRepresentative, ite_eq_right (not_le.mpr hp), bandClamp,
    min_eq_right (by linarith : 2 - 2 * p.2.val ≤ 1)]

theorem continuous_fromRepresentative {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) :
    Continuous (fromRepresentative f) := by
  have ht : Continuous (fun p : Cylinder X => p.2.val) := continuous_subtype_val.comp continuous_snd
  have hc : Continuous (coreClamp : Cylinder X → Cylinder X) :=
    continuous_fst.prodMk ((continuous_const.min (continuous_const.mul ht)).subtype_mk _)
  have hb : Continuous (bandClamp f) :=
    (f.continuous.comp continuous_fst).prodMk
      ((continuous_const.min (continuous_const.sub (continuous_const.mul ht))).subtype_mk _)
  apply continuous_if_le ht continuous_const
    ((continuous_adjunctionLower _ _).comp hc).continuousOn
    ((continuous_adjunctionCell _ _).comp hb).continuousOn
  intro p hp
  have hc1 : coreClamp p = (p.1, ⟨1, by norm_num⟩) := by
    refine Prod.ext (by rfl) (Subtype.ext ?_)
    change min 1 (2 * p.2.val) = 1
    rw [hp]
    norm_num
  have hb1 : bandClamp f p = (f p.1, ⟨1, by norm_num⟩) := by
    refine Prod.ext (by rfl) (Subtype.ext ?_)
    change min 1 (2 - 2 * p.2.val) = 1
    rw [hp]
    norm_num
  dsimp only [comp_apply]
  rw [hc1, hb1]
  have h := (adjunction_coherence (boundaryInclusion (X := X)) (attachingMap f) (true, f p.1)).symm
  simpa only [boundaryInclusion, attachingMap, f.symm_apply_apply] using h

theorem fromRepresentative_eq_of_rel {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    {p q : Cylinder X} (h : mappingTorusRel f p q) :
    fromRepresentative f p = fromRepresentative f q := by
  obtain ⟨hp, hq, hz⟩ := h
  rw [fromRepresentative_of_gt f p (by rw [hp]; norm_num),
    fromRepresentative_of_le f q (by rw [hq]; norm_num)]
  have hpa : (f p.1, (⟨2 - 2 * p.2.val, by rw [hp]; norm_num⟩ : Set.Icc (0 : ℝ) 1)) =
      boundaryInclusion (X := X) (false, f p.1) := by
    refine Prod.ext (by rfl) (Subtype.ext ?_)
    change 2 - 2 * p.2.val = 0
    rw [hp]
    norm_num
  have hqa : (q.1, (⟨2 * q.2.val, by rw [hq]; norm_num⟩ : Set.Icc (0 : ℝ) 1)) =
      attachingMap f (false, f p.1) := by
    refine Prod.ext hz (Subtype.ext ?_)
    change 2 * q.2.val = 0
    rw [hq, mul_zero]
  rw [hpa, hqa]
  exact adjunction_coherence _ _ _

def fromMappingTorus {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) :
    MappingTorus f → Space f :=
  Quotient.lift (fromRepresentative f) (by
    intro p q h
    induction h with
    | rel _ _ h => exact fromRepresentative_eq_of_rel f h
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih')

theorem continuous_fromMappingTorus {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) :
    Continuous (fromMappingTorus f) :=
  Continuous.quotient_lift (continuous_fromRepresentative f) _

theorem from_to_core {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (p : Cylinder X) :
    fromMappingTorus f (toMappingTorus f (core f p)) = core f p := by
  change fromRepresentative f (p.1, ⟨p.2.val / 2, _⟩) = _
  rw [fromRepresentative_of_le f _ (by dsimp; linarith [p.2.property.2])]
  congr 1
  exact Prod.ext rfl (Subtype.ext (by dsimp; ring))

theorem from_to_band {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (p : Cylinder X) :
    fromMappingTorus f (toMappingTorus f (band f p)) = band f p := by
  change fromRepresentative f (f.symm p.1, ⟨1 - p.2.val / 2, _⟩) = _
  by_cases hp : p.2.val = 1
  · rw [fromRepresentative_of_le f _ (by dsimp; rw [hp]; norm_num)]
    have hq : (f.symm p.1, (⟨2 * (1 - p.2.val / 2), by rw [hp]; norm_num⟩ : Set.Icc (0 : ℝ) 1)) =
        attachingMap f (true, p.1) := by
      refine Prod.ext (by rfl) (Subtype.ext ?_)
      change 2 * (1 - p.2.val / 2) = 1
      rw [hp]
      norm_num
    have he : boundaryInclusion (X := X) (true, p.1) = p := by
      exact Prod.ext rfl (Subtype.ext hp.symm)
    rw [hq, ← he]
    exact (adjunction_coherence _ _ _).symm
  · have hplt : p.2.val < 1 := lt_of_le_of_ne p.2.property.2 hp
    rw [fromRepresentative_of_gt f _ (by dsimp; linarith), f.apply_symm_apply]
    congr 1
    exact Prod.ext rfl (Subtype.ext (by dsimp; ring))

theorem from_to {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (q : Space f) :
    fromMappingTorus f (toMappingTorus f q) = q := by
  induction q using Quot.inductionOn with
  | h p =>
    cases p with
    | inl x => exact from_to_band f x
    | inr x => exact from_to_core f x

theorem to_from {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (q : MappingTorus f) :
    toMappingTorus f (fromMappingTorus f q) = q := by
  induction q using Quotient.inductionOn with
  | h p =>
    change toMappingTorus f (fromRepresentative f p) = _
    by_cases hp : p.2.val ≤ 1 / 2
    · rw [fromRepresentative_of_le f p hp]
      change Quotient.mk (mappingTorusSetoid f) (p.1, ⟨(2 * p.2.val) / 2, _⟩) =
        Quotient.mk (mappingTorusSetoid f) p
      congr 1
      exact Prod.ext rfl (Subtype.ext (by ring))
    · rw [fromRepresentative_of_gt f p (not_le.mp hp)]
      change Quotient.mk (mappingTorusSetoid f) (f.symm (f p.1), ⟨1 - (2 - 2 * p.2.val) / 2, _⟩) =
        Quotient.mk (mappingTorusSetoid f) p
      rw [f.symm_apply_apply]
      congr 1
      exact Prod.ext rfl (Subtype.ext (by ring))

def homeomorphMappingTorus {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) :
    Space f ≃ₜ MappingTorus f where
  toFun := toMappingTorus f
  invFun := fromMappingTorus f
  left_inv := from_to f
  right_inv := to_from f
  continuous_toFun := continuous_toMappingTorus f
  continuous_invFun := continuous_fromMappingTorus f

theorem exists_homeomorph_mappingTorus {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) :
    Nonempty (Space f ≃ₜ MappingTorus f) :=
  ⟨homeomorphMappingTorus f⟩

end DoubleSlab
end DifferentialGeometry.Topology

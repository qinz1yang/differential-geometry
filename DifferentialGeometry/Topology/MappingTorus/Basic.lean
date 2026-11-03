module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Topology

open Function Set

def mappingTorusRel {X : Type*} [TopologicalSpace X] (f : X → X) :
    X × Set.Icc (0 : ℝ) 1 → X × Set.Icc (0 : ℝ) 1 → Prop :=
  fun p q => (p.2 : ℝ) = 1 ∧ (q.2 : ℝ) = 0 ∧ q.1 = f p.1

def mappingTorusSetoid {X : Type*} [TopologicalSpace X] (f : X → X) :
    Setoid (X × Set.Icc (0 : ℝ) 1) :=
  Relation.EqvGen.setoid (mappingTorusRel f)

abbrev MappingTorus {X : Type*} [TopologicalSpace X] (f : X → X) :=
  Quotient (mappingTorusSetoid f)

def mappingTorusToCircle {X : Type*} [TopologicalSpace X] (Phi : ℝ → X ≃ₜ X) :
    X × Set.Icc (0 : ℝ) 1 → X × AddCircle (1 : ℝ) :=
  fun p => (Phi (p.2 : ℝ) p.1, ((p.2 : ℝ) : AddCircle (1 : ℝ)))

theorem continuous_mappingTorusToCircle {X : Type*} [TopologicalSpace X]
    (Phi : ℝ → X ≃ₜ X)
    (hPhi : Continuous fun p : X × ℝ => Phi p.2 p.1) :
    Continuous (mappingTorusToCircle Phi) := by
  have hI : Continuous fun p : X × Set.Icc (0 : ℝ) 1 => (p.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hpair : Continuous fun p : X × Set.Icc (0 : ℝ) 1 => (p.1, (p.2 : ℝ)) :=
    continuous_fst.prodMk hI
  refine Continuous.prodMk ?_ ?_
  · exact hPhi.comp hpair
  · exact (AddCircle.continuous_mk' (1 : ℝ)).comp hI

theorem mappingTorusToCircle_eq_of_rel {X : Type*} [TopologicalSpace X]
    (f : X ≃ₜ X) (Phi : ℝ → X ≃ₜ X)
    (h0 : ∀ x : X, Phi 0 x = x) (h1 : ∀ x : X, Phi 1 x = f x)
    {p q : X × Set.Icc (0 : ℝ) 1} (h : mappingTorusRel f p q) :
    mappingTorusToCircle Phi p = mappingTorusToCircle Phi q := by
  obtain ⟨hp, hq, hpq⟩ := h
  simp only [mappingTorusToCircle]
  rw [hp, hq, h1 p.1, h0 q.1]
  simp only [hpq, AddCircle.coe_period, AddCircle.coe_zero]

def mappingTorusDescend {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    (Phi : ℝ → X ≃ₜ X) (h0 : ∀ x : X, Phi 0 x = x) (h1 : ∀ x : X, Phi 1 x = f x) :
    MappingTorus f → X × AddCircle (1 : ℝ) :=
  Quotient.lift (mappingTorusToCircle Phi) fun _ _ h => by
    induction h with
    | rel x y hxy => exact mappingTorusToCircle_eq_of_rel f Phi h0 h1 hxy
    | refl x => rfl
    | symm x y hxy ih => exact ih.symm
    | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz

@[simp]
theorem mappingTorusDescend_mk {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    (Phi : ℝ → X ≃ₜ X) (h0 : ∀ x : X, Phi 0 x = x) (h1 : ∀ x : X, Phi 1 x = f x)
    (p : X × Set.Icc (0 : ℝ) 1) :
    mappingTorusDescend f Phi h0 h1 (Quotient.mk _ p) =
      (Phi (p.2 : ℝ) p.1, ((p.2 : ℝ) : AddCircle (1 : ℝ))) := rfl

theorem continuous_mappingTorusDescend {X : Type*} [TopologicalSpace X]
    (f : X ≃ₜ X) (Phi : ℝ → X ≃ₜ X)
    (hPhi : Continuous fun p : X × ℝ => Phi p.2 p.1)
    (h0 : ∀ x : X, Phi 0 x = x) (h1 : ∀ x : X, Phi 1 x = f x) :
    Continuous (mappingTorusDescend f Phi h0 h1) :=
  Continuous.quotient_lift (continuous_mappingTorusToCircle Phi hPhi) _

private lemma addCircle_one_coe_eq_coe {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : ((s : ℝ) : AddCircle (1 : ℝ)) = ((t : ℝ) : AddCircle (1 : ℝ))) :
    s = t ∨ (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1) := by
  have h01 : ((0 : ℝ) : AddCircle (1 : ℝ)) = ((1 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_zero, AddCircle.coe_period]
  have h0I : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨le_refl _, by norm_num⟩
  rcases lt_or_eq_of_le hs.2 with hslt | hseq
  · rcases lt_or_eq_of_le ht.2 with htlt | hteq
    · have hsI : s ∈ Set.Ico (0 : ℝ) (0 + 1) :=
        ⟨hs.1, by simpa only [zero_add] using hslt⟩
      have htI : t ∈ Set.Ico (0 : ℝ) (0 + 1) :=
        ⟨ht.1, by simpa only [zero_add] using htlt⟩
      exact Or.inl ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) hsI htI).mp h)
    · have hsI : s ∈ Set.Ico (0 : ℝ) (0 + 1) :=
        ⟨hs.1, by simpa only [zero_add] using hslt⟩
      have hsz : s = 0 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) hsI h0I).mp
        (h.trans (by rw [hteq]; exact h01.symm))
      exact Or.inr (Or.inr ⟨hsz, hteq⟩)
  · rcases lt_or_eq_of_le ht.2 with htlt | hteq
    · have htI : t ∈ Set.Ico (0 : ℝ) (0 + 1) :=
        ⟨ht.1, by simpa only [zero_add] using htlt⟩
      have htz : t = 0 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) htI h0I).mp
        ((hseq ▸ h).symm.trans h01.symm)
      exact Or.inr (Or.inl ⟨hseq, htz⟩)
    · exact Or.inl (hseq.trans hteq.symm)

theorem mappingTorusDescend_injective {X : Type*} [TopologicalSpace X]
    (f : X ≃ₜ X) (Phi : ℝ → X ≃ₜ X)
    (h0 : ∀ x : X, Phi 0 x = x) (h1 : ∀ x : X, Phi 1 x = f x) :
    Function.Injective (mappingTorusDescend f Phi h0 h1) := by
  intro x y hxy
  revert hxy
  refine Quotient.inductionOn x ?_
  intro p
  refine Quotient.inductionOn y ?_
  intro q hpq
  have hfst : Phi (p.2 : ℝ) p.1 = Phi (q.2 : ℝ) q.1 := by
    simpa only [mappingTorusDescend, Quotient.lift_mk, mappingTorusToCircle]
      using congrArg Prod.fst hpq
  have hsnd : ((p.2 : ℝ) : AddCircle (1 : ℝ)) = ((q.2 : ℝ) : AddCircle (1 : ℝ)) := by
    simpa only [mappingTorusDescend, Quotient.lift_mk, mappingTorusToCircle]
      using congrArg Prod.snd hpq
  rcases addCircle_one_coe_eq_coe p.2.2 q.2.2 hsnd with hst | ⟨hp1, hq0⟩ | ⟨hp0, hq1⟩
  · have hz : p = q := by
      refine Prod.ext ?_ (Subtype.ext hst)
      exact (Phi (p.2 : ℝ)).injective (by rw [← hst] at hfst; exact hfst)
    rw [hz]
  · have hrel : mappingTorusRel f p q := by
      refine ⟨hp1, hq0, ?_⟩
      rw [hp1, hq0, h1 p.1, h0 q.1] at hfst
      exact hfst.symm
    exact Quotient.sound (Relation.EqvGen.rel _ _ hrel)
  · have hrel : mappingTorusRel f q p := by
      refine ⟨hq1, hp0, ?_⟩
      rw [hp0, hq1, h1 q.1, h0 p.1] at hfst
      exact hfst
    exact Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hrel))

theorem mappingTorusDescend_surjective {X : Type*} [TopologicalSpace X]
    (f : X ≃ₜ X) (Phi : ℝ → X ≃ₜ X)
    (h0 : ∀ x : X, Phi 0 x = x) (h1 : ∀ x : X, Phi 1 x = f x) :
    Function.Surjective (mappingTorusDescend f Phi h0 h1) := by
  rintro ⟨w, u⟩
  obtain ⟨t, ht, htu⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) u
  let z : X := (Phi t).symm w
  let p : X × Set.Icc (0 : ℝ) 1 := (z, ⟨t, ⟨ht.1, le_of_lt ht.2⟩⟩)
  refine ⟨Quotient.mk _ p, ?_⟩
  have hval : ((p.2 : ℝ)) = t := rfl
  rw [mappingTorusDescend, Quotient.lift_mk, mappingTorusToCircle, hval]
  refine Prod.ext ?_ htu
  exact (Phi t).apply_symm_apply w

theorem mappingTorusDescend_bijective {X : Type*} [TopologicalSpace X]
    (f : X ≃ₜ X) (Phi : ℝ → X ≃ₜ X)
    (h0 : ∀ x : X, Phi 0 x = x) (h1 : ∀ x : X, Phi 1 x = f x) :
    Function.Bijective (mappingTorusDescend f Phi h0 h1) :=
  ⟨mappingTorusDescend_injective f Phi h0 h1,
    mappingTorusDescend_surjective f Phi h0 h1⟩

namespace MappingTorus

def homeomorph {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (f : X ≃ₜ X) (Phi : ℝ → X ≃ₜ X)
    (hPhi : Continuous fun p : X × ℝ => Phi p.2 p.1)
    (h0 : ∀ x : X, Phi 0 x = x) (h1 : ∀ x : X, Phi 1 x = f x) :
    MappingTorus f ≃ₜ X × AddCircle (1 : ℝ) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (mappingTorusDescend_bijective f Phi h0 h1))
    (continuous_mappingTorusDescend f Phi hPhi h0 h1)

end MappingTorus
end DifferentialGeometry.Topology

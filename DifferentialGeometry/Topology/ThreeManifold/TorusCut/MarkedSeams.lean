module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Finset.Card
public import DifferentialGeometry.Topology.ThreeManifold.SeamPairing
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder

@[expose] public section

namespace DifferentialGeometry.Topology
universe u v w

theorem finite_tagged_indices {I : Type u} {J : I → Type v}
    [Finite I] [∀ i, Finite (J i)] : Finite (Sigma J) := inferInstance

def reindex {I I' : Type u} {J : I → Type v} {J' : I' → Type v}
    (e : I ≃ I') (f : ∀ i, J i ≃ J' (e i)) : Sigma J ≃ Sigma J' :=
  Equiv.sigmaCongr e f

theorem reindex_payload {I I' : Type u} {J : I → Type v} {J' : I' → Type v}
    (e : I ≃ I') (f : ∀ i, J i ≃ J' (e i))
    {A : Type w} (payload : Sigma J → A) (x : Sigma J) :
    payload ((reindex e f).symm (reindex e f x)) = payload x := by simp

structure PairedSides (S : Type u) where
  mate : S → S
  involutive : Function.Involutive mate
  no_fixed : ∀ s, mate s ≠ s

namespace PairedSides
variable {S : Type u} (P : PairedSides S)

def sideSetoid : Setoid S :=
  DifferentialGeometry.Topology.ThreeManifold.involutionSetoid P.mate P.involutive

abbrev Seam := Quotient P.sideSetoid

def seam (s : S) : P.Seam := Quotient.mk P.sideSetoid s

instance [Finite S] : Finite P.Seam := inferInstance

theorem seam_mate (s : S) : P.seam (P.mate s) = P.seam s :=
  (Quotient.eq).2 (Or.inr (P.involutive s))

theorem seam_fiber (s : S) : {t | P.seam t = P.seam s} = {s, P.mate s} := by
  ext t
  rw [Set.mem_ofPred_eq,
    show P.seam t = P.seam s ↔ t = s ∨ P.mate t = s from Quotient.eq]
  constructor
  · rintro (h | h)
    · exact Set.mem_insert_iff.mpr (Or.inl h)
    · have ht : t = P.mate s := by rw [← h, P.involutive]
      simp [ht]
  · intro h
    rcases Set.mem_insert_iff.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [Set.mem_singleton_iff.mp h, P.involutive])

theorem paired_range {T : Type v} {A : Type w}
    (e : S → T → A) (φ : S → T ≃ T)
    (commute : ∀ s x, e (P.mate s) (φ s x) = e s x) (s : S) :
    Set.range (e (P.mate s)) = Set.range (e s) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(φ s).symm x, ?_⟩
    simpa using (commute s ((φ s).symm x)).symm
  · rintro ⟨x, rfl⟩
    exact ⟨φ s x, commute s x⟩

noncomputable def seamImage {T : Type v} {A : Type w}
    (e : S → T → A) (φ : S → T ≃ T)
    (commute : ∀ s x, e (P.mate s) (φ s x) = e s x) : P.Seam → Set A :=
  DifferentialGeometry.Topology.ThreeManifold.involutionQuotientRange
    P.mate P.involutive e φ commute

theorem seamImage_side {T : Type v} {A : Type w}
    (e : S → T → A) (φ : S → T ≃ T)
    (commute : ∀ s x, e (P.mate s) (φ s x) = e s x) (s : S) :
    P.seamImage e φ commute (P.seam s) = Set.range (e s) :=
  DifferentialGeometry.Topology.ThreeManifold.involutionQuotientRange_mk
    P.mate P.involutive e φ commute s
end PairedSides
end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology
noncomputable section
open scoped ContinuousMap

abbrev ExampleSide := Fin 2 × Bool

def twoLoopSides : PairedSides ExampleSide where
  mate s := (s.1, !s.2)
  involutive s := by simp
  no_fixed s := by
    intro h
    have hb := congrArg Prod.snd h
    cases s.2 <;> simp at hb

theorem two_descriptions_one_seam (i : Fin 2) :
    twoLoopSides.seam (i, false) = twoLoopSides.seam (i, true) :=
  (Quotient.eq).2 (Or.inr rfl)

theorem repeated_torus_types_keep_labels :
    twoLoopSides.seam (0, false) ≠ twoLoopSides.seam (1, false) := by
  intro h
  rcases (Quotient.eq).1 h with h | h
  · exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst h)
  · exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst h)

def oneCarrier (_ : ExampleSide) : Unit := ()

theorem loops_are_not_fixed_sides (s : ExampleSide) :
    oneCarrier (twoLoopSides.mate s) = oneCarrier s ∧ twoLoopSides.mate s ≠ s :=
  ⟨rfl, twoLoopSides.no_fixed s⟩

def swapTorus : DifferentialGeometry.Topology.Torus ≃ₜ DifferentialGeometry.Topology.Torus := Homeomorph.prodComm Circle Circle

def exampleSideMap (s : ExampleSide) : C(DifferentialGeometry.Topology.Torus, TorusCylinder) :=
  if s.2 then (torusAt (s.1.val : ℝ)).comp (⟨swapTorus, swapTorus.continuous⟩ : C(DifferentialGeometry.Topology.Torus, DifferentialGeometry.Topology.Torus))
  else torusAt (s.1.val : ℝ)

def examplePairing (_ : ExampleSide) : DifferentialGeometry.Topology.Torus ≃ DifferentialGeometry.Topology.Torus := swapTorus.toEquiv

theorem example_pairing_commutes (s : ExampleSide) (x : DifferentialGeometry.Topology.Torus) :
    exampleSideMap (twoLoopSides.mate s) (examplePairing s x) = exampleSideMap s x := by
  rcases s with ⟨i, b⟩
  cases b <;> rfl

def actualSeamImage := twoLoopSides.seamImage
  (fun s => exampleSideMap s) examplePairing example_pairing_commutes

theorem seam_image (i : Fin 2) :
    actualSeamImage (twoLoopSides.seam (i, false)) = Set.range (torusAt (i.val : ℝ)) := rfl

theorem seams_disjoint :
    Disjoint (actualSeamImage (twoLoopSides.seam (0, false)))
      (actualSeamImage (twoLoopSides.seam (1, false))) := by
  rw [seam_image, seam_image]
  simpa using torus_two_sides_disjoint 0 1 zero_ne_one

theorem both_side_maps_piOne_injective (s : ExampleSide) (p : DifferentialGeometry.Topology.Torus) :
    Function.Injective (FundamentalGroup.map (exampleSideMap s) p) := by
  apply DifferentialGeometry.Topology.injective_fundamentalGroup_map_of_leftInverse
    (exampleSideMap s)
    (if s.2 then (⟨swapTorus.symm, swapTorus.symm.continuous⟩ : C(DifferentialGeometry.Topology.Torus, DifferentialGeometry.Topology.Torus)).comp ContinuousMap.fst else ContinuousMap.fst)
  intro x
  rcases s with ⟨i, b⟩
  cases b <;> rfl

theorem tagged_torus_maps_transport (x : Σ _ : Fin 2, Fin 1) :
    (fun z : (Σ _ : Fin 2, Fin 1) => torusAt (z.1.val : ℝ))
      ((reindex (J := fun _ : Fin 2 => Fin 1) (J' := fun _ : Fin 2 => Fin 1) (Equiv.swap (0 : Fin 2) 1) (fun _ => Equiv.refl (Fin 1))).symm
        (reindex (J := fun _ : Fin 2 => Fin 1) (J' := fun _ : Fin 2 => Fin 1) (Equiv.swap (0 : Fin 2) 1) (fun _ => Equiv.refl (Fin 1)) x)) =
      torusAt (x.1.val : ℝ) :=
  reindex_payload (J := fun _ : Fin 2 => Fin 1) (J' := fun _ : Fin 2 => Fin 1) _ _ (fun z => torusAt (z.1.val : ℝ)) x

end
end DifferentialGeometry.Topology

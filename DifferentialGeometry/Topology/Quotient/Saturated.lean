module

public import Mathlib.Topology.Constructions
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Homeomorph.Quotient
public import Mathlib.Topology.Maps.Basic

@[expose] public section

set_option autoImplicit false

open Set _root_.Topology

namespace DifferentialGeometry.Topology

noncomputable def quotientHomeomorphOfSaturated {X Q : Type*} [TopologicalSpace X] [TopologicalSpace Q]
    {q : X → Q} (hq : IsQuotientMap q) {A : Set X} (hAopen : IsOpen A)
    (hA : q ⁻¹' (q '' A) = A) :
    Quotient (Setoid.comap (Subtype.val : A → X) (Setoid.ker q)) ≃ₜ q '' A := by
  have hBopen : IsOpen (q '' A) := by
    rw [← hq.isCoinducing.isOpen_preimage, hA]
    exact hAopen
  let e : A ≃ₜ q ⁻¹' (q '' A) := Homeomorph.setCongr hA.symm
  let qA : A → q '' A := ((q '' A).restrictPreimage q) ∘ e
  have hqA : IsQuotientMap qA := by
    have hres := hq.restrictPreimage_isOpen (s := q '' A) hBopen
    exact hres.comp e.isQuotientMap
  have hrel : ∀ x y : A,
      Setoid.comap (Subtype.val : A → X) (Setoid.ker q) x y ↔ Setoid.ker qA x y := by
    intro x y
    change q x.val = q y.val ↔ qA x = qA y
    rw [Subtype.ext_iff]
    have hxq : ((qA x : q '' A) : Q) = q x.val := rfl
    have hyq : ((qA y : q '' A) : Q) = q y.val := rfl
    rw [hxq, hyq]
  exact (Homeomorph.Quotient.congrRight hrel).trans
      (hqA.homeomorph (f := ⟨qA, hqA.continuous⟩))

end DifferentialGeometry.Topology

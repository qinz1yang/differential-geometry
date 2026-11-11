module

public import Mathlib.Order.Fin.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgeryKernelHistory

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.Surgery DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def embIdx {H K : ObservedHistory.{u}} (hHK : H.eventCount ≤ K.eventCount)
    (j : Fin (H.eventCount + 1)) : Fin (K.eventCount + 1) :=
  Fin.castLE (Nat.succ_le_succ hHK) j

structure HistEmb (H K : ObservedHistory.{u}) : Prop where
  le : H.eventCount ≤ K.eventCount
  stage_eq : ∀ j : Fin (H.eventCount + 1), H.stage j = K.stage (embIdx le j)
  crossing : ∀ (i : Fin H.eventCount) (p : (H.stage i.castSucc).Carrier)
    (q : (H.stage i.succ).Carrier), (H.event i).RegularCrossing p q →
    (K.event (Fin.castLE le i)).RegularCrossing
      (carrierHomeo (stage_eq i.castSucc) p) (carrierHomeo (stage_eq i.succ) q)
  time_eq : ∀ j : Fin (H.eventCount + 1), H.time j = K.time (embIdx le j)
  horizon_le : H.horizon ≤ K.horizon
  beyond : ∀ k : Fin (K.eventCount + 1), H.eventCount < k.val → H.horizon < K.time k

namespace HistEmb

variable {H K : ObservedHistory.{u}} (E : LongTime.HistEmb H K)

def cst (j : Fin (H.eventCount + 1)) :
    (H.stage j).Carrier ≃ₜ (K.stage (embIdx E.le j)).Carrier :=
  carrierHomeo (E.stage_eq j)

def preIdx {last : Fin (H.eventCount + 1)} (j' : Fin (K.eventCount + 1))
    (hl : j' ≤ embIdx E.le last) : Fin (H.eventCount + 1) :=
  ⟨j'.val, lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hl) last.isLt⟩

def traceMap {first last : Fin (H.eventCount + 1)} {hle : first ≤ last}
    {x : (H.stage last).Carrier} (A : BackwardPointTrace H first last hle x) :
    BackwardPointTrace K (embIdx E.le first) (embIdx E.le last)
      (let h : embIdx E.le first ≤ embIdx E.le last :=
        (Fin.castLE_le_castLE_iff (Nat.succ_le_succ E.le)).mpr hle; h) (E.cst last x) where
  point j' hf hl :=
    E.cst (E.preIdx j' hl)
      (A.point (E.preIdx j' hl) (by
        have := Fin.le_iff_val_le_val.mp hf
        exact Fin.le_iff_val_le_val.mpr this) (by
        exact Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hl)))
  endpoint_eq := by
    exact congrArg (E.cst last) A.endpoint_eq
  crossing i' hf hl := by
    exact E.crossing ⟨i'.val, by
        have := Fin.le_iff_val_le_val.mp hl
        have h2 := last.isLt
        simp only [Fin.val_succ, embIdx, Fin.val_castLE] at this
        omega⟩ _ _ (A.crossing _ _ _)

def domMap (first last : Fin (H.eventCount + 1)) (hle : first ≤ last) :
    C(H.backwardSurvivorDomain first last hle,
      K.backwardSurvivorDomain (embIdx E.le first) (embIdx E.le last)
        (let h : embIdx E.le first ≤ embIdx E.le last :=
          (Fin.castLE_le_castLE_iff (Nat.succ_le_succ E.le)).mpr hle; h)) :=
  ⟨fun z => ⟨E.cst last z.val, ⟨E.traceMap (Classical.choice z.property)⟩⟩,
    Continuous.subtype_mk ((E.cst last).continuous.comp continuous_subtype_val) _⟩

theorem domMap_val (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (z : H.backwardSurvivorDomain first last hle) :
    (E.domMap first last hle z).val = E.cst last z.val := rfl

theorem survivorMap_domMap (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (j : Fin (H.eventCount + 1)) (hj : first ≤ j) (hl : j ≤ last)
    (z : H.backwardSurvivorDomain first last hle) :
    K.backwardSurvivorMap (embIdx E.le first) (embIdx E.le last)
      (let h : embIdx E.le first ≤ embIdx E.le last :=
        (Fin.castLE_le_castLE_iff (Nat.succ_le_succ E.le)).mpr hle; h)
      (embIdx E.le j)
      (let h : embIdx E.le first ≤ embIdx E.le j :=
        (Fin.castLE_le_castLE_iff (Nat.succ_le_succ E.le)).mpr hj; h)
      (let h : embIdx E.le j ≤ embIdx E.le last :=
        (Fin.castLE_le_castLE_iff (Nat.succ_le_succ E.le)).mpr hl; h) (E.domMap first last hle z) =
    E.cst j (H.backwardSurvivorMap first last hle j hj hl z) := by
  rw [K.backwardSurvivorMap_eq_point _ _ _ _ _ _ _ (E.traceMap (Classical.choice z.property)),
    H.backwardSurvivorMap_eq_point _ _ _ _ _ _ _ (Classical.choice z.property)]
  rfl

end HistEmb

end DifferentialGeometry.RicciFlow.LongTime

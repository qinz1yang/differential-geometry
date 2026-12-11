module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

public section

open Filter Set
open scoped Topology Interval

namespace DifferentialGeometry.Analysis.TimeInterval

inductive TimeEndpoint where
  | negInf
  | finite (t : Real)
  | posInf

namespace TimeEndpoint

@[expose] def lowerLt (a : TimeEndpoint) (t : Real) : Prop :=
  match a with
  | negInf => True
  | finite s => s < t
  | posInf => False

def lowerLe (a : TimeEndpoint) (t : Real) : Prop :=
  match a with
  | negInf => True
  | finite s => s <= t
  | posInf => False

@[expose] def upperLt (t : Real) (b : TimeEndpoint) : Prop :=
  match b with
  | negInf => False
  | finite s => t < s
  | posInf => True

def upperLe (t : Real) (b : TimeEndpoint) : Prop :=
  match b with
  | negInf => False
  | finite s => t <= s
  | posInf => True

@[expose] def lowerMem (closed : Bool) (a : TimeEndpoint) (t : Real) : Prop :=
  match closed, a with
  | _, negInf => True
  | true, finite s => s <= t
  | false, finite s => s < t
  | _, posInf => False

@[expose] def upperMem (closed : Bool) (t : Real) (b : TimeEndpoint) : Prop :=
  match closed, b with
  | _, negInf => False
  | true, finite s => t <= s
  | false, finite s => t < s
  | _, posInf => True

private theorem lowerLt_to_mem (closed : Bool) {a : TimeEndpoint} {t : Real}
    (h : lowerLt a t) :
  lowerMem closed a t := by
  cases closed
  · cases a with
    | negInf => simp [lowerMem]
    | finite s => exact h
    | posInf => simp [lowerLt] at h
  · cases a with
    | negInf => simp [lowerMem]
    | finite s =>
        exact le_of_lt h
    | posInf => simp [lowerLt] at h

private theorem upperLt_to_mem (closed : Bool) {b : TimeEndpoint} {t : Real}
    (h : upperLt t b) :
  upperMem closed t b := by
  cases closed
  · cases b with
    | negInf => simp [upperLt] at h
    | finite s => exact h
    | posInf => simp [upperMem]
  · cases b with
    | negInf => simp [upperLt] at h
    | finite s =>
        exact le_of_lt h
    | posInf => simp [upperMem]

end TimeEndpoint

structure RealTimeInterval where
  carrier : Set Real
  regular : Set Real
  initial : Real
  initial_mem : initial ∈ carrier
  regular_subset : regular ⊆ carrier
  regular_isOpen : IsOpen regular
  regular_mem_nhds : ∀ {t : Real}, t ∈ regular -> carrier ∈ 𝓝 t


namespace RealTimeInterval

private theorem endpointCarrier_mem_nhds
    (a b : TimeEndpoint) (lowerClosed upperClosed : Bool) {t : Real}
    (ht : TimeEndpoint.lowerLt a t ∧ TimeEndpoint.upperLt t b) :
    {s : Real |
      TimeEndpoint.lowerMem lowerClosed a s ∧
        TimeEndpoint.upperMem upperClosed s b} ∈ 𝓝 t := by
  have hstrict :
      {s : Real | TimeEndpoint.lowerLt a s ∧ TimeEndpoint.upperLt s b} ∈ 𝓝 t := by
    cases a with
    | negInf =>
        cases b with
        | negInf =>
            simp [TimeEndpoint.upperLt] at ht
        | finite b =>
            refine Filter.mem_of_superset (Iio_mem_nhds ht.2) ?_
            intro s hs
            exact ⟨trivial, hs⟩
        | posInf =>
            simp [TimeEndpoint.lowerLt, TimeEndpoint.upperLt]
    | finite a =>
        cases b with
        | negInf =>
            simp [TimeEndpoint.upperLt] at ht
        | finite b =>
            change Set.Ioo a b ∈ 𝓝 t
            exact Ioo_mem_nhds ht.1 ht.2
        | posInf =>
            refine Filter.mem_of_superset (Ioi_mem_nhds ht.1) ?_
            intro s hs
            exact ⟨hs, trivial⟩
    | posInf =>
        simp [TimeEndpoint.lowerLt] at ht
  exact
    Filter.mem_of_superset hstrict (by
      intro s hs
      exact
        ⟨TimeEndpoint.lowerLt_to_mem lowerClosed hs.1,
          TimeEndpoint.upperLt_to_mem upperClosed hs.2⟩)

abbrev FlowTime (D : RealTimeInterval) : Type := {t : Real // t ∈ D.carrier}

abbrev RegularTime (D : RealTimeInterval) : Type := {t : Real // t ∈ D.regular}

@[expose] def initialTime (D : RealTimeInterval) : D.FlowTime :=
  ⟨D.initial, D.initial_mem⟩

@[expose] def regularToFlow {D : RealTimeInterval} (t : D.RegularTime) : D.FlowTime :=
  ⟨t.1, D.regular_subset t.2⟩

@[expose] def timeShift (D : RealTimeInterval) (τ : Real) : RealTimeInterval where
  carrier := {s : Real | s + τ ∈ D.carrier}
  regular := {s : Real | s + τ ∈ D.regular}
  initial := D.initial - τ
  initial_mem := by
    simpa [sub_add_cancel] using D.initial_mem
  regular_subset := by
    intro s hs
    exact D.regular_subset hs
  regular_isOpen := by
    exact D.regular_isOpen.preimage (continuous_id.add continuous_const)
  regular_mem_nhds := by
    intro s hs
    simpa [Set.preimage] using
      (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
        (D.regular_mem_nhds hs)

private theorem mapAffine_image_eq_preimage (a b : Real) (hb : 0 < b) (S : Set Real) :
    (fun s : Real => a + s / b) '' S = {t : Real | b * (t - a) ∈ S} := by
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    change b * ((a + s / b) - a) ∈ S
    have hcancel : b * ((a + s / b) - a) = s := by
      field_simp [ne_of_gt hb]
      ring
    rwa [hcancel]
  · intro ht
    refine ⟨b * (t - a), ht, ?_⟩
    field_simp [ne_of_gt hb]
    ring

@[expose] noncomputable def mapAffine (D : RealTimeInterval) (a b : Real) (hb : 0 < b) :
    RealTimeInterval where
  carrier := (fun s : Real => a + s / b) '' D.carrier
  regular := (fun s : Real => a + s / b) '' D.regular
  initial := a + D.initial / b
  initial_mem := ⟨D.initial, D.initial_mem, rfl⟩
  regular_subset := by
    rintro t ⟨s, hs, rfl⟩
    exact ⟨s, D.regular_subset hs, rfl⟩
  regular_isOpen := by
    rw [mapAffine_image_eq_preimage a b hb]
    exact D.regular_isOpen.preimage (continuous_const.mul (continuous_id.sub continuous_const))
  regular_mem_nhds := by
    rintro t ⟨s, hs, rfl⟩
    rw [mapAffine_image_eq_preimage a b hb]
    have hmaps : b * (s / b) = s := by
      field_simp [ne_of_gt hb]
    have hcont : ContinuousAt (fun t : Real => b * (t - a)) (a + s / b) :=
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt
    have hpre := hcont.preimage_mem_nhds (by simpa [hmaps] using D.regular_mem_nhds hs)
    simpa [Set.preimage, hmaps] using hpre

@[expose] def ofEndpoints
    (a b : TimeEndpoint) (lowerClosed upperClosed : Bool)
    (initial : Real)
    (hinit :
      TimeEndpoint.lowerMem lowerClosed a initial ∧
        TimeEndpoint.upperMem upperClosed initial b) : RealTimeInterval where
  carrier := {t : Real |
    TimeEndpoint.lowerMem lowerClosed a t ∧
      TimeEndpoint.upperMem upperClosed t b}
  regular := {t : Real | TimeEndpoint.lowerLt a t ∧ TimeEndpoint.upperLt t b}
  initial := initial
  initial_mem := hinit
  regular_subset := by
    intro t ht
    exact
      ⟨TimeEndpoint.lowerLt_to_mem lowerClosed ht.1,
        TimeEndpoint.upperLt_to_mem upperClosed ht.2⟩
  regular_isOpen := by
    have h1 : IsOpen {t : Real | TimeEndpoint.lowerLt a t} := by
      cases a with
      | negInf => simp [TimeEndpoint.lowerLt]
      | finite s =>
          change IsOpen (Set.Ioi s)
          exact isOpen_Ioi
      | posInf => simp [TimeEndpoint.lowerLt]
    have h2 : IsOpen {t : Real | TimeEndpoint.upperLt t b} := by
      cases b with
      | negInf => simp [TimeEndpoint.upperLt]
      | finite s =>
          change IsOpen (Set.Iio s)
          exact isOpen_Iio
      | posInf => simp [TimeEndpoint.upperLt]
    exact h1.inter h2
  regular_mem_nhds := by
    intro t ht
    exact endpointCarrier_mem_nhds a b lowerClosed upperClosed ht

@[expose] def closed (a b : Real) (hab : a ≤ b) : RealTimeInterval where
  carrier := Set.Icc a b
  regular := Set.Ioo a b
  initial := a
  initial_mem := ⟨le_rfl, hab⟩
  regular_subset := by
    intro t ht
    exact ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  regular_isOpen := isOpen_Ioo
  regular_mem_nhds := by
    intro t ht
    exact Icc_mem_nhds ht.1 ht.2

@[expose] def closedOpen (a b : Real) (hab : a < b) : RealTimeInterval where
  carrier := Set.Ico a b
  regular := Set.Ioo a b
  initial := a
  initial_mem := ⟨le_rfl, hab⟩
  regular_subset := by
    intro t ht
    exact ⟨le_of_lt ht.1, ht.2⟩
  regular_isOpen := isOpen_Ioo
  regular_mem_nhds := by
    intro t ht
    exact Ico_mem_nhds ht.1 ht.2

@[expose] def openInterval (a b t₀ : Real) (ht₀ : t₀ ∈ Set.Ioo a b) : RealTimeInterval where
  carrier := Set.Ioo a b
  regular := Set.Ioo a b
  initial := t₀
  initial_mem := ht₀
  regular_subset := by
    intro t ht
    exact ht
  regular_isOpen := isOpen_Ioo
  regular_mem_nhds := by
    intro t ht
    exact Ioo_mem_nhds ht.1 ht.2

@[expose] def ancient (T : Real) : RealTimeInterval :=
  ofEndpoints TimeEndpoint.negInf (TimeEndpoint.finite T) false false (T - 1) (by
    simp [TimeEndpoint.lowerMem, TimeEndpoint.upperMem])

@[expose] noncomputable def openWindowLeft (a t₀ : Real) (n : Nat) : Real :=
  a + (t₀ - a) / ((n : Real) + 2)

@[expose] noncomputable def openWindowRight (b t₀ : Real) (n : Nat) : Real :=
  b - (b - t₀) / ((n : Real) + 2)

@[expose] noncomputable def openWindow (a b t₀ : Real) (n : Nat) : Set Real :=
  Set.Icc (openWindowLeft a t₀ n) (openWindowRight b t₀ n)

@[expose] def openClosed (a b t₀ : Real) (ht₀ : t₀ ∈ Set.Ioc a b) : RealTimeInterval where
  carrier := Set.Ioc a b
  regular := Set.Ioo a b
  initial := t₀
  initial_mem := ht₀
  regular_subset := by
    intro t ht
    exact ⟨ht.1, le_of_lt ht.2⟩
  regular_isOpen := isOpen_Ioo
  regular_mem_nhds := by
    intro t ht
    exact Ioc_mem_nhds ht.1 ht.2

@[expose] def closedInfinite (a : Real) : RealTimeInterval where
  carrier := Set.Ici a
  regular := Set.Ioi a
  initial := a
  initial_mem := by
    exact Set.mem_Ici.mpr le_rfl
  regular_subset := by
    intro t ht
    exact Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp ht))
  regular_isOpen := isOpen_Ioi
  regular_mem_nhds := by
    intro t ht
    exact Ici_mem_nhds (Set.mem_Ioi.mp ht)

@[expose] def openInfinite (a t₀ : Real) (ht₀ : a < t₀) : RealTimeInterval where
  carrier := Set.Ioi a
  regular := Set.Ioi a
  initial := t₀
  initial_mem := ht₀
  regular_subset := by
    intro t ht
    exact ht
  regular_isOpen := isOpen_Ioi
  regular_mem_nhds := by
    intro t ht
    exact Ioi_mem_nhds ht

@[expose] def infiniteClosed (b t₀ : Real) (ht₀ : t₀ ≤ b) : RealTimeInterval where
  carrier := Set.Iic b
  regular := Set.Iio b
  initial := t₀
  initial_mem := ht₀
  regular_subset := by
    intro t ht
    exact Set.mem_Iic.mpr (le_of_lt (Set.mem_Iio.mp ht))
  regular_isOpen := isOpen_Iio
  regular_mem_nhds := by
    intro t ht
    exact Iic_mem_nhds (Set.mem_Iio.mp ht)

@[expose] def infiniteOpen (b t₀ : Real) (ht₀ : t₀ < b) : RealTimeInterval where
  carrier := Set.Iio b
  regular := Set.Iio b
  initial := t₀
  initial_mem := ht₀
  regular_subset := by
    intro t ht
    exact ht
  regular_isOpen := isOpen_Iio
  regular_mem_nhds := by
    intro t ht
    exact Iio_mem_nhds ht

@[expose] def univ (t₀ : Real) : RealTimeInterval where
  carrier := Set.univ
  regular := Set.univ
  initial := t₀
  initial_mem := trivial
  regular_subset := by
    intro t ht
    exact ht
  regular_isOpen := isOpen_univ
  regular_mem_nhds := by
    intro t ht
    simp

end RealTimeInterval


namespace RealTimeInterval

@[simp] theorem initialTime_val (D : RealTimeInterval) :
    (D.initialTime : Real) = D.initial := by
  rfl

@[simp] theorem regularToFlow_val {D : RealTimeInterval} (t : D.RegularTime) :
    (D.regularToFlow t : Real) = (t : Real) := by
  rfl

@[simp] theorem mapAffine_carrier (D : RealTimeInterval) (a b : Real) (hb : 0 < b) :
    (D.mapAffine a b hb).carrier = (fun s : Real => a + s / b) '' D.carrier := by
  rfl

@[simp] theorem mapAffine_regular (D : RealTimeInterval) (a b : Real) (hb : 0 < b) :
    (D.mapAffine a b hb).regular = (fun s : Real => a + s / b) '' D.regular := by
  rfl

@[simp] theorem mapAffine_initial (D : RealTimeInterval) (a b : Real) (hb : 0 < b) :
    (D.mapAffine a b hb).initial = a + D.initial / b := by
  rfl

@[simp] theorem timeShift_carrier (D : RealTimeInterval) (τ : Real) :
    (D.timeShift τ).carrier = {s : Real | s + τ ∈ D.carrier} := by
  rfl

@[simp] theorem timeShift_regular (D : RealTimeInterval) (τ : Real) :
    (D.timeShift τ).regular = {s : Real | s + τ ∈ D.regular} := by
  rfl

@[simp] theorem timeShift_initial (D : RealTimeInterval) (τ : Real) :
    (D.timeShift τ).initial = D.initial - τ := by
  rfl

theorem ext {D D' : RealTimeInterval}
    (hcarrier : D.carrier = D'.carrier)
    (hregular : D.regular = D'.regular)
    (hinitial : D.initial = D'.initial) :
    D = D' := by
  cases D with
  | mk c r i hi hs ho hn =>
      cases D' with
      | mk c' r' i' hi' hs' ho' hn' =>
          subst hcarrier
          subst hregular
          subst hinitial
          rfl

theorem mapAffine_closedOpen {a b c d : Real} (hcd : c < d) (hb : 0 < b) :
    (closedOpen c d hcd).mapAffine a b hb =
      closedOpen (a + c / b) (a + d / b)
        (by linarith [div_lt_div_of_pos_right hcd hb]) := by
  apply ext
  · rw [mapAffine_carrier, closedOpen, closedOpen]
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨by linarith [div_le_div_of_nonneg_right hs.1 hb.le],
        by linarith [div_lt_div_of_pos_right hs.2 hb]⟩
    · intro ht
      refine ⟨b * (t - a), ⟨?_, ?_⟩, ?_⟩
      · have h := mul_le_mul_of_nonneg_left ht.1 hb.le
        field_simp [ne_of_gt hb] at h
        linarith
      · have h := mul_lt_mul_of_pos_left ht.2 hb
        field_simp [ne_of_gt hb] at h
        linarith
      · field_simp [ne_of_gt hb]
        ring
  · rw [mapAffine_regular, closedOpen, closedOpen]
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨by linarith [div_lt_div_of_pos_right hs.1 hb],
        by linarith [div_lt_div_of_pos_right hs.2 hb]⟩
    · intro ht
      refine ⟨b * (t - a), ⟨?_, ?_⟩, ?_⟩
      · have h := mul_lt_mul_of_pos_left ht.1 hb
        field_simp [ne_of_gt hb] at h
        linarith
      · have h := mul_lt_mul_of_pos_left ht.2 hb
        field_simp [ne_of_gt hb] at h
        linarith
      · field_simp [ne_of_gt hb]
        ring
  · rfl

theorem mapAffine_one_eq_timeShift (D : RealTimeInterval) (a : Real) :
    D.mapAffine a 1 zero_lt_one = D.timeShift (-a) := by
  apply ext
  · rw [mapAffine_carrier, timeShift_carrier]
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      simpa using hs
    · intro ht
      refine ⟨t - a, ?_, by ring⟩
      simpa [sub_eq_add_neg] using ht
  · rw [mapAffine_regular, timeShift_regular]
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      simpa using hs
    · intro ht
      refine ⟨t - a, ?_, by ring⟩
      simpa [sub_eq_add_neg] using ht
  · simp only [mapAffine_initial, timeShift_initial]
    ring

theorem timeShift_closedOpen_carrier
    {a b : Real} (hab : a < b) :
    ((closedOpen a b hab).timeShift a).carrier = Set.Ico 0 (b - a) := by
  ext s
  constructor
  · intro hs
    rcases hs with ⟨hleft, hright⟩
    exact ⟨by linarith, by linarith⟩
  · intro hs
    rcases hs with ⟨hleft, hright⟩
    exact ⟨by linarith, by linarith⟩

theorem timeShift_closedOpen_regular
    {a b : Real} (hab : a < b) :
    ((closedOpen a b hab).timeShift a).regular = Set.Ioo 0 (b - a) := by
  ext s
  constructor
  · intro hs
    rcases hs with ⟨hleft, hright⟩
    exact ⟨by linarith, by linarith⟩
  · intro hs
    rcases hs with ⟨hleft, hright⟩
    exact ⟨by linarith, by linarith⟩

@[simp] theorem ancient_carrier (T : Real) :
    (ancient T).carrier = Set.Iio T := by
  ext t
  simp [ancient, ofEndpoints, TimeEndpoint.lowerMem, TimeEndpoint.upperMem]

@[simp] theorem ancient_regular (T : Real) :
    (ancient T).regular = Set.Iio T := by
  ext t
  simp [ancient, ofEndpoints, TimeEndpoint.lowerLt, TimeEndpoint.upperLt]

@[simp] theorem ancient_initial (T : Real) :
    (ancient T).initial = T - 1 := by
  rfl

end RealTimeInterval

end DifferentialGeometry.Analysis.TimeInterval

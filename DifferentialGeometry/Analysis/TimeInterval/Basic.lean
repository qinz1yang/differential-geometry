module

public import DifferentialGeometry.Analysis.TimeInterval.Defs
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

public section

open Filter Set
open scoped Topology Interval

namespace DifferentialGeometry.Geometry.Curvature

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

end DifferentialGeometry.Geometry.Curvature

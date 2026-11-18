module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Order.Real

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology Interval

namespace DifferentialGeometry.Geometry.Curvature

inductive TimeEndpoint where
  | negInf
  | finite (t : Real)
  | posInf

namespace TimeEndpoint

def lowerLt (a : TimeEndpoint) (t : Real) : Prop :=
  match a with
  | negInf => True
  | finite s => s < t
  | posInf => False

def lowerLe (a : TimeEndpoint) (t : Real) : Prop :=
  match a with
  | negInf => True
  | finite s => s <= t
  | posInf => False

def upperLt (t : Real) (b : TimeEndpoint) : Prop :=
  match b with
  | negInf => False
  | finite s => t < s
  | posInf => True

def upperLe (t : Real) (b : TimeEndpoint) : Prop :=
  match b with
  | negInf => False
  | finite s => t <= s
  | posInf => True

def lowerMem (closed : Bool) (a : TimeEndpoint) (t : Real) : Prop :=
  match closed, a with
  | _, negInf => True
  | true, finite s => s <= t
  | false, finite s => s < t
  | _, posInf => False

def upperMem (closed : Bool) (t : Real) (b : TimeEndpoint) : Prop :=
  match closed, b with
  | _, negInf => False
  | true, finite s => t <= s
  | false, finite s => t < s
  | _, posInf => True

theorem lowerLt_to_mem (closed : Bool) {a : TimeEndpoint} {t : Real}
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

theorem upperLt_to_mem (closed : Bool) {b : TimeEndpoint} {t : Real}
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

theorem endpointCarrier_mem_nhds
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

def initialTime (D : RealTimeInterval) : D.FlowTime :=
  ⟨D.initial, D.initial_mem⟩

def regularToFlow {D : RealTimeInterval} (t : D.RegularTime) : D.FlowTime :=
  ⟨t.1, D.regular_subset t.2⟩

@[simp] theorem initialTime_val (D : RealTimeInterval) :
    (D.initialTime : Real) = D.initial := by
  rfl

@[simp] theorem regularToFlow_val {D : RealTimeInterval} (t : D.RegularTime) :
    (D.regularToFlow t : Real) = (t : Real) := by
  rfl

theorem exists_Icc_regular (D : RealTimeInterval) {t : Real}
    (ht : t ∈ D.regular) :
    ∃ a b : Real, t ∈ Set.Ioo a b ∧ Set.Icc a b ⊆ D.regular := by
  obtain ⟨a, b, _htIcc, hIcc, hsub⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (D.regular_isOpen.mem_nhds ht)
  exact ⟨a, b, Icc_mem_nhds_iff.mp hIcc, hsub⟩

theorem exists_Icc_regular_enlargement (D : RealTimeInterval) {lo t : Real}
    (hlo : lo < t) (hsub : Set.Icc lo t ⊆ D.regular) :
    ∃ a c b : Real, a < c ∧ c < lo ∧ t < b ∧
      Set.Icc a b ⊆ D.carrier ∧ Set.Ioo a b ⊆ D.regular := by
  have hlo_reg : lo ∈ D.regular := hsub ⟨le_rfl, hlo.le⟩
  have ht_reg : t ∈ D.regular := hsub ⟨hlo.le, le_rfl⟩
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (D.regular_isOpen.mem_nhds hlo_reg)
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.mp (D.regular_isOpen.mem_nhds ht_reg)
  let a := lo - δ / 2
  let b := t + η / 2
  let c := (a + lo) / 2
  have ha_lt_lo : a < lo := by dsimp only [a]; linarith
  have ht_lt_b : t < b := by dsimp only [b]; linarith
  have ha_ball : a ∈ Metric.ball lo δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    have hdist : a - lo = -(δ / 2) := by dsimp only [a]; ring
    rw [hdist, abs_neg, abs_of_pos (by linarith : (0 : Real) < δ / 2)]
    linarith
  have hb_ball : b ∈ Metric.ball t η := by
    rw [Metric.mem_ball, Real.dist_eq]
    have hdist : b - t = η / 2 := by dsimp only [b]; ring
    rw [hdist, abs_of_pos (by linarith : (0 : Real) < η / 2)]
    linarith
  have ha_reg : a ∈ D.regular := hδsub ha_ball
  have hb_reg : b ∈ D.regular := hηsub hb_ball
  have hregular : Set.Ioo a b ⊆ D.regular := by
    intro u hu
    by_cases hul : u < lo
    · apply hδsub
      rw [Metric.mem_ball, Real.dist_eq]
      have hdist : u - lo < 0 := by linarith
      rw [abs_of_neg hdist]
      have ha_eq : a = lo - δ / 2 := rfl
      linarith only [hu.1, ha_eq, hδ, hdist]
    · have hlu : lo ≤ u := le_of_not_gt hul
      by_cases hut : u ≤ t
      · exact hsub ⟨hlu, hut⟩
      · have htu : t < u := lt_of_not_ge hut
        apply hηsub
        rw [Metric.mem_ball, Real.dist_eq]
        rw [abs_of_pos (by linarith : (0 : Real) < u - t)]
        have hb_eq : b = t + η / 2 := rfl
        linarith only [hu.2, hb_eq, hη]
  refine ⟨a, c, b, ?_, ?_, ht_lt_b, ?_, hregular⟩
  · dsimp only [c]
    linarith
  · dsimp only [c]
    linarith
  · intro u hu
    by_cases hua : u = a
    · subst u
      exact D.regular_subset ha_reg
    · by_cases hub : u = b
      · subst u
        exact D.regular_subset hb_reg
      · exact D.regular_subset (hregular ⟨lt_of_le_of_ne hu.1 (Ne.symm hua),
          lt_of_le_of_ne hu.2 hub⟩)

theorem neg_mem_carrier_of_mem_of_add_pos
    {D : RealTimeInterval} (hcar : D.carrier = Iic 0) {b tau : ℝ}
    (hbmem : b ∈ D.carrier) (hsigma : 0 < tau + b) : -tau ∈ D.carrier := by
  have hb : b ≤ 0 := by simpa only [hcar, mem_Iic] using hbmem
  rw [hcar]
  change -tau ≤ 0
  linarith

def timeShift (D : RealTimeInterval) (τ : Real) : RealTimeInterval where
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

noncomputable def mapAffine (D : RealTimeInterval) (a b : Real) (hb : 0 < b) :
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

def ofEndpoints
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

def closed (a b : Real) (hab : a ≤ b) : RealTimeInterval where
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

def closedOpen (a b : Real) (hab : a < b) : RealTimeInterval where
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

def openInterval (a b t₀ : Real) (ht₀ : t₀ ∈ Set.Ioo a b) : RealTimeInterval where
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

def ancient (T : Real) : RealTimeInterval :=
  ofEndpoints TimeEndpoint.negInf (TimeEndpoint.finite T) false false (T - 1) (by
    simp [TimeEndpoint.lowerMem, TimeEndpoint.upperMem])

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

noncomputable def openWindowLeft (a t₀ : Real) (n : Nat) : Real :=
  a + (t₀ - a) / ((n : Real) + 2)

noncomputable def openWindowRight (b t₀ : Real) (n : Nat) : Real :=
  b - (b - t₀) / ((n : Real) + 2)

def openWindow (a b t₀ : Real) (n : Nat) : Set Real :=
  Set.Icc (openWindowLeft a t₀ n) (openWindowRight b t₀ n)

theorem openWindow_subset {a b t₀ : Real} (ht₀ : t₀ ∈ Set.Ioo a b) (n : Nat) :
    openWindow a b t₀ n ⊆ Set.Ioo a b := by
  intro t ht
  have hden : (0 : Real) < (n : Real) + 2 := by positivity
  have hleft : a < openWindowLeft a t₀ n := by
    have hfrac : 0 < (t₀ - a) / ((n : Real) + 2) :=
      div_pos (sub_pos.mpr ht₀.1) hden
    simp only [openWindowLeft]
    linarith
  have hright : openWindowRight b t₀ n < b := by
    have hfrac : 0 < (b - t₀) / ((n : Real) + 2) :=
      div_pos (sub_pos.mpr ht₀.2) hden
    simp only [openWindowRight]
    linarith
  exact ⟨hleft.trans_le ht.1, ht.2.trans_lt hright⟩

theorem initial_mem_window {a b t₀ : Real} (ht₀ : t₀ ∈ Set.Ioo a b) (n : Nat) :
    t₀ ∈ openWindow a b t₀ n := by
  have hden : (0 : Real) < (n : Real) + 2 := by positivity
  have hden_ge : (1 : Real) ≤ (n : Real) + 2 := by
    have hn : (0 : Real) ≤ (n : Real) := Nat.cast_nonneg n
    linarith
  have hleft : openWindowLeft a t₀ n ≤ t₀ := by
    have hfrac : (t₀ - a) / ((n : Real) + 2) ≤ t₀ - a := by
      rw [div_le_iff₀ hden]
      calc
        t₀ - a = (t₀ - a) * 1 := (mul_one _).symm
        _ ≤ (t₀ - a) * ((n : Real) + 2) :=
          mul_le_mul_of_nonneg_left hden_ge (sub_nonneg.mpr ht₀.1.le)
    simp only [openWindowLeft]
    linarith
  have hright : t₀ ≤ openWindowRight b t₀ n := by
    have hfrac : (b - t₀) / ((n : Real) + 2) ≤ b - t₀ := by
      rw [div_le_iff₀ hden]
      calc
        b - t₀ = (b - t₀) * 1 := (mul_one _).symm
        _ ≤ (b - t₀) * ((n : Real) + 2) :=
          mul_le_mul_of_nonneg_left hden_ge (sub_nonneg.mpr ht₀.2.le)
    simp only [openWindowRight]
    linarith
  exact ⟨hleft, hright⟩

theorem openWindow_mono {a b t₀ : Real} (ht₀ : t₀ ∈ Set.Ioo a b)
    {n m : Nat} (hnm : n ≤ m) :
    openWindow a b t₀ n ⊆ openWindow a b t₀ m := by
  intro t ht
  have hnpos : (0 : Real) < (n : Real) + 2 := by positivity
  have hden : (n : Real) + 2 ≤ (m : Real) + 2 := by
    have hcast : (n : Real) ≤ (m : Real) := Nat.cast_le.mpr hnm
    linarith
  have hleft : openWindowLeft a t₀ m ≤ openWindowLeft a t₀ n := by
    have hfrac : (t₀ - a) / ((m : Real) + 2) ≤
        (t₀ - a) / ((n : Real) + 2) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr ht₀.1.le) hnpos hden
    simp only [openWindowLeft]
    linarith
  have hright : openWindowRight b t₀ n ≤ openWindowRight b t₀ m := by
    have hfrac : (b - t₀) / ((m : Real) + 2) ≤
        (b - t₀) / ((n : Real) + 2) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr ht₀.2.le) hnpos hden
    simp only [openWindowRight]
    linarith
  exact ⟨hleft.trans ht.1, ht.2.trans hright⟩

theorem mem_openWindow {a b t₀ t : Real} (ht : t ∈ Set.Ioo a b) :
    ∃ n : Nat, t ∈ openWindow a b t₀ n := by
  have hta : 0 < t - a := sub_pos.mpr ht.1
  have htb : 0 < b - t := sub_pos.mpr ht.2
  obtain ⟨n, hn⟩ :=
    exists_nat_gt (max ((t₀ - a) / (t - a)) ((b - t₀) / (b - t)))
  have hnleft : (t₀ - a) / (t - a) < (n : Real) :=
    (le_max_left _ _).trans_lt hn
  have hnright : (b - t₀) / (b - t) < (n : Real) :=
    (le_max_right _ _).trans_lt hn
  refine ⟨n, ?_, ?_⟩
  · have hden : (0 : Real) < (n : Real) + 2 := by positivity
    have hkey : (t₀ - a) / ((n : Real) + 2) < t - a := by
      rw [div_lt_iff₀ hden]
      have heq : t₀ - a = (t₀ - a) / (t - a) * (t - a) := by
        field_simp
      rw [heq, mul_comm (t - a) ((n : Real) + 2)]
      calc
        (t₀ - a) / (t - a) * (t - a) < (n : Real) * (t - a) :=
          mul_lt_mul_of_pos_right hnleft hta
        _ ≤ ((n : Real) + 2) * (t - a) :=
          mul_le_mul_of_nonneg_right (by linarith) hta.le
    simp only [openWindowLeft]
    linarith
  · have hden : (0 : Real) < (n : Real) + 2 := by positivity
    have hkey : (b - t₀) / ((n : Real) + 2) < b - t := by
      rw [div_lt_iff₀ hden]
      have heq : b - t₀ = (b - t₀) / (b - t) * (b - t) := by
        field_simp
      rw [heq, mul_comm (b - t) ((n : Real) + 2)]
      calc
        (b - t₀) / (b - t) * (b - t) < (n : Real) * (b - t) :=
          mul_lt_mul_of_pos_right hnright htb
        _ ≤ ((n : Real) + 2) * (b - t) :=
          mul_le_mul_of_nonneg_right (by linarith) htb.le
    simp only [openWindowRight]
    linarith

theorem iUnion_openWindow {a b t₀ : Real} (ht₀ : t₀ ∈ Set.Ioo a b) :
    (⋃ n : Nat, openWindow a b t₀ n) = Set.Ioo a b := by
  apply Set.Subset.antisymm
  · intro t ht
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ht
    exact openWindow_subset ht₀ n hn
  · intro t ht
    obtain ⟨n, hn⟩ := mem_openWindow ht
    exact Set.mem_iUnion.mpr ⟨n, hn⟩

theorem exists_window_superset {a b t₀ c d : Real}
    (ht₀ : t₀ ∈ Set.Ioo a b) (hcd : Set.Icc c d ⊆ Set.Ioo a b) :
    ∃ n : Nat, Set.Icc c d ⊆ openWindow a b t₀ n := by
  by_cases hle : c ≤ d
  · have hc : c ∈ Set.Ioo a b := hcd ⟨le_rfl, hle⟩
    have hd : d ∈ Set.Ioo a b := hcd ⟨hle, le_rfl⟩
    obtain ⟨nc, hnc⟩ := mem_openWindow (t₀ := t₀) hc
    obtain ⟨nd, hnd⟩ := mem_openWindow (t₀ := t₀) hd
    refine ⟨max nc nd, ?_⟩
    have hnc' : c ∈ openWindow a b t₀ (max nc nd) :=
      openWindow_mono ht₀ (Nat.le_max_left nc nd) hnc
    have hnd' : d ∈ openWindow a b t₀ (max nc nd) :=
      openWindow_mono ht₀ (Nat.le_max_right nc nd) hnd
    intro t ht
    exact ⟨hnc'.1.trans ht.1, ht.2.trans hnd'.2⟩
  · refine ⟨0, ?_⟩
    intro t ht
    exact (hle (ht.1.trans ht.2)).elim

theorem exists_window_nhds {a b t₀ t : Real}
    (ht₀ : t₀ ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b) :
    ∃ n : Nat, openWindow a b t₀ n ∈ 𝓝 t := by
  obtain ⟨c, d, _htIcc, hmem, hsub⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2)
  obtain ⟨n, hn⟩ := exists_window_superset ht₀ hsub
  exact ⟨n, Filter.mem_of_superset hmem hn⟩

def openClosed (a b t₀ : Real) (ht₀ : t₀ ∈ Set.Ioc a b) : RealTimeInterval where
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

def closedInfinite (a : Real) : RealTimeInterval where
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

def openInfinite (a t₀ : Real) (ht₀ : a < t₀) : RealTimeInterval where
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

def infiniteClosed (b t₀ : Real) (ht₀ : t₀ ≤ b) : RealTimeInterval where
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

def infiniteOpen (b t₀ : Real) (ht₀ : t₀ < b) : RealTimeInterval where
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

def univ (t₀ : Real) : RealTimeInterval where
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

theorem icc_subset_carrier_closedOpen {a b : Real} (hb : (0 : Real) < b) (hab : a < b) :
    Set.Icc (0 : Real) a ⊆ (closedOpen 0 b hb).carrier :=
  fun _ hs => ⟨hs.1, lt_of_le_of_lt hs.2 hab⟩

theorem mem_regular_of_mem_Ico {T t s r : ℝ} (hT : 0 < T) (hs : 0 < s) (hr : r ∈ Ico s t)
    (ht : t < T) : r ∈ (closedOpen 0 T hT).regular :=
  (⟨hs.trans_le hr.1, hr.2.trans ht⟩ : r ∈ Ioo 0 T)

theorem exists_interval_Iic_subset_regular :
    ∃ D' : RealTimeInterval, Set.Iic (0 : Real) ⊆ D'.regular :=
  ⟨infiniteOpen 1 0 one_pos, fun t ht => by
    change t < 1
    exact lt_of_le_of_lt ht one_pos⟩

theorem infiniteOpen_terminal_slab_regular (b : ℝ) (hb : 0 < b) :
    (0 : ℝ) ∈ (infiniteOpen b 0 hb).regular ∧
      ∀ {tau₂ : ℝ}, 0 < tau₂ →
        Set.Ico ((0 : ℝ) - tau₂) 0 ⊆ (infiniteOpen b 0 hb).regular := by
  refine ⟨hb, ?_⟩
  intro tau₂ htau₂ t ht
  exact ht.2.trans hb

theorem terminalTime_not_mem_regular
    (D : RealTimeInterval)
    (hcarrier : D.carrier = Set.Iic 0) :
    (0 : ℝ) ∉ D.regular := by
  intro h0
  obtain ⟨eps, heps, hball⟩ := Metric.mem_nhds_iff.mp (D.regular_isOpen.mem_nhds h0)
  have hpos : (0 : ℝ) < eps / 2 := by linarith
  have hdist : dist (eps / 2) (0 : ℝ) < eps := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
    linarith
  have hreg : eps / 2 ∈ D.regular := hball hdist
  have hmem : eps / 2 ∈ D.carrier := D.regular_subset hreg
  rw [hcarrier] at hmem
  exact absurd (Set.mem_Iic.mp hmem) (not_le.mpr hpos)

theorem ancientTimeInterval_slab_not_regular_of_carrier
    (D : RealTimeInterval) {tau : ℝ}
    (hcarrier : D.carrier = Set.Iic 0) (htau : 0 < tau) :
    ¬ (Set.Icc (0 - tau) 0 ⊆ D.regular) := by
  intro hslab
  exact terminalTime_not_mem_regular D hcarrier (hslab ⟨by linarith, le_rfl⟩)

theorem carrier_subset_iInter_arcHorizon_subset_arcHorizon {T : Nat → Real}
    {D : RealTimeInterval} (h : D.carrier ⊆ ⋂ m : Nat, Set.Icc (-(T m)) 0) (n : Nat) :
    D.carrier ⊆ Set.Icc (-(T n)) 0 :=
  h.trans (Set.iInter_subset _ n)

theorem iInter_arcHorizon_of_const (c : Real) :
    (⋂ _n : Nat, Set.Icc (-c) 0) = Set.Icc (-c) 0 := by
  ext t
  simp

theorem exists_nondegenerate_carrier_subset_iInter_arcHorizon_of_const (c : Real) (hc : 0 < c) :
    ∃ D : RealTimeInterval, D.regular.Nonempty ∧
      D.carrier ⊆ ⋂ _n : Nat, Set.Icc (-c) 0 :=
  ⟨closed (-c) 0 (by linarith),
    ⟨-c / 2, by
      simp only [closed]
      exact ⟨by linarith, by linarith⟩⟩,
    by
      simp only [iInter_arcHorizon_of_const, closed]
      rfl⟩

theorem ne_openInterval_of_carrier_subset_Iic {D : RealTimeInterval}
    (hD : D.carrier ⊆ Set.Iic 0) {α b : Real} (h0 : (0 : Real) ∈ Set.Ioo α b) :
    D ≠ openInterval α b 0 h0 := by
  intro h
  have hb : 0 < b := h0.2
  have hmem : b / 2 ∈ (openInterval α b 0 h0).carrier :=
    ⟨by linarith [h0.1], by linarith⟩
  have hmemD : b / 2 ∈ D.carrier := by
    rw [← h] at hmem
    exact hmem
  exact (not_le.mpr (by linarith : (0 : ℝ) < b / 2)) (hD hmemD)

theorem not_Icc_subset_carrier_of_carrier_subset_iInter_arcHorizon {T : Nat → Real}
    {D : RealTimeInterval} (h : D.carrier ⊆ ⋂ m : Nat, Set.Icc (-(T m)) 0) {A : Real}
    (hApos : 0 < A) (hA : T 0 < A) : ¬ (Set.Icc (-A) 0 ⊆ D.carrier) := by
  intro hsub
  have h0 : Set.Icc (-A) 0 ⊆ Set.Icc (-(T 0)) 0 :=
    hsub.trans (carrier_subset_iInter_arcHorizon_subset_arcHorizon h 0)
  have hmem : (-A) ∈ Set.Icc (-A) 0 := ⟨le_rfl, by linarith⟩
  have := (h0 hmem).1
  linarith

theorem closedOpen_carrier_inter_Iic_leftEndpoint {T : ℝ} (hT : 0 < T) :
    (closedOpen 0 T hT).carrier ∩ Set.Iic 0 = {0} := by
  ext s
  simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hcar, hle⟩
    exact le_antisymm hle hcar.1
  · rintro rfl
    exact ⟨⟨le_rfl, hT⟩, le_rfl⟩

theorem closedOpen_carrier_inter_Iic_ssubset {T t : ℝ} (hT : 0 < T)
    (ht : t ∈ Set.Ioo 0 T) :
    (closedOpen 0 T hT).carrier ∩ Set.Iic t ⊂
      (closedOpen 0 T hT).carrier := by
  refine ⟨Set.inter_subset_left, fun hsub => ?_⟩
  have hmid : (t + T) / 2 ∈ (closedOpen 0 T hT).carrier :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hgt : t < (t + T) / 2 := by linarith [ht.2]
  exact absurd (Set.mem_of_mem_inter_right (hsub hmid)) (not_le.mpr hgt)


theorem exists_regular_window_containing_zero :
    ∃ (D : RealTimeInterval) (a b : ℝ), Set.Ioo a b ⊆ D.regular ∧ (0 : ℝ) ∈ Set.Ioo a b := by
  refine ⟨{ carrier := Set.univ
            regular := Set.univ
            initial := 0
            initial_mem := trivial
            regular_subset := fun _ _ => trivial
            regular_isOpen := isOpen_univ
            regular_mem_nhds := fun {_} _ => Filter.univ_mem },
    -1, 1, fun _ _ => trivial, ⟨by norm_num, by norm_num⟩⟩

theorem eventually_sub_sq_mem_regular_nhds (D : RealTimeInterval) (T a b : Real)
    (hreg : ∀ s ∈ uIcc a b, T - s ^ 2 ∈ D.regular) :
    ∀ᶠ R in nhds T, ∀ s ∈ uIcc a b, R - s ^ 2 ∈ D.regular := by
  let J₀ : Set Real := (fun s : Real ↦ T - s ^ 2) '' uIcc a b
  have hJ₀c : IsCompact J₀ :=
    isCompact_uIcc.image_of_continuousOn
      (continuous_const.sub (continuous_id.pow 2)).continuousOn
  have hJ₀regularity : J₀ ⊆ D.regular := by
    rintro _ ⟨s, hs, rfl⟩
    exact hreg s hs
  obtain ⟨delta, hdelta, hthick⟩ :=
    hJ₀c.exists_thickening_subset_open D.regular_isOpen hJ₀regularity
  filter_upwards [Metric.ball_mem_nhds T hdelta] with R hR s hs
  apply hthick
  apply Metric.mem_thickening_iff.mpr
  refine ⟨T - s ^ 2, ⟨s, hs, rfl⟩, ?_⟩
  rw [Metric.mem_ball] at hR
  simpa only [dist_sub_right] using hR
end RealTimeInterval


private theorem not_uniqueDiffWithinAt_singleton_zero :
    ¬ UniqueDiffWithinAt ℝ ({0} : Set ℝ) 0 := by
  intro h
  have hcone : ∀ y ∈ tangentConeAt ℝ ({0} : Set ℝ) 0, y = 0 := by
    intro y hy
    obtain ⟨α, l, hl, c, d, hd0, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hy
    have hzero : ∀ᶠ n in l, d n = 0 := by
      filter_upwards [hds] with n hn
      simpa using hn
    have hlim : Tendsto (fun n => c n • d n) l (𝓝 0) := by
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [hzero] with n hn
      simp [hn]
    exact tendsto_nhds_unique hcd hlim
  have hspan : (Submodule.span ℝ (tangentConeAt ℝ ({0} : Set ℝ) 0) : Set ℝ) ⊆ {0} := by
    intro y hy
    exact Submodule.span_induction (p := fun z _ => z = 0)
      (fun z hz => hcone z hz) rfl
      (fun a b _ _ ha hb => by rw [ha, hb, add_zero])
      (fun a b _ hb => by rw [hb, smul_zero]) hy
  have hd : Dense ({0} : Set ℝ) := h.dense_tangentConeAt.mono hspan
  have huniv : (Set.univ : Set ℝ) = {0} := by rw [← hd.closure_eq, closure_singleton]
  have h10 : (1 : ℝ) = 0 := by
    simpa using congrArg (fun s : Set ℝ => (1 : ℝ) ∈ s) huniv
  norm_num at h10

theorem derivWithin_closedOpen_inter_Iic_leftEndpoint (f : ℝ → ℝ) {T : ℝ} (hT : 0 < T) :
    derivWithin f ((RealTimeInterval.closedOpen 0 T hT).carrier ∩ Set.Iic 0) 0 = 0 := by
  rw [RealTimeInterval.closedOpen_carrier_inter_Iic_leftEndpoint hT]
  exact derivWithin_zero_of_not_uniqueDiffWithinAt not_uniqueDiffWithinAt_singleton_zero
end DifferentialGeometry.Geometry.Curvature

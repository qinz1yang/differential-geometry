/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import DifferentialGeometry.Topology.MetricSpace.RadialBandPush

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def radialProfile (a b p q r : ℝ) : ℝ :=
  r + (q - p) * DifferentialGeometry.Topology.radialTent a b p r

variable {a b p q r : ℝ}

theorem radialTent_nonneg : 0 ≤ DifferentialGeometry.Topology.radialTent a b p r :=
  DifferentialGeometry.Topology.radialTent_nonneg

theorem radialTent_of_le (hap : a < p) (hr : r ≤ a) : DifferentialGeometry.Topology.radialTent a b p r = 0 :=
  DifferentialGeometry.Topology.radialTent_of_le hap hr

theorem radialTent_of_ge (hpb : p < b) (hr : b ≤ r) : DifferentialGeometry.Topology.radialTent a b p r = 0 :=
  DifferentialGeometry.Topology.radialTent_of_ge hpb hr

theorem radialProfile_of_le (hap : a < p) (hr : r ≤ a) : radialProfile a b p q r = r :=
  DifferentialGeometry.Topology.radialBandProfile_of_le hap hr

theorem radialProfile_of_ge (hpb : p < b) (hr : b ≤ r) : radialProfile a b p q r = r :=
  DifferentialGeometry.Topology.radialBandProfile_of_ge hpb hr

theorem radialProfile_of_le_of_le_left (hap : a < p) (hpb : p < b) (har : a ≤ r)
    (hrp : r ≤ p) : radialProfile a b p q r = a + (r - a) * (q - a) / (p - a) :=
  DifferentialGeometry.Topology.radialBandProfile_of_le_of_le_left hap hpb har hrp

theorem radialProfile_of_le_of_le_right (hap : a < p) (hpb : p < b) (hpr : p ≤ r)
    (hrb : r ≤ b) : radialProfile a b p q r = b - (b - r) * (b - q) / (b - p) :=
  DifferentialGeometry.Topology.radialBandProfile_of_le_of_le_right hap hpb hpr hrb

theorem radialProfile_radialProfile (hap : a < p) (hpb : p < b) (haq : a < q) (hqb : q < b) :
    radialProfile a b q p (radialProfile a b p q r) = r :=
  DifferentialGeometry.Topology.radialBandProfile_radialBandProfile hap hpb haq hqb

theorem lt_radialProfile (hap : a < p) (hpb : p < b) (haq : a < q) (hqb : q < b) (har : a < r) :
    a < radialProfile a b p q r :=
  DifferentialGeometry.Topology.lt_radialBandProfile hap hpb haq hqb har

theorem radialProfile_le (hap : a < p) (hpb : p < b) (haq : a < q) (hrp : r ≤ p) :
    radialProfile a b p q r ≤ q :=
  DifferentialGeometry.Topology.radialBandProfile_le hap hpb haq hrp

theorem radialProfile_le_self (hqp : q ≤ p) : radialProfile a b p q r ≤ r :=
  DifferentialGeometry.Topology.radialBandProfile_le_self hqp

theorem radialBandDirection_of_lt {x : E} (hx : a < ‖x‖) :
    DifferentialGeometry.Topology.radialBandDirection a x = ‖x‖⁻¹ • x :=
  DifferentialGeometry.Topology.radialBandDirection_of_lt hx

theorem continuous_radialBandDirection (ha : 0 < a) :
    Continuous (DifferentialGeometry.Topology.radialBandDirection (E := E) a) :=
  DifferentialGeometry.Topology.continuous_radialBandDirection ha

theorem radialBandPush_of_norm_le {P Q : E → ℝ} (hP : ∀ u, a < P u) {x : E} (hx : ‖x‖ ≤ a) :
    DifferentialGeometry.Topology.radialBandPush a b P Q x = x :=
  DifferentialGeometry.Topology.radialBandPush_of_norm_le hP hx

theorem radialBandPush_of_le_norm {P Q : E → ℝ} (hP : ∀ u, P u < b) {x : E} (hx : b ≤ ‖x‖) :
    DifferentialGeometry.Topology.radialBandPush a b P Q x = x :=
  DifferentialGeometry.Topology.radialBandPush_of_le_norm hP hx

theorem radialBandPush_of_eq {P Q : E → ℝ} {x : E}
    (h : P (DifferentialGeometry.Topology.radialBandDirection a x) = Q (DifferentialGeometry.Topology.radialBandDirection a x)) :
    DifferentialGeometry.Topology.radialBandPush a b P Q x = x :=
  DifferentialGeometry.Topology.radialBandPush_of_eq h

theorem radialBandPush_of_lt {P Q : E → ℝ} {x : E} (hx : a < ‖x‖) (hx0 : ‖x‖ ≠ 0) :
    DifferentialGeometry.Topology.radialBandPush a b P Q x = (radialProfile a b (P (DifferentialGeometry.Topology.radialBandDirection a x))
      (Q (DifferentialGeometry.Topology.radialBandDirection a x)) ‖x‖ / ‖x‖) • x :=
  DifferentialGeometry.Topology.radialBandPush_of_lt hx hx0

theorem norm_radialBandPush {P Q : E → ℝ} (ha : 0 < a) (hP : ∀ u, a < P u ∧ P u < b)
    (hQ : ∀ u, a < Q u ∧ Q u < b) {x : E} (hx : a < ‖x‖) :
    ‖DifferentialGeometry.Topology.radialBandPush a b P Q x‖ =
      radialProfile a b (P (DifferentialGeometry.Topology.radialBandDirection a x)) (Q (DifferentialGeometry.Topology.radialBandDirection a x)) ‖x‖ :=
  DifferentialGeometry.Topology.norm_radialBandPush ha hP hQ hx

theorem radialBandDirection_radialBandPush {P Q : E → ℝ} (ha : 0 < a)
    (hP : ∀ u, a < P u ∧ P u < b) (hQ : ∀ u, a < Q u ∧ Q u < b) (x : E) :
    DifferentialGeometry.Topology.radialBandDirection a (DifferentialGeometry.Topology.radialBandPush a b P Q x) = DifferentialGeometry.Topology.radialBandDirection a x :=
  DifferentialGeometry.Topology.radialBandDirection_radialBandPush ha hP hQ x

theorem radialBandPush_radialBandPush {P Q : E → ℝ} (ha : 0 < a)
    (hP : ∀ u, a < P u ∧ P u < b) (hQ : ∀ u, a < Q u ∧ Q u < b) (x : E) :
    DifferentialGeometry.Topology.radialBandPush a b Q P (DifferentialGeometry.Topology.radialBandPush a b P Q x) = x :=
  DifferentialGeometry.Topology.radialBandPush_radialBandPush ha hP hQ x

theorem norm_radialBandPush_le {P Q : E → ℝ} (ha : 0 < a) (hP : ∀ u, a < P u ∧ P u < b)
    (hQ : ∀ u, a < Q u ∧ Q u < b) {x : E} (hx : ‖x‖ ≤ P (DifferentialGeometry.Topology.radialBandDirection a x)) :
    ‖DifferentialGeometry.Topology.radialBandPush a b P Q x‖ ≤ Q (DifferentialGeometry.Topology.radialBandDirection a x) :=
  DifferentialGeometry.Topology.norm_radialBandPush_le ha hP hQ hx

theorem norm_radialBandPush_le_norm {P Q : E → ℝ} (ha : 0 < a) (hP : ∀ u, a < P u ∧ P u < b)
    (hQ : ∀ u, a < Q u ∧ Q u < b) {x : E}
    (hx : Q (DifferentialGeometry.Topology.radialBandDirection a x) ≤ P (DifferentialGeometry.Topology.radialBandDirection a x)) :
    ‖DifferentialGeometry.Topology.radialBandPush a b P Q x‖ ≤ ‖x‖ :=
  DifferentialGeometry.Topology.norm_radialBandPush_le_norm ha hP hQ hx

theorem continuous_radialBandPush_family {P Q : ℝ × E → ℝ} (ha : 0 < a) (hPc : Continuous P)
    (hQc : Continuous Q) (hP : ∀ z, a < P z ∧ P z < b) :
    Continuous (fun z : ℝ × E =>
      DifferentialGeometry.Topology.radialBandPush a b (fun u => P (z.1, u)) (fun u => Q (z.1, u)) z.2) :=
  DifferentialGeometry.Topology.continuous_radialBandPush_family ha hPc hQc hP

theorem exists_radialBandPush_family {P Q : ℝ × E → ℝ} (ha : 0 < a) (hPc : Continuous P)
    (hQc : Continuous Q) (hP : ∀ z, a < P z ∧ P z < b) (hQ : ∀ z, a < Q z ∧ Q z < b) :
    ∃ σ : ℝ → E ≃ₜ E, Continuous (fun z : ℝ × E => σ z.1 z.2) ∧
      Continuous (fun z : ℝ × E => (σ z.1).symm z.2) ∧
      ∀ t x, σ t x = DifferentialGeometry.Topology.radialBandPush a b (fun u => P (t, u)) (fun u => Q (t, u)) x ∧
        (σ t).symm x = DifferentialGeometry.Topology.radialBandPush a b (fun u => Q (t, u)) (fun u => P (t, u)) x :=
  DifferentialGeometry.Topology.exists_radialBandPush_family ha hPc hQc hP hQ

end DifferentialGeometry.Topology.PiecewiseLinear

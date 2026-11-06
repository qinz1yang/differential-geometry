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

theorem radialBandPush_of_lt {P Q : E → ℝ} {x : E} (hx : a < ‖x‖) (hx0 : ‖x‖ ≠ 0) :
    DifferentialGeometry.Topology.radialBandPush a b P Q x = (radialProfile a b (P (DifferentialGeometry.Topology.radialBandDirection a x))
      (Q (DifferentialGeometry.Topology.radialBandDirection a x)) ‖x‖ / ‖x‖) • x :=
  DifferentialGeometry.Topology.radialBandPush_of_lt hx hx0

theorem norm_radialBandPush {P Q : E → ℝ} (ha : 0 < a) (hP : ∀ u, a < P u ∧ P u < b)
    (hQ : ∀ u, a < Q u ∧ Q u < b) {x : E} (hx : a < ‖x‖) :
    ‖DifferentialGeometry.Topology.radialBandPush a b P Q x‖ =
      radialProfile a b (P (DifferentialGeometry.Topology.radialBandDirection a x)) (Q (DifferentialGeometry.Topology.radialBandDirection a x)) ‖x‖ :=
  DifferentialGeometry.Topology.norm_radialBandPush ha hP hQ hx

end DifferentialGeometry.Topology.PiecewiseLinear

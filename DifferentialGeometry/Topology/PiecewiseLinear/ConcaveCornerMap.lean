/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import DifferentialGeometry.Analysis.Complex.BranchedPower

@[expose] public section

open Complex Set
open scoped Real ContDiff
open DifferentialGeometry.Analysis.Complex

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable def concaveCornerRot : ℂ := sectorPowerRot

noncomputable def concaveCornerMap (z : ℂ) : ℂ := sectorPower z

noncomputable def concaveCornerInv (w : ℂ) : ℂ := sectorPowerInv w

def concaveQuadrant : Set ℂ := sectorDomain

theorem concaveCornerRot_eq_sectorPowerRot :
    exp (-((π / 4 : ℝ) : ℂ) * I) = sectorPowerRot := rfl

theorem concaveCornerMap_eq_sectorPower (z : ℂ) :
    (concaveCornerRot * z) ^ (2 / 3 : ℂ) = sectorPower z := rfl

theorem concaveCornerInv_eq_sectorPowerInv (w : ℂ) :
    concaveCornerRot⁻¹ * w ^ (3 / 2 : ℂ) = sectorPowerInv w := rfl

theorem concaveQuadrant_eq_sectorDomain :
    ({z : ℂ | 0 ≤ z.re ∨ 0 ≤ z.im} : Set ℂ) = sectorDomain := rfl

theorem exp_log_norm_add_arg (z : ℂ) (hz : z ≠ 0) (θ : ℝ) :
    exp ((Real.log ‖z‖ : ℂ) + ((arg z + θ : ℝ) : ℂ) * I) = exp ((θ : ℂ) * I) * z :=
  DifferentialGeometry.Analysis.Complex.exp_log_norm_add_arg z hz θ

theorem arg_ge_of_mem_concaveQuadrant {z : ℂ} (hz : z ∈ concaveQuadrant) :
    -(π / 2) ≤ arg z :=
  arg_ge_of_mem_sectorDomain (by simpa [concaveQuadrant] using hz)

theorem concaveCornerRot_mul {z : ℂ} (hz : z ≠ 0) :
    concaveCornerRot * z = exp ((Real.log ‖z‖ : ℂ) + ((arg z - π / 4 : ℝ) : ℂ) * I) := by
  simpa [concaveCornerRot] using sectorPowerRot_mul hz

theorem concaveCornerMap_eq {z : ℂ} (hz : z ∈ concaveQuadrant) (hz0 : z ≠ 0) :
    concaveCornerMap z = exp (((2 / 3 * Real.log ‖z‖ : ℝ) : ℂ) +
      ((2 / 3 * (arg z - π / 4) : ℝ) : ℂ) * I) := by
  simpa [concaveCornerMap] using
    sectorPower_eq (by simpa [concaveQuadrant] using hz) hz0

theorem concaveCornerMap_zero : concaveCornerMap 0 = 0 := by
  simpa [concaveCornerMap] using sectorPower_zero

theorem concaveCornerInv_zero : concaveCornerInv 0 = 0 := by
  simpa [concaveCornerInv] using sectorPowerInv_zero

theorem abs_arg_le_of_re_nonneg {w : ℂ} (hw : 0 ≤ w.re) : |arg w| ≤ π / 2 :=
  DifferentialGeometry.Analysis.Complex.abs_arg_le_of_re_nonneg hw

theorem concaveCornerInv_eq {w : ℂ} (hw0 : w ≠ 0) :
    concaveCornerInv w = exp (((3 / 2 * Real.log ‖w‖ : ℝ) : ℂ) +
      ((3 / 2 * arg w + π / 4 : ℝ) : ℂ) * I) := by
  simpa [concaveCornerInv] using sectorPowerInv_eq hw0

theorem concaveCornerMap_re_nonneg {z : ℂ} (hz : z ∈ concaveQuadrant) :
    0 ≤ (concaveCornerMap z).re := by
  simpa [concaveCornerMap] using
    sectorPower_re_nonneg (by simpa [concaveQuadrant] using hz)

theorem concaveCornerInv_mem {w : ℂ} (hw : 0 ≤ w.re) : concaveCornerInv w ∈ concaveQuadrant := by
  simpa [concaveCornerInv, concaveQuadrant] using sectorPowerInv_mem hw

theorem concaveCornerInv_map {z : ℂ} (hz : z ∈ concaveQuadrant) :
    concaveCornerInv (concaveCornerMap z) = z := by
  simpa [concaveCornerInv, concaveCornerMap] using
    sectorPowerInv_power (by simpa [concaveQuadrant] using hz)

theorem concaveCornerMap_inv {w : ℂ} (hw : 0 ≤ w.re) :
    concaveCornerMap (concaveCornerInv w) = w := by
  simpa [concaveCornerMap, concaveCornerInv] using sectorPower_inv hw

theorem concaveCornerRot_mul_mem_slitPlane {z : ℂ} (hz : z ∈ concaveQuadrant) (hz0 : z ≠ 0) :
    concaveCornerRot * z ∈ slitPlane := by
  simpa [concaveCornerRot] using
    sectorPowerRot_mul_mem_slitPlane (by simpa [concaveQuadrant] using hz) hz0

theorem mem_slitPlane_of_re_nonneg {w : ℂ} (hw : 0 ≤ w.re) (hw0 : w ≠ 0) : w ∈ slitPlane :=
  DifferentialGeometry.Analysis.Complex.mem_slitPlane_of_re_nonneg hw hw0

theorem continuousOn_concaveCornerMap : ContinuousOn concaveCornerMap concaveQuadrant := by
  change ContinuousOn sectorPower sectorDomain
  exact continuousOn_sectorPower

theorem continuousOn_concaveCornerInv : ContinuousOn concaveCornerInv {w | 0 ≤ w.re} := by
  change ContinuousOn sectorPowerInv sectorTarget
  exact continuousOn_sectorPowerInv

theorem contDiffAt_cpow_const_of_mem_slitPlane {a c : ℂ} (ha : a ∈ slitPlane) :
    ContDiffAt ℝ ∞ (fun x : ℂ => x ^ c) a :=
  DifferentialGeometry.Analysis.Complex.contDiffAt_cpow_const_of_mem_slitPlane ha

theorem contDiffAt_concaveCornerMap {z : ℂ} (hz : z ∈ concaveQuadrant) (hz0 : z ≠ 0) :
    ContDiffAt ℝ ∞ concaveCornerMap z := by
  change ContDiffAt ℝ ∞ sectorPower z
  exact contDiffAt_sectorPower (by simpa [concaveQuadrant] using hz) hz0

theorem contDiffAt_concaveCornerInv {w : ℂ} (hw : 0 ≤ w.re) (hw0 : w ≠ 0) :
    ContDiffAt ℝ ∞ concaveCornerInv w := by
  change ContDiffAt ℝ ∞ sectorPowerInv w
  exact contDiffAt_sectorPowerInv hw hw0

theorem norm_concaveCornerMap {z : ℂ} (hz : z ∈ concaveQuadrant) :
    ‖concaveCornerMap z‖ = ‖z‖ ^ (2 / 3 : ℝ) := by
  simpa [concaveCornerMap] using norm_sectorPower (by simpa [concaveQuadrant] using hz)

theorem concaveCornerMap_re_eq_zero_iff {z : ℂ} (hz : z ∈ concaveQuadrant) :
    (concaveCornerMap z).re = 0 ↔ (z.re = 0 ∧ z.im ≤ 0) ∨ (z.im = 0 ∧ z.re ≤ 0) := by
  simpa [concaveCornerMap] using
    sectorPower_re_eq_zero_iff (by simpa [concaveQuadrant] using hz)

end DifferentialGeometry.Topology.PiecewiseLinear

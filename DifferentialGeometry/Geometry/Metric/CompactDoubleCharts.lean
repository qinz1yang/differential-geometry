module

public import DifferentialGeometry.Geometry.Metric.CompactDouble
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Atlas
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Action.Pi
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.BallSphere
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Submodule
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts

@[expose] public section

noncomputable section
open DifferentialGeometry.Geometry.Neck.StandardCap

open Set Manifold DifferentialGeometry
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Neck.StandardCap

open DifferentialGeometry.RicciFlow.StandardCap
abbrev CompactDoubleCharts.E3 := EuclideanSpace ℝ (Fin 3)
abbrev CompactDoubleCharts.E4 := EuclideanSpace ℝ (Fin 4)
abbrev CompactDoubleCharts.S3 := Metric.sphere (0 : CompactDoubleCharts.E4) 1

def capCoordinateDiffeomorph (R : ℝ) : DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCharts.E3 ≃ₘ[ℝ] DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCharts.E3 :=
  radialExponentialDiffeomorph.trans
    (LinearEquiv.smulOfNeZero ℝ DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCharts.E3 (2 * Real.exp (-R))
      (mul_ne_zero (by norm_num) (Real.exp_ne_zero _))).toContinuousLinearEquiv.toDiffeomorph

private theorem native_chart_eq (north : DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCharts.S3) : chartAt DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCharts.E3 (-north) = stereographic' 3 north := by
  change stereographic' 3 (-(-north)) = stereographic' 3 north
  rw [neg_neg]

def nativeStereoPartial (north : DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCharts.S3) : PartialDiffeomorph (𝓡 3) (𝓡 3) DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCharts.S3 DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCharts.E3 ∞ where
  toPartialEquiv := (stereographic' 3 north).toPartialEquiv
  open_source := (stereographic' 3 north).open_source
  open_target := (stereographic' 3 north).open_target
  contMDiffOn_toFun := by
    change ContMDiffOn (𝓡 3) (𝓡 3) ∞ (stereographic' 3 north) (stereographic' 3 north).source
    rw [← native_chart_eq]
    exact contMDiffOn_chart
  contMDiffOn_invFun := by
    change ContMDiffOn (𝓡 3) (𝓡 3) ∞ (stereographic' 3 north).symm (stereographic' 3 north).target
    rw [← native_chart_eq]
    exact contMDiffOn_chart_symm

def fullCapPartial (north : DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCharts.S3) (R : ℝ) : PartialDiffeomorph (𝓡 3) (𝓡 3) DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCharts.E3 DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCharts.S3 ∞ :=
  (capCoordinateDiffeomorph R).toPartialDiffeomorph.trans (nativeStereoPartial north).symm

theorem fullCapPartial_source (north : DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCharts.S3) (R : ℝ) :
    (fullCapPartial north R).source = univ := by
  change univ ∩ (capCoordinateDiffeomorph R) ⁻¹' (stereographic' 3 north).target = univ
  simp only [stereographic'_target, preimage_univ, inter_self]

def compactDoubleCapPartialDiffeomorph (north : DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCharts.S3) (R : ℝ) :
    PartialDiffeomorph (𝓡 3) (𝓡 3) DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCharts.E3 DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCharts.S3 ∞ := by
  let Φ := fullCapPartial north R
  have hsrc : Metric.ball (0 : DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCharts.E3) (R + 1) ⊆ Φ.source := by
    rw [fullCapPartial_source]
    exact subset_univ _
  exact PartialDiffeomorph.ofOpenPartialHomeomorphRestr Φ.toOpenPartialHomeomorph
    (Metric.ball 0 (R + 1)) Metric.isOpen_ball hsrc
    (Φ.contMDiffOn_toFun.mono hsrc)
    (Φ.contMDiffOn_invFun.mono (by rintro _ ⟨x, hx, rfl⟩; exact Φ.map_source' (hsrc hx)))

theorem compactDoubleCapPartialDiffeomorph_apply (north : DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCharts.S3) (R : ℝ) (x : DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCharts.E3) :
    compactDoubleCapPartialDiffeomorph north R x = compactDoubleCapMap north R x := by
  rw [← PartialDiffeomorph.toFun'_toOpenPartialHomeomorph]
  change (fullCapPartial north R).toOpenPartialHomeomorph x = compactDoubleCapMap north R x
  rfl

theorem compactDoubleCapPartialDiffeomorph_source (north : DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCharts.S3) (R : ℝ) :
    (compactDoubleCapPartialDiffeomorph north R).source = Metric.ball 0 (R + 1) := rfl

theorem compactDoubleCapPartialDiffeomorph_target (north : DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCharts.S3) (R : ℝ) :
    (compactDoubleCapPartialDiffeomorph north R).target =
      compactDoubleCapMap north R '' Metric.ball 0 (R + 1) := by
  change (fullCapPartial north R).toOpenPartialHomeomorph '' Metric.ball 0 (R + 1) =
    compactDoubleCapMap north R '' Metric.ball 0 (R + 1)
  apply Set.image_congr
  intro x _
  rfl

theorem compactDoubleCapPartialDiffeomorph_symm_apply (north : DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCharts.S3) (R : ℝ) (p : DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCharts.S3) :
    (compactDoubleCapPartialDiffeomorph north R).symm p =
      radialExponentialDiffeomorph.symm ((2 * Real.exp (-R))⁻¹ • stereographic' 3 north p) := by
  rw [← PartialDiffeomorph.toFun'_toOpenPartialHomeomorph]
  change (fullCapPartial north R).toOpenPartialHomeomorph.symm p =
    radialExponentialDiffeomorph.symm ((2 * Real.exp (-R))⁻¹ • stereographic' 3 north p)
  rfl

theorem compactDoubleCapMap_zero (north : DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCharts.S3) (R : ℝ) : compactDoubleCapMap north R 0 = -north := by
  unfold compactDoubleCapMap
  rw [radialExponentialDiffeomorph_of_norm_le_one 0 (by simp), smul_zero]
  apply Subtype.ext
  change ((stereographic' 3 north).symm 0 : DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCharts.E4) = -(north : DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCharts.E4)
  norm_num [stereographic'_symm_apply, smul_smul]

theorem compactDoubleCapPartialDiffeomorph_pullback (north : DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCharts.S3) (R : ℝ)
    (hR : max transitionEnd 2 + 2 ≤ R) (x : DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCharts.E3)
    (hx : x ∈ (compactDoubleCapPartialDiffeomorph north R).source) (v w : DifferentialGeometry.Geometry.Neck.StandardCap.CompactDoubleCharts.E3) :
    (compactDoubleMetric north R hR).inner (compactDoubleCapPartialDiffeomorph north R x)
      (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapPartialDiffeomorph north R) x v)
      (mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapPartialDiffeomorph north R) x w) = metric.inner x v w :=
  compactDoubleMetric_cap_pullback north R hR x hx v w
end DifferentialGeometry.Geometry.Neck.StandardCap

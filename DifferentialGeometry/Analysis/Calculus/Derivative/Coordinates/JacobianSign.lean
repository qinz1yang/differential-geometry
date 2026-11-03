module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.IntermediateValue
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Module.Convex
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.Nontrivial.Defs
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.IntermediateValue

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem det_fderiv_ne_zero_of_partialDiffeomorph
    (e : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞) {x : E} (hx : x ∈ e.source) :
    (fderiv ℝ e x).toLinearMap.det ≠ 0 := by
  let A := fderiv ℝ e x
  let B := fderiv ℝ e.symm (e x)
  have hA : HasFDerivAt e A x :=
    ((e.contMDiffOn.contDiffOn.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt
  have hB : HasFDerivAt e.symm B (e x) :=
    ((e.symm.contMDiffOn.contDiffOn.contDiffAt
      (e.open_target.mem_nhds (e.map_source hx))).differentiableAt (by simp)).hasFDerivAt
  have heq : (e.symm ∘ e) =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact e.left_inv hy
  have hBA : B.comp A = ContinuousLinearMap.id ℝ E :=
    ((hB.comp x hA).congr_of_eventuallyEq heq.symm).unique (hasFDerivAt_id x)
  have hprod : B.toLinearMap.det * A.toLinearMap.det = 1 := by
    rw [← LinearMap.det_comp]
    change (B.comp A).toLinearMap.det = 1
    rw [hBA]
    simp
  intro h
  change A.toLinearMap.det = 0 at h
  rw [h, mul_zero] at hprod
  exact zero_ne_one hprod

theorem det_fderiv_pos_iff_of_preconnected
    (e : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞)
    (hconn : IsPreconnected e.source) {x y : E} (hx : x ∈ e.source) (hy : y ∈ e.source) :
    0 < (fderiv ℝ e x).toLinearMap.det ↔ 0 < (fderiv ℝ e y).toLinearMap.det := by
  have hc : ContinuousOn (fun z ↦ (fderiv ℝ e z).toLinearMap.det) e.source :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (e.contMDiffOn.contDiffOn.continuousOn_fderiv_of_isOpen e.open_source (by simp))
  have hprop (a b : E) (ha : a ∈ e.source) (hb : b ∈ e.source)
      (hpos : 0 < (fderiv ℝ e a).toLinearMap.det) :
      0 < (fderiv ℝ e b).toLinearMap.det := by
    by_contra hn
    obtain ⟨z, hz, hzero⟩ := hconn.intermediate_value hb ha hc
      (show (0 : ℝ) ∈ Icc (fderiv ℝ e b).toLinearMap.det (fderiv ℝ e a).toLinearMap.det from
        ⟨le_of_not_gt hn, hpos.le⟩)
    exact det_fderiv_ne_zero_of_partialDiffeomorph e hz hzero
  exact ⟨hprop x y hx hy, hprop y x hy hx⟩

end DifferentialGeometry.Analysis

namespace Diffeomorph

theorem det_fderiv_pos_of_eqOn_compl_isCompact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E ≃ₘ[ℝ] E) {K : Set E} (hK : IsCompact K)
    (hfix : EqOn F id Kᶜ) (x : E) :
    0 < (fderiv ℝ F x).toLinearMap.det := by
  cases subsingleton_or_nontrivial E with
  | inl h =>
    let _ := h
    rw [LinearMap.det_eq_one_of_subsingleton]
    exact zero_lt_one
  | inr h =>
    let _ := h
    obtain ⟨y, hy⟩ := Set.nonempty_compl.mpr hK.ne_univ
    have hnear : (F : E → E) =ᶠ[𝓝 y] id :=
      Filter.Eventually.mono (hK.isClosed.isOpen_compl.mem_nhds hy) hfix
    have hypos : 0 < (fderiv ℝ F y).toLinearMap.det := by
      rw [hnear.fderiv_eq, fderiv_id]
      simp
    exact (DifferentialGeometry.Analysis.det_fderiv_pos_iff_of_preconnected F.toPartialDiffeomorph
      isPreconnected_univ (mem_univ y) (mem_univ x)).mp hypos

end Diffeomorph

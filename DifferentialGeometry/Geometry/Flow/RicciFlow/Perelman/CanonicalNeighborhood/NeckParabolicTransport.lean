module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessParabolicTransport
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood


open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.parabolicTime_neckWindow_start (tau A s Q : ℝ)
    (hA : 0 < A) (hQ : 0 < Q) :
    parabolicTime tau A (s - (A⁻¹ * Q)⁻¹) = parabolicTime tau A s - Q⁻¹ := by
  dsimp only [parabolicTime]
  field_simp [hA.ne', hQ.ne']
  ring

def StrongNeck.parabolic {eps : ℝ} {x : M}
    (tau A : ℝ) (hA : 0 < A) (htau : tau ∈ D.carrier) (s : ℝ)
    (nk : StrongNeck S D eps x (parabolicTime tau A s)) :
    StrongNeck (parabolicSolution S tau A hA) (DifferentialGeometry.RicciFlow.parabolicInterval D tau A htau) eps x s := by
  have hscalar : 0 < (parabolicSolution S tau A hA).scalar s x := by
    rw [parabolicSolution_scalar]
    exact mul_pos (inv_pos.mpr hA) nk.Q_pos
  refine {
    eps_pos := nk.eps_pos
    eps_small := nk.eps_small
    Q_pos := hscalar
    cylinder := nk.cylinder
    map := nk.map
    center := nk.center
    center_eq := nk.center_eq
    domain := nk.domain
    time_domain := ?_
    comparison := ?_ }
  · intro r hr
    apply nk.time_domain
    have hmono : Monotone (parabolicTime tau A) := fun a b hab =>
      add_le_add_right (div_le_div_of_nonneg_right hab hA.le) tau
    have hstart := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.parabolicTime_neckWindow_start tau A s
      (S.scalar (parabolicTime tau A s) x) hA nk.Q_pos
    rw [parabolicSolution_scalar] at hr
    exact ⟨hstart ▸ hmono hr.1, hmono hr.2⟩
  · have hmetric : rescaledMetric (parabolicSolution S tau A hA) s
        ((parabolicSolution S tau A hA).scalar s x) hscalar =
        rescaledMetric S (parabolicTime tau A s)
          (S.scalar (parabolicTime tau A s) x) nk.Q_pos := by
      calc
        _ = rescaledMetric (parabolicSolution S tau A hA) s
            (A⁻¹ * S.scalar (parabolicTime tau A s) x)
            (mul_pos (inv_pos.mpr hA) nk.Q_pos) := by
          congr 1
          exact congrFun (congrFun (parabolicSolution_scalar S tau A hA) s) x
        _ = _ := rescaledMetric_paraSolution S tau A hA s
          (S.scalar (parabolicTime tau A s) x) nk.Q_pos
    rw [hmetric]
    exact nk.comparison

def StrongNeck.ofParabolic {eps : ℝ} {x : M}
    (tau A : ℝ) (hA : 0 < A) (htau : tau ∈ D.carrier) (s : ℝ)
    (nk : StrongNeck (parabolicSolution S tau A hA) (DifferentialGeometry.RicciFlow.parabolicInterval D tau A htau) eps x s) :
    StrongNeck S D eps x (parabolicTime tau A s) := by
  have hscalar : 0 < S.scalar (parabolicTime tau A s) x := by
    have h := nk.Q_pos
    rw [parabolicSolution_scalar] at h
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hA)).mp h
  refine {
    eps_pos := nk.eps_pos
    eps_small := nk.eps_small
    Q_pos := hscalar
    cylinder := nk.cylinder
    map := nk.map
    center := nk.center
    center_eq := nk.center_eq
    domain := nk.domain
    time_domain := ?_
    comparison := ?_ }
  · intro r hr
    have hmono : Monotone (parabolicBackward tau A) := fun a b hab =>
      mul_le_mul_of_nonneg_left (sub_le_sub_right hab tau) hA.le
    have hstart := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.parabolicTime_neckWindow_start tau A s
      (S.scalar (parabolicTime tau A s) x) hA hscalar
    have hleft : parabolicBackward tau A
        (parabolicTime tau A s - (S.scalar (parabolicTime tau A s) x)⁻¹) =
        s - (A⁻¹ * S.scalar (parabolicTime tau A s) x)⁻¹ := by
      rw [← hstart, parabolicBackward_time hA.ne']
    have hright : parabolicBackward tau A (parabolicTime tau A s) = s :=
      parabolicBackward_time hA.ne'
    have hmem : parabolicBackward tau A r ∈ Icc
        (s - ((parabolicSolution S tau A hA).scalar s x)⁻¹) s := by
      rw [parabolicSolution_scalar]
      exact ⟨hleft ▸ hmono hr.1, hright ▸ hmono hr.2⟩
    have hh := nk.time_domain hmem
    change parabolicTime tau A (parabolicBackward tau A r) ∈ D.carrier at hh
    simpa only [parabolicTime_back hA.ne'] using hh
  · have hmetric : rescaledMetric (parabolicSolution S tau A hA) s
        ((parabolicSolution S tau A hA).scalar s x) nk.Q_pos =
        rescaledMetric S (parabolicTime tau A s)
          (S.scalar (parabolicTime tau A s) x) hscalar := by
      calc
        _ = rescaledMetric (parabolicSolution S tau A hA) s
            (A⁻¹ * S.scalar (parabolicTime tau A s) x)
            (mul_pos (inv_pos.mpr hA) hscalar) := by
          congr 1
          exact congrFun (congrFun (parabolicSolution_scalar S tau A hA) s) x
        _ = _ := rescaledMetric_paraSolution S tau A hA s
          (S.scalar (parabolicTime tau A s) x) hscalar
    rw [← hmetric]
    exact nk.comparison

@[simp] theorem StrongNeck.parabolic_map {eps : ℝ} {x : M}
    (tau A : ℝ) (hA : 0 < A) (htau : tau ∈ D.carrier) (s : ℝ)
    (nk : StrongNeck S D eps x (parabolicTime tau A s)) :
    (nk.parabolic tau A hA htau s).map = nk.map := rfl

@[simp] theorem StrongNeck.ofParabolic_map {eps : ℝ} {x : M}
    (tau A : ℝ) (hA : 0 < A) (htau : tau ∈ D.carrier) (s : ℝ)
    (nk : StrongNeck (parabolicSolution S tau A hA) (DifferentialGeometry.RicciFlow.parabolicInterval D tau A htau) eps x s) :
    (nk.ofParabolic tau A hA htau s).map = nk.map := rfl

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

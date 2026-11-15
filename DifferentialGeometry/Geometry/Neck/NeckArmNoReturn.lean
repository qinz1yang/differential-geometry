module

public import DifferentialGeometry.Topology.ThreeManifold.TransverseGeometry
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

set_option autoImplicit false
noncomputable section
open Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M]

theorem MinimizingArm.edistOf_start {g : SmoothRiemannianMetric ThreeSpaceModel M} {x : M}
    (a : MinimizingArm g x) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) a.length) :
    riemannianEDistOf g x (a.point s) = ENNReal.ofReal s := by
  have hd : (riemannianEDistOf g x (a.point s)).toReal = s := by
    have h := a.minimizing 0 ⟨le_rfl, a.length_pos.le⟩ s hs
    rw [a.start] at h
    have h' : (riemannianEDistOf g x (a.point s)).toReal = |0 - s| := h
    rwa [zero_sub, abs_neg, abs_of_nonneg hs.1] at h'
  rcases eq_or_ne (riemannianEDistOf g x (a.point s)) ⊤ with htop | hne
  · exfalso
    rw [htop, ENNReal.toReal_top] at hd
    rw [← hd, a.start, riemannianEDistOf_self] at htop
    exact (by simp : (0 : ℝ≥0∞) ≠ ⊤) htop
  · exact (ENNReal.ofReal_toReal hne).symm.trans (congrArg ENNReal.ofReal hd)

end DifferentialGeometry.Topology.ThreeManifold

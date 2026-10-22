import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.ODE.Basic
import Mathlib.Basic.Real.Sign
import Mathlib.Dynamics.Flow
import Mathlib.Geometry.Manifold.DerivationBundle
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Quotient
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic
import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
import DifferentialGeometry.Topology.Surface.Recognition.DiskParamOfFibreBCF

set_option autoImplicit false

open Set Function Topology

noncomputable section

namespace DifferentialGeometry.Topology.Surface

open DifferentialGeometry.Topology

section Disks

variable {Wt H : Type*} [TopologicalSpace Wt] {fib₀ fib₁ : H → Set Wt} {f₁ f₂ : Wt → H}
  {T : Wt → ℝ} {c : ℝ} {X₁ X₂ Bd Rc : Set Wt}

def rim_BCF (fib₁ : H → Set Wt) (T : Wt → ℝ) (c : ℝ) (y : H) : Set Wt :=
  fib₁ y ∩ {q | T q = c}

theorem exists_norm_one_closedCell_BCF : ∃ x : ClosedCell 2, ‖x.1‖ = 1 :=
  ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by simp⟩

theorem isCompact_edgeDisk_BCF
    (hdisk : ∀ p ∈ Bd ∩ X₂, ∃ ed : fib₁ (f₂ p) ≃ₜ ClosedCell 2,
      Subtype.val '' (ed ⁻¹' {x : ClosedCell 2 | ‖x.1‖ = 1}) = rim_BCF fib₁ T c (f₂ p))
    {y : H} (hy : y ∈ f₂ '' (Bd ∩ X₂)) : IsCompact (fib₁ y) := by
  obtain ⟨p, hp, rfl⟩ := hy
  obtain ⟨ed, -⟩ := hdisk p hp
  exact isCompact_of_homeomorph_closedCell_BCF ed

theorem isPreconnected_edgeDisk_BCF
    (hdisk : ∀ p ∈ Bd ∩ X₂, ∃ ed : fib₁ (f₂ p) ≃ₜ ClosedCell 2,
      Subtype.val '' (ed ⁻¹' {x : ClosedCell 2 | ‖x.1‖ = 1}) = rim_BCF fib₁ T c (f₂ p))
    {y : H} (hy : y ∈ f₂ '' (Bd ∩ X₂)) : IsPreconnected (fib₁ y) := by
  obtain ⟨p, hp, rfl⟩ := hy
  obtain ⟨h, hc, -, hr, -⟩ := exists_diskParam_of_fibre_BCF (hdisk p hp).choose
    (hdisk p hp).choose_spec
  rw [← hr]
  have : PreconnectedSpace (Disk 2) := by
    have hconv : Convex ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      convex_closedBall _ _
    exact Subtype.preconnectedSpace hconv.isPreconnected
  exact isPreconnected_range hc

theorem exists_rimBase_BCF (hfib₀ : ∀ y, fib₀ y = X₁ ∩ f₁ ⁻¹' {y})
    (hdisk : ∀ p ∈ Bd ∩ X₂, ∃ ed : fib₁ (f₂ p) ≃ₜ ClosedCell 2,
      Subtype.val '' (ed ⁻¹' {x : ClosedCell 2 | ‖x.1‖ = 1}) = rim_BCF fib₁ T c (f₂ p))
    (hF1 : ∀ p ∈ Bd ∩ X₂, T p = c → rim_BCF fib₁ T c (f₂ p) = fib₀ (f₁ p))
    (hrim : ∀ p ∈ Bd ∩ X₂, p ∈ Rc ↔ T p = c)
    (hHe : ∀ p ∈ Bd ∩ X₂, ∀ q ∈ X₂, f₂ q = f₂ p → q ∈ Bd ∩ X₂)
    (hfib₁ : ∀ y, fib₁ y = X₂ ∩ f₂ ⁻¹' {y}) {y : H} (hy : y ∈ f₂ '' (Bd ∩ X₂)) :
    ∃ b : H, rim_BCF fib₁ T c y = fib₀ b ∧ (rim_BCF fib₁ T c y).Nonempty ∧
      rim_BCF fib₁ T c y ⊆ Bd ∩ Rc ∧ ∀ q ∈ rim_BCF fib₁ T c y, f₁ q = b := by
  obtain ⟨p, hp, rfl⟩ := hy
  obtain ⟨ed, hed⟩ := hdisk p hp
  obtain ⟨x, hx⟩ := exists_norm_one_closedCell_BCF
  have hq₀ : ((ed.symm x : fib₁ (f₂ p)) : Wt) ∈ rim_BCF fib₁ T c (f₂ p) := by
    rw [← hed]
    exact ⟨ed.symm x, by simpa using hx, rfl⟩
  have hsub : rim_BCF fib₁ T c (f₂ p) ⊆ Bd ∩ Rc := by
    intro q hq
    have hq1 : q ∈ fib₁ (f₂ p) := hq.1
    rw [hfib₁] at hq1
    have hqHe : q ∈ Bd ∩ X₂ := hHe p hp q hq1.1 hq1.2
    exact ⟨hqHe.1, (hrim q hqHe).mpr hq.2⟩
  set q₀ : Wt := ((ed.symm x : fib₁ (f₂ p)) : Wt) with hq₀def
  have hq₀He : q₀ ∈ Bd ∩ X₂ := by
    have hq1 : q₀ ∈ fib₁ (f₂ p) := hq₀.1
    rw [hfib₁] at hq1
    exact hHe p hp q₀ hq1.1 hq1.2
  have hf2 : f₂ q₀ = f₂ p := by
    have hq1 : q₀ ∈ fib₁ (f₂ p) := hq₀.1
    rw [hfib₁] at hq1
    exact hq1.2
  have hF := hF1 q₀ hq₀He hq₀.2
  rw [hf2] at hF
  refine ⟨f₁ q₀, hF, ⟨q₀, hq₀⟩, hsub, fun q hq => ?_⟩
  have : q ∈ fib₀ (f₁ q₀) := hF ▸ hq
  rw [hfib₀] at this
  exact this.2

omit [TopologicalSpace Wt] in
theorem rimBase_injOn_BCF {y y' b : H} (hfib₁ : ∀ y, fib₁ y = X₂ ∩ f₂ ⁻¹' {y})
    (hy : rim_BCF fib₁ T c y = fib₀ b) (hy' : rim_BCF fib₁ T c y' = fib₀ b)
    (hne : (rim_BCF fib₁ T c y).Nonempty) : y = y' := by
  obtain ⟨q, hq⟩ := hne
  have hq' : q ∈ rim_BCF fib₁ T c y' := hy' ▸ hy ▸ hq
  have h1 : q ∈ fib₁ y := hq.1
  have h2 : q ∈ fib₁ y' := hq'.1
  rw [hfib₁] at h1 h2
  exact h1.2.symm.trans h2.2

end Disks

end DifferentialGeometry.Topology.Surface

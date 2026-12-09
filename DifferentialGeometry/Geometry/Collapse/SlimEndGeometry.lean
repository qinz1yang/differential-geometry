module

public import DifferentialGeometry.Topology.Manifold.OneManifold.SmoothCompactOneDomainComponents
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimPiecesOfExits
public import DifferentialGeometry.Analysis.Analytic.CompactlySupportedLaplaceTransform
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.Cutoff.UniformAxisCutoff
public import DifferentialGeometry.Analysis.Calculus.Resolvent
public import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.Manifold.OneManifold.AdaptedChart
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Pieces
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.NumberTheory.Modular
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Subpath
public import DifferentialGeometry.Analysis.LinearAlgebra.ComplexDeterminant
public import DifferentialGeometry.Analysis.Complex.PolarJacobian
public import DifferentialGeometry.Analysis.Calculus.PolarJacobian
public import DifferentialGeometry.Topology.UniformSpace.Periodic

public section

set_option autoImplicit false

noncomputable section

section MoveSlimEndCoordinates

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

theorem exit_cover_of_rel {W : CompactCarrier.{0}} {n : ℕ} {E : BoundaryTori W n}
    {A : SmoothDecompositionGeometry W E} {D : CutChoice A}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {Bs : Set H}
    (Dc : SmoothCompactOneDomain Bs) (comp : Component D.D₃ ≃ Component Dc.carrier)
    (Xe : SlimExit A D) (Parc : Fin Dc.m → Fin Xe.count → Prop)
    (Ploop : Fin Dc.l → Fin Xe.count → Prop)
    (harc : ∀ k : Fin Dc.m, ∃ jx : Fin Xe.count,
      (comp (Xe.componentEquiv jx)).1 = Dc.arc k '' Icc 0 1 ∧ Parc k jx)
    (hloop : ∀ j : Fin Dc.l, ∃ jx : Fin Xe.count,
      (comp (Xe.componentEquiv jx)).1 = range (Dc.loop j) ∧ Ploop j jx) (jx : Fin Xe.count) :
    (∃ k, Parc k jx) ∨ ∃ j, Ploop j jx := by
  have hinj : Injective fun j : Fin Xe.count => comp (Xe.componentEquiv j) :=
    comp.injective.comp Xe.componentEquiv.injective
  have hc : Dc.componentEquiv (Dc.componentEquiv.symm (comp (Xe.componentEquiv jx))) =
      comp (Xe.componentEquiv jx) := Dc.componentEquiv.apply_symm_apply _
  rcases hi : Dc.componentEquiv.symm (comp (Xe.componentEquiv jx)) with k | j
  · obtain ⟨jx', h1, hP⟩ := harc k
    have h2 : comp (Xe.componentEquiv jx') = comp (Xe.componentEquiv jx) := by
      apply Subtype.ext
      rw [h1, ← hc, hi]
      rfl
    have h3 : jx' = jx := hinj h2
    exact Or.inl ⟨k, h3 ▸ hP⟩
  · obtain ⟨jx', h1, hP⟩ := hloop j
    have h2 : comp (Xe.componentEquiv jx') = comp (Xe.componentEquiv jx) := by
      apply Subtype.ext
      rw [h1, ← hc, hi]
      rfl
    have h3 : jx' = jx := hinj h2
    exact Or.inr ⟨j, h3 ▸ hP⟩

theorem slimPieceExit_endCoord {W : CompactCarrier.{0}} {n : ℕ} {E : BoundaryTori W n}
    {Z : ZeroDomains W} {C : CuspCores W E} {Hs : Type*} [NormedAddCommGroup Hs]
    [NormedSpace ℝ Hs] (f : W.Carrier → Hs) (x : SlimPieceExit Z C)
    (hx : (∃ a : SphereArcExit Z C, x = .sphereArc a ∧ ∀ b : Bool, a.ends.kind b = none →
          ∃ (Ne : Set Hs) (e : Hs → ℝ), IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
            (∀ y ∈ (a.ends.near b : Set W.Carrier), f y ∈ Ne) ∧
            ∀ y ∈ (a.ends.near b : Set W.Carrier), a.ends.fn b y = e (f y)) ∨
      (∃ a : TorusArcExit Z C, x = .torusArc a ∧ ∀ b : Bool, a.ends.kind b = none →
          ∃ (Ne : Set Hs) (e : Hs → ℝ), IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
            (∀ y ∈ (a.ends.near b : Set W.Carrier), f y ∈ Ne) ∧
            ∀ y ∈ (a.ends.near b : Set W.Carrier), a.ends.fn b y = e (f y)) ∨
      (∃ l : SphereLoopExit W, x = .sphereLoop l) ∨ ∃ l : TorusLoopExit W, x = .torusLoop l)
    (b : Bool) (h : slimModelIsInterval x.model) (hk : x.endKind b h = none) :
    ∃ (Ne : Set Hs) (e : Hs → ℝ), IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
      (∀ y ∈ (x.endNear b h : Set W.Carrier), f y ∈ Ne) ∧
      ∀ y ∈ (x.endNear b h : Set W.Carrier), x.endFn b h y = e (f y) := by
  rcases hx with ⟨a, rfl, hend⟩ | ⟨a, rfl, hend⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
  · exact hend b hk
  · exact hend b hk
  · exact h.elim
  · exact h.elim

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

section At

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse

end MoveSlimEndCoordinates

section MoveSlimEndKind

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

theorem exit_cover_comp_of_rel {W : CompactCarrier.{0}} {n : ℕ} {E : BoundaryTori W n}
    {A : SmoothDecompositionGeometry W E} {D : CutChoice A}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {Bs : Set H}
    (Dc : SmoothCompactOneDomain Bs) (comp : Component D.D₃ ≃ Component Dc.carrier)
    (Xe : SlimExit A D) (Parc : Fin Dc.m → Fin Xe.count → Prop)
    (Ploop : Fin Dc.l → Fin Xe.count → Prop)
    (harc : ∀ k : Fin Dc.m, ∃ jx : Fin Xe.count,
      (comp (Xe.componentEquiv jx)).1 = Dc.arc k '' Icc 0 1 ∧ Parc k jx)
    (hloop : ∀ j : Fin Dc.l, ∃ jx : Fin Xe.count,
      (comp (Xe.componentEquiv jx)).1 = range (Dc.loop j) ∧ Ploop j jx) (jx : Fin Xe.count) :
    (∃ k, (comp (Xe.componentEquiv jx)).1 = Dc.arc k '' Icc 0 1 ∧ Parc k jx) ∨
      ∃ j, (comp (Xe.componentEquiv jx)).1 = range (Dc.loop j) ∧ Ploop j jx := by
  have hinj : Injective fun j : Fin Xe.count => comp (Xe.componentEquiv j) :=
    comp.injective.comp Xe.componentEquiv.injective
  have hc : Dc.componentEquiv (Dc.componentEquiv.symm (comp (Xe.componentEquiv jx))) =
      comp (Xe.componentEquiv jx) := Dc.componentEquiv.apply_symm_apply _
  rcases hi : Dc.componentEquiv.symm (comp (Xe.componentEquiv jx)) with k | j
  · obtain ⟨jx', h1, hP⟩ := harc k
    have h2 : comp (Xe.componentEquiv jx') = comp (Xe.componentEquiv jx) := by
      apply Subtype.ext
      rw [h1, ← hc, hi]
      rfl
    have h3 : jx' = jx := hinj h2
    subst h3
    exact Or.inl ⟨k, h1, hP⟩
  · obtain ⟨jx', h1, hP⟩ := hloop j
    have h2 : comp (Xe.componentEquiv jx') = comp (Xe.componentEquiv jx) := by
      apply Subtype.ext
      rw [h1, ← hc, hi]
      rfl
    have h3 : jx' = jx := hinj h2
    subst h3
    exact Or.inr ⟨j, h1, hP⟩

theorem slimPieceExit_noEnd {W : CompactCarrier.{0}} {n : ℕ} {E : BoundaryTori W n}
    {Z : ZeroDomains W} {C : CuspCores W E} (x : SlimPieceExit Z C)
    (hx : (∃ l : SphereLoopExit W, x = .sphereLoop l) ∨ ∃ l : TorusLoopExit W,
      x = .torusLoop l) (h : slimModelIsInterval x.model) : False := by
  rcases hx with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · exact h.elim
  · exact h.elim

theorem slimPieceExit_slice_endKind {W : CompactCarrier.{0}} {n : ℕ} {E : BoundaryTori W n}
    {Z : ZeroDomains W} {C : CuspCores W E} (x : SlimPieceExit Z C)
    (Sl : Bool → Set W.Carrier) (Pb : Bool → Prop)
    (hx : (∃ a : SphereArcExit Z C, x = .sphereArc a ∧
          (∀ b, range (fun z => a.F (z, iccEnd b)) = Sl b) ∧
          ∀ b : Bool, a.ends.kind b = none ↔ Pb b) ∨
      (∃ a : TorusArcExit Z C, x = .torusArc a ∧
          (∀ b, range (fun z => a.F (z, iccEnd b)) = Sl b) ∧
          ∀ b : Bool, a.ends.kind b = none ↔ Pb b))
    (b : Bool) (h : slimModelIsInterval x.model) :
    x.slice b = Sl b ∧ (x.endKind b h = none ↔ Pb b) := by
  rcases hx with ⟨a, rfl, hsl, hiff⟩ | ⟨a, rfl, hsl, hiff⟩
  · exact ⟨hsl b, hiff b⟩
  · exact ⟨hsl b, hiff b⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

section At

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse

end MoveSlimEndKind

section MoveSlimEndFunctionFibre

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem endFn_fibreConst_of_coord {α β : Type*} {f : α → β} {fn : α → ℝ} {N : Set α}
    {e : β → ℝ} (h : ∀ y ∈ N, fn y = e (f y)) {y y' : α} (hy : y ∈ N) (hy' : y' ∈ N)
    (hf : f y = f y') : fn y = fn y' := by
  rw [h y hy, h y' hy', hf]

namespace ClosedChainOrientedRowsSource

section At

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse

end MoveSlimEndFunctionFibre

end

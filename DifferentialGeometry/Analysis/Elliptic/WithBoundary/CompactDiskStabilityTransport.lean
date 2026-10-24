import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Tactic
import DifferentialGeometry.Analysis.Calculus.AnalyticTransfer
import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletH1Compl
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.CoefficientPullback
import DifferentialGeometry.Analysis.Integration.L2.Basic
import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
import DifferentialGeometry.Geometry.Bundle.Hom
import DifferentialGeometry.Geometry.Bundle.PartialMfderiv.Composition
import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace
import DifferentialGeometry.Geometry.Connection.Realization.Basic
import DifferentialGeometry.Geometry.Metric.Comparison.BallMonotonicity
import DifferentialGeometry.Geometry.Metric.Pullback.CompactDiskDomain
import DifferentialGeometry.Geometry.Metric.Pullback.Immersion
import DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData
import DifferentialGeometry.Geometry.Operator.Gradient.PullbackAt
import DifferentialGeometry.Geometry.Operator.GradientPullback
import DifferentialGeometry.Analysis.Multilinear.Curry.Basic
import DifferentialGeometry.Analysis.Multilinear.Smoothness.LinearIsometry
import DifferentialGeometry.Geometry.TensorField.Product.Basis
import DifferentialGeometry.Geometry.TensorField.Algebra.Contraction
import DifferentialGeometry.Geometry.TensorField.Coordinates.Expansion
import DifferentialGeometry.Geometry.TensorField.Field
import DifferentialGeometry.Geometry.TensorField.PositiveSemidefinite
import DifferentialGeometry.Topology.Attachment.Basic
import DifferentialGeometry.Topology.Handle.Manifold
import DifferentialGeometry.Topology.Manifold.ImmersionDifferential
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Basic
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.FunctionExtension
import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletEnergyTransport

set_option autoImplicit false
noncomputable section
open DifferentialGeometry Set MeasureTheory
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

local notation "D" =>
  (TopologicalSpace.Opens.mk (Metric.ball (0 : ℂ) 1) Metric.isOpen_ball :
    TopologicalSpace.Opens ℂ)
local notation "C" => DifferentialGeometry.Topology.ClosedCell 2
private local instance : ChartedSpace (EuclideanHalfSpace 2) C :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1
private local instance : IsManifold (𝓡∂ 2) ∞ C :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 1
private local instance : MeasurableSpace C := borel C
private local instance : BorelSpace C := ⟨rfl⟩
private local instance : MeasurableSpace D := borel D
private local instance : BorelSpace D := ⟨rfl⟩
private local instance : LocallyCompactSpace D :=
  (D : TopologicalSpace.Opens ℂ).isOpen.locallyCompactSpace
private local instance : SigmaCompactSpace D := by infer_instance

namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

theorem integral_stability_closedCell_pullback_of_compact_tests
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) D)
    (W : C^∞⟮𝓘(ℝ, ℂ), D; ℝ⟯)
    (hstable : ∀ f : D → ℝ,
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
        0 ≤ ∫ z, g.inner z (gradFun g f z) (gradFun g f z) +
          W z * f z ^ 2 ∂(riemannianVolumeMeasure (I := 𝓘(ℝ, ℂ)) (M := D) g))
    (j : C → D)
    (hj : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ j)
    (himm : ∀ x : C,
      Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) j x))
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) (𝓡∂ 2) D C ∞)
    (htarget : Φ.target = (𝓡∂ 2).interior C)
    (hinverse : ∀ x ∈ Φ.target, Φ.symm x = j x)
    (hinner : ∀ z ∈ Φ.source, ∀ v w : TangentSpace 𝓘(ℝ, ℂ) z,
      g.inner z v w = (g.pullback j hj himm).inner (Φ z)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) Φ z v)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) Φ z w)) :
    let gAux := g.pullback j hj himm
    ∀ f : SmoothScalarDirichlet gAux,
      0 ≤ ∫ x, gAux.inner x (gradFun gAux f.toFun x) (gradFun gAux f.toFun x) +
        W (j x) * f.toFun x ^ 2
          ∂(riemannianVolumeMeasure (I := 𝓡∂ 2) (M := C) gAux) := by
  classical
  let gAux := g.pullback j hj himm
  change ∀ f : SmoothScalarDirichlet gAux,
    0 ≤ ∫ x, gAux.inner x (gradFun gAux f.toFun x) (gradFun gAux f.toFun x) +
      W (j x) * f.toFun x ^ 2
        ∂(riemannianVolumeMeasure (I := 𝓡∂ 2) (M := C) gAux)
  intro f
  have hft : tsupport f.toFun ⊆ Φ.target := by
    rw [htarget]
    exact f.interior_support
  obtain ⟨e, he, hec, heq, _hesupport, hes, _hezero⟩ :=
    _root_.PartialDiffeomorph.exists_contMDiff_extension_of_hasCompactSupport Φ
      f.smooth.contMDiffOn (HasCompactSupport.of_compactSpace f.toFun) hft
  have henergy := integral_dirichletEnergy_eq_of_partialIsometry
    (I := 𝓘(ℝ, ℂ)) (M := D) (J := 𝓡∂ 2) (N := C)
    (Φ := Φ) (j := j) (g := g) (gN := gAux) (hiso := hinner)
    (hj := fun x hx => (hinverse x hx).symm)
    (V := fun x => W x) (hV := W.contMDiff.continuous)
    (f := f.toFun) (hf := f.smooth) (hfs := hft)
    (e := e) (he := he) (heq := heq) (hes := hes)
  rw [← henergy]
  exact hstable e he hec

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.Basic
public import DifferentialGeometry.Geometry.Metric.Distance.Basic
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Topology.Connected.FiniteEDistance

@[expose] public section

noncomputable section

open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Topology
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M] [PreconnectedSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem riemannianLoopEDist_ne_top (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ₀ γ₁ : freeLoop M) : (⨆ θ, riemannianEDistOf g (γ₀ θ) (γ₁ θ)) ≠ ⊤ := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  let : MetricSpace M := EMetricSpace.toMetricSpace DifferentialGeometry.Topology.Connected.edist_ne_top_of_preconnected
  change (⨆ θ, edist (γ₀ θ) (γ₁ θ)) ≠ ⊤
  rw [← ContinuousMap.edist_eq_iSup]
  exact edist_ne_top _ _

def riemannianLoopDistance (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ₀ γ₁ : freeLoop M) : ℝ≥0 := (⨆ θ, riemannianEDistOf g (γ₀ θ) (γ₁ θ)).toNNReal

theorem riemannianLoopDistance_coe (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ₀ γ₁ : freeLoop M) :
    (riemannianLoopDistance g γ₀ γ₁ : ℝ≥0∞) = ⨆ θ, riemannianEDistOf g (γ₀ θ) (γ₁ θ) :=
  ENNReal.coe_toNNReal (riemannianLoopEDist_ne_top g γ₀ γ₁)

theorem riemannianEDist_le_loopDistance (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ₀ γ₁ : freeLoop M) (θ : loopCircle) :
    riemannianEDistOf g (γ₀ θ) (γ₁ θ) ≤ (riemannianLoopDistance g γ₀ γ₁ : ℝ≥0∞) := by
  rw [riemannianLoopDistance_coe]
  exact le_iSup (fun t => riemannianEDistOf g (γ₀ t) (γ₁ t)) θ

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem riemannianLoopDistance_eq_iSup (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ₀ γ₁ : freeLoop M) :
    (riemannianLoopDistance g γ₀ γ₁ : ℝ) = ⨆ θ, (riemannianEDistOf g (γ₀ θ) (γ₁ θ)).toReal := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  let : MetricSpace M := EMetricSpace.toMetricSpace DifferentialGeometry.Topology.Connected.edist_ne_top_of_preconnected
  have hnn : riemannianLoopDistance g γ₀ γ₁ = nndist γ₀ γ₁ := by
    unfold riemannianLoopDistance
    change (⨆ θ, edist (γ₀ θ) (γ₁ θ)).toNNReal = nndist γ₀ γ₁
    rw [← ContinuousMap.edist_eq_iSup, edist_nndist, ENNReal.toNNReal_coe]
  rw [hnn]
  change dist γ₀ γ₁ = ⨆ θ, (edist (γ₀ θ) (γ₁ θ)).toReal
  simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using!
    (ContinuousMap.dist_eq_iSup (f := γ₀) (g := γ₁))

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [PreconnectedSpace M] in
theorem riemannianLoopDistance_symm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ₀ γ₁ : freeLoop M) : riemannianLoopDistance g γ₀ γ₁ = riemannianLoopDistance g γ₁ γ₀ := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  unfold riemannianLoopDistance
  congr 1
  apply iSup_congr
  intro θ
  exact edist_comm (γ₀ θ) (γ₁ θ)

end DifferentialGeometry.Geometry

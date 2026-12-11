module

public import DifferentialGeometry.Geometry.Collapse.EdgeCylinderVectorsApplications
public import DifferentialGeometry.Geometry.Metric.Splitting.ProductDistance
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceCarrier
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceFactor
public import DifferentialGeometry.Geometry.Metric.Splitting.SurfaceFactor
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Geodesic.Convergence.FiniteDirectionNeighbourhood
public import DifferentialGeometry.Topology.UniformSpace.Periodic
public import DifferentialGeometry.Analysis.Order.ENatWithTop
public import DifferentialGeometry.Geometry.Collapse.EdgeModelFibreDisk
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceCarrierNoncompact
public import DifferentialGeometry.Geometry.Thurston.ConstantCurvatureAtlas

public section

set_option autoImplicit false

noncomputable section

open Bundle WithLp
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.Splitting

open DifferentialGeometry.Geometry.Collapse

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem exists_productChart_of_metricSplitting {N W : Type} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N] [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [SecondCountableTopology N] [MetricSpace W] {k : ℕ}
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) (((k : ℕ∞) : ℕ∞ω) + 1) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _))
    (hk : 2 ≤ (k : ℕ∞))
    (hnorm : ∀ (x : N) (v : TangentSpace 𝓘(ℝ, E3) x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x v v)))
    (hsec : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, E3) x), 0 ≤ G.sectionalCurvature x v w)
    (oN : ManifoldOrientation (𝓡 3) N 3) (e : N ≃ᵢ WithLp 2 (ℝ × W)) :
    ∃ (S : Type) (_ : MetricSpace S) (_ : ChartedSpace E2 S) (_ : IsManifold (𝓡 2) ∞ S)
      (ψ : S ≃ᵢ W) (κ : ContMDiffRiemannianMetric (𝓡 2) ((k + 1 : ℕ) : ℕ∞ω) E2
        (TangentSpace (𝓡 2) : S → Type _))
      (Θ : Diffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) (ℝ × S) N ((k + 2 : ℕ) : ℕ∞ω)),
      CompleteSpace S ∧ ConnectedSpace S ∧ Nonempty (ManifoldOrientation (𝓡 2) S 2) ∧
      (∀ (x : S) (v w : TangentSpace (𝓡 2) x), 0 ≤ κ.sectionalCurvature x v w) ∧
      (letI : RiemannianBundle (fun x : S => TangentSpace (𝓡 2) x) := ⟨κ.toRiemannianMetric⟩
       IsRiemannianManifold (𝓡 2) S ∧
         ∀ (x : S) (w : TangentSpace (𝓡 2) x),
           ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (κ.inner x w w))) ∧
      (∀ p : ℝ × S, e (Θ p) = WithLp.toLp 2 (p.1, ψ p.2)) ∧
      (∀ (p : ℝ × S) (v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p),
        G.inner (Θ p) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p v)
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p w) = v.1 * w.1 + κ.inner p.2 v.2 w.2) ∧
      ∀ (p : ℝ × S) (ℓ : ℝ), 0 < ℓ →
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p ((1 : ℝ), (0 : E2)) ∈
          G.finiteMinimizingDirectionsTo
            {e.symm (WithLp.toLp 2 ((e (Θ p)).fst + ℓ, (e (Θ p)).snd))} (Θ p) := by
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace G hk hnorm e
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one G hk hnorm e
  obtain ⟨S, mS, cS, iS, hc, hconn, ho, φ, hφ, hφs, -, ⟨ψ, hψ⟩, κ, hκ, hsecS, hR⟩ :=
    surfaceFactor_smoothCarrier_oriented_noncompact G hk hnorm hsec oN e
  obtain ⟨Θ, he, hpull, hvert⟩ :=
    exists_edgeCylinderProductChart_vertical G hk hnorm hsec e φ hφ hφs κ hκ
  refine ⟨S, mS, cS, iS, ψ, κ, Θ, hc, hconn, ho, hsecS, hR, fun p => ?_, hpull, hvert⟩
  rw [he, hψ]

theorem exists_productChart_verticalField_of_metricSplitting {N W : Type} [MetricSpace N]
    [ChartedSpace E3 N] [IsManifold 𝓘(ℝ, E3) ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N]
    [SecondCountableTopology N] [MetricSpace W] {k : ℕ}
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) (((k : ℕ∞) : ℕ∞ω) + 1) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _))
    (hk : 2 ≤ (k : ℕ∞))
    (hnorm : ∀ (x : N) (v : TangentSpace 𝓘(ℝ, E3) x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x v v)))
    (hsec : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, E3) x), 0 ≤ G.sectionalCurvature x v w)
    (oN : ManifoldOrientation (𝓡 3) N 3) (e : N ≃ᵢ WithLp 2 (ℝ × W)) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (V : ∀ y : N, TangentSpace 𝓘(ℝ, E3) y)
    (hVdir : ∀ y, G.finiteMinimizingDirectionsTo
      {e.symm (WithLp.toLp 2 ((e y).fst + ℓ, (e y).snd))} y = {V y}) :
    ∃ (S : Type) (_ : MetricSpace S) (_ : ChartedSpace E2 S) (_ : IsManifold (𝓡 2) ∞ S)
      (ψ : S ≃ᵢ W)
      (Θ : Diffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) (ℝ × S) N ((k + 2 : ℕ) : ℕ∞ω)),
      (∀ p : ℝ × S, e (Θ p) = WithLp.toLp 2 (p.1, ψ p.2)) ∧
      ∀ p : ℝ × S, mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p ((1 : ℝ), (0 : E2)) = V (Θ p) := by
  obtain ⟨S, mS, cS, iS, ψ, -, Θ, -, -, -, -, -, he, -, hvert⟩ :=
    exists_productChart_of_metricSplitting G hk hnorm hsec oN e
  exact ⟨S, mS, cS, iS, ψ, Θ, he, fun p =>
    mfderiv_edgeCylinder_eq_verticalField G e Θ (fun p => hvert p ℓ hℓ) V hVdir p⟩

end DifferentialGeometry.Geometry.Comparison.Splitting

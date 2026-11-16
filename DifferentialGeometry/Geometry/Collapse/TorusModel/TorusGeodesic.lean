module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Collapse.SublevelCore.ScaledMinimizingDirections
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.Euclidean
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts
public import DifferentialGeometry.Geometry.Geodesic.Naturality.LocalIsometry.Geodesic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem isGeodesic_euclidean_line (x v : E3) :
    IsGeodesic (I := 𝓘(ℝ, E3)) (euclideanMetric (E := E3)) (fun t : ℝ => x + t • v) := by
  intro t
  have hcl : chartLocalCurve (I := 𝓘(ℝ, E3)) (fun t : ℝ => x + t • v) t =
      fun s : ℝ => x + s • v := by
    funext s
    simp [chartLocalCurve_def]
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v s := fun s => by
    have h := ((hasDerivAt_id s).smul_const v).const_add x
    rwa [one_smul] at h
  have hder : deriv (fun s : ℝ => x + s • v) = fun _ => v := funext fun s => (hd s).deriv
  refine ⟨(hd t).continuousAt, v, 0, ?_, ?_, ?_, ?_⟩
  · rw [hcl]; exact hd t
  · filter_upwards with s
    rw [hcl]; exact (hd s).differentiableAt.hasDerivAt
  · rw [hcl, hder]; exact hasDerivAt_const t v
  · rw [DifferentialGeometry.Geometry.Connection.chartChristoffelContraction_euclideanMetric]
    simp

theorem isGeodesic_torPi_line (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {c : ℝ} (hc : 0 < c) (x v : E3) :
    IsGeodesic (I := 𝓘(ℝ, E3)) (scaleMetric c hc (DifferentialGeometry.FlatTorus.torMetric Λ))
      (fun t : ℝ => DifferentialGeometry.FlatTorus.torPi Λ (x + t • v)) := by
  have hE : IsGeodesic (I := 𝓘(ℝ, E3)) (scaleMetric c hc (euclideanMetric (E := E3)))
      (fun t : ℝ => x + t • v) :=
    (isGeodesic_scaleMetric_iff c hc).mpr (isGeodesic_euclidean_line x v)
  have hpres : ∀ (y : E3) (a b : TangentSpace 𝓘(ℝ, E3) y),
      (scaleMetric c hc (euclideanMetric (E := E3))).inner y a b =
        (scaleMetric c hc (DifferentialGeometry.FlatTorus.torMetric Λ)).inner (DifferentialGeometry.FlatTorus.torPi Λ y)
          (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) y a)
          (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) y b) := by
    intro y a b
    change c * (euclideanMetric (E := E3)).inner y a b =
      c * (DifferentialGeometry.FlatTorus.torMetric Λ).inner (DifferentialGeometry.FlatTorus.torPi Λ y)
        (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) y a)
        (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) y b)
    apply congrArg (fun r : ℝ => c * r)
    rw [← localPullMetric_inner (DifferentialGeometry.FlatTorus.torMetric Λ) (DifferentialGeometry.FlatTorus.torPi Λ)
      (DifferentialGeometry.FlatTorus.torPi_isLocalDiffeomorph Λ), DifferentialGeometry.FlatTorus.torMetric_localPull]
  have h := geoOn_map_localIso (I := 𝓘(ℝ, E3)) (J := 𝓘(ℝ, E3))
    (scaleMetric c hc (euclideanMetric (E := E3))) (scaleMetric c hc (DifferentialGeometry.FlatTorus.torMetric Λ))
    (DifferentialGeometry.FlatTorus.torPi_isLocalDiffeomorph Λ) hpres (γ := fun t : ℝ => x + t • v) (s := univ)
    isOpen_univ
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    (hE.isGeodesicOn univ)
  exact fun t => h t (mem_univ t)

end DifferentialGeometry.Geometry.Collapse

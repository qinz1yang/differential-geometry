module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedMaps
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.FiniteArcWindowCompactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Compactness.Foundations.NoncollapseInjectivity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.Bounds
public import DifferentialGeometry.Geometry.Metric.Convergence.Window.AllOrders
public import DifferentialGeometry.Analysis.Order.DiagonalSubsequence
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Subsequence
public import DifferentialGeometry.Topology.Order.Dense
public import DifferentialGeometry.Geometry.Metric.Convergence.Window.Ancient

@[expose] public section

noncomputable section
set_option autoImplicit false

universe u uE uH

namespace DifferentialGeometry
namespace Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}

namespace MetricInnerPullbackTendsto

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.MetricInnerPullbackTendsto.compSubseq
    {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    {Φ : Compactness.Foundations.PointedCGHMaps (I := I) X P subseq}
    {gInf : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      Real -> SmoothRiemannianMetric I P.M}
    (h : Compactness.Foundations.MetricInnerPullbackTendsto (I := I) Φ gInf)
    (φ : Nat -> Nat) (hφ : StrictMono φ) :
    Compactness.Foundations.MetricInnerPullbackTendsto (I := I) (Φ.compSubseq φ hφ) gInf := by
  intro t ht x v w
  refine Filter.Tendsto.congr' ?_ ((h t ht x v w).comp hφ.tendsto_atTop)
  filter_upwards with k
  rfl

end MetricInnerPullbackTendsto

namespace MetricPullbackTendsto

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.MetricPullbackTendsto.compSubseq
    {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) X.D}
    {subseq : Nat -> Nat}
    {Φ : Compactness.Foundations.PointedCGHMaps (I := I) X (L.atTime 0) subseq}
    (h : Compactness.Foundations.MetricPullbackTendsto (I := I) Φ)
    (φ : Nat -> Nat) (hφ : StrictMono φ) :
    Compactness.Foundations.MetricPullbackTendsto (I := I) (Φ.compSubseq φ hφ) :=
  Compactness.Foundations.MetricInnerPullbackTendsto.compSubseq (I := I) h φ hφ

end MetricPullbackTendsto

namespace MetricRicciPullbackTendsto

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.MetricRicciPullbackTendsto.compSubseq
    {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    {Φ : Compactness.Foundations.PointedCGHMaps (I := I) X P subseq}
    {gInf : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      Real -> SmoothRiemannianMetric I P.M}
    (h : Compactness.Foundations.MetricRicciPullbackTendsto (I := I) Φ gInf)
    (φ : Nat -> Nat) (hφ : StrictMono φ) :
    Compactness.Foundations.MetricRicciPullbackTendsto (I := I) (Φ.compSubseq φ hφ) gInf := by
  intro t ht x v w
  refine Filter.Tendsto.congr' ?_ ((h t ht x v w).comp hφ.tendsto_atTop)
  filter_upwards with k
  rfl

end MetricRicciPullbackTendsto

namespace RicciPullbackTendsto

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.RicciPullbackTendsto.compSubseq
    {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) X.D}
    {subseq : Nat -> Nat}
    {Φ : Compactness.Foundations.PointedCGHMaps (I := I) X (L.atTime 0) subseq}
    (h : Compactness.Foundations.RicciPullbackTendsto (I := I) Φ)
    (φ : Nat -> Nat) (hφ : StrictMono φ) :
    Compactness.Foundations.RicciPullbackTendsto (I := I) (Φ.compSubseq φ hφ) :=
  Compactness.Foundations.MetricRicciPullbackTendsto.compSubseq (I := I) h φ hφ

end RicciPullbackTendsto

namespace FunctionPullbackTendsto

end FunctionPullbackTendsto

namespace ScalarPullbackTendsto

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.ScalarPullbackTendsto.compSubseq
    {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) X.D}
    {subseq : Nat -> Nat}
    {Φ : Compactness.Foundations.PointedCGHMaps (I := I) X (L.atTime 0) subseq}
    (h : Compactness.Foundations.ScalarPullbackTendsto (I := I) Φ)
    (φ : Nat -> Nat) (hφ : StrictMono φ) :
    Compactness.Foundations.ScalarPullbackTendsto (I := I) (Φ.compSubseq φ hφ) := by
  intro t ht x
  refine Filter.Tendsto.congr' ?_ ((h t ht x).comp hφ.tendsto_atTop)
  filter_upwards with k
  rfl

end ScalarPullbackTendsto

namespace RicNormPullback

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.RicNormPullback.compSubseq
    {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) X.D}
    {subseq : Nat -> Nat}
    {Φ : Compactness.Foundations.PointedCGHMaps (I := I) X (L.atTime 0) subseq}
    (h : Compactness.Foundations.RicNormPullback (I := I) Φ)
    (φ : Nat -> Nat) (hφ : StrictMono φ) :
    Compactness.Foundations.RicNormPullback (I := I) (Φ.compSubseq φ hφ) := by
  intro t ht x
  refine Filter.Tendsto.congr' ?_ ((h t ht x).comp hφ.tendsto_atTop)
  filter_upwards with k
  rfl

end RicNormPullback

namespace SourceDomainMetricData

noncomputable def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomainMetricData.compSubseq
    {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    {Φ : Compactness.Foundations.PointedCGHMaps (I := I) X P subseq}
    (φ : Nat -> Nat) (hφ : StrictMono φ) (k : Nat)
    (D : Compactness.Foundations.SourceDomainMetricData (I := I) Φ (φ k)) :
    Compactness.Foundations.SourceDomainMetricData (I := I) (Φ.compSubseq φ hφ) k where
  topology := D.topology
  charted := D.charted
  t2 := D.t2
  smooth := D.smooth
  sigmaCompact := D.sigmaCompact
  limitMetric := D.limitMetric
  pullbackMetric := D.pullbackMetric
  referenceMetric := D.referenceMetric
  limitMetricFamily := D.limitMetricFamily
  compact_preimage := D.compact_preimage
  limit_inner := D.limit_inner
  pullback_inner := D.pullback_inner

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceDomainMetricData.compSubseq_derivNormSupOn
    {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    {Φ : Compactness.Foundations.PointedCGHMaps (I := I) X P subseq}
    (φ : Nat -> Nat) (hφ : StrictMono φ) (k : Nat)
    (D : Compactness.Foundations.SourceDomainMetricData (I := I) Φ (φ k)) (K : Set P.M) (p : Nat) (t : Real) :
    (Compactness.Foundations.SourceDomainMetricData.compSubseq (I := I) φ hφ k D).derivNormSupOn (I := I) K p t =
      D.derivNormSupOn (I := I) K p t := rfl

end SourceDomainMetricData

namespace SourceMetricConvergenceData

noncomputable def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceMetricConvergenceData.compSubseq
    {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    {Φ : Compactness.Foundations.PointedCGHMaps (I := I) X P subseq}
    (Cd : Compactness.Foundations.SourceMetricConvergenceData (I := I) Φ)
    (φ : Nat -> Nat) (hφ : StrictMono φ) :
    Compactness.Foundations.SourceMetricConvergenceData (I := I) (Φ.compSubseq φ hφ) where
  domain k := Compactness.Foundations.SourceDomainMetricData.compSubseq (I := I) φ hφ k (Cd.domain (φ k))
  converges := by
    intro K hK p t ht ε hε
    obtain ⟨k0, hk0⟩ := Cd.converges K hK p t ht ε hε
    refine ⟨k0, fun k hk => ?_⟩
    obtain ⟨hsrc, hconv⟩ := hk0 (φ k) (le_trans hk (hφ.id_le k))
    exact ⟨hsrc, hconv⟩

end SourceMetricConvergenceData

namespace SourceSpacetimeConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SourceSpacetimeConvergenceData.compSubseq
    {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    {Φ : Compactness.Foundations.PointedCGHMaps (I := I) X P subseq}
    {D : ∀ k : Nat, Compactness.Foundations.SourceDomainMetricData (I := I) Φ k}
    (Hst : Compactness.Foundations.SourceSpacetimeConvergenceData (I := I) Φ D)
    (φ : Nat -> Nat) (hφ : StrictMono φ) :
    Compactness.Foundations.SourceSpacetimeConvergenceData (I := I) (Φ.compSubseq φ hφ)
      (fun k => Compactness.Foundations.SourceDomainMetricData.compSubseq (I := I) φ hφ k (D (φ k))) where
  converges_on_windows := by
    intro K hK p a b hwin ε hε
    obtain ⟨k0, hk0⟩ := Hst.converges_on_windows K hK p a b hwin ε hε
    refine ⟨k0, fun k hk => ?_⟩
    obtain ⟨hsrc, hconv⟩ := hk0 (φ k) (le_trans hk (hφ.id_le k))
    exact ⟨hsrc, hconv⟩

end SourceSpacetimeConvergenceData

namespace PointedCGConverges

noncomputable def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGConverges.compSubseq
    {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) X.D}
    {subseq : Nat -> Nat}
    (C : Compactness.Foundations.PointedCGConverges (I := I) X L subseq)
    (φ : Nat -> Nat) (hφ : StrictMono φ) :
    Compactness.Foundations.PointedCGConverges (I := I) X L (subseq ∘ φ) where
  maps := C.maps.compSubseq φ hφ
  metrics := C.metrics.compSubseq φ hφ

end PointedCGConverges

namespace SmoothCGHConverges

noncomputable def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.SmoothCGHConverges.compSubseq
    {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) X.D}
    {subseq : Nat -> Nat}
    (h : Compactness.Foundations.SmoothCGHConverges (I := I) X L subseq)
    (φ : Nat -> Nat) (hφ : StrictMono φ) :
    Compactness.Foundations.SmoothCGHConverges (I := I) X L (subseq ∘ φ) where
  spatial := h.spatial.compSubseq φ hφ
  metric_converges := h.metric_converges.compSubseq φ hφ
  scalar_converges := h.scalar_converges.compSubseq φ hφ
  ricci_converges := h.ricci_converges.compSubseq φ hφ
  ricciNorm_converges := h.ricciNorm_converges.compSubseq φ hφ
  spacetime := h.spacetime.compSubseq φ hφ

end SmoothCGHConverges

end Geometry.Flow.RicciFlow.Perelman.KappaSolutions
end DifferentialGeometry

end

noncomputable section
set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable [NeZero (Module.finrank Real E)]

structure FiniteArcInjectivityEstimates
    (X : FiniteArcFlowSeq.{u, uE, uH} (I := I)) where
  radius : Real
  radius_pos : 0 < radius
  bound : ∀ k : Nat, DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.HasInjRadiusAt (I := I) ((X.term k).atTime (I := I) 0)
    ((X.term k).atTime (I := I) 0).basepoint radius

omit [I.Boundaryless] [NeZero (Module.finrank Real E)] in
theorem finiteArcEstimates_tail (X : FiniteArcFlowSeq.{u, uE, uH} (I := I))
    (hes : FiniteArcEstimates X) (N : Nat) : FiniteArcEstimates (X.tail N) where
  complete := fun k t ht => hes.complete (k + N) t ht
  curvature := fun A hA => by
    obtain ⟨C, hC, hb⟩ := hes.curvature A hA
    exact ⟨C, hC, fun k t ht x => hb (k + N) t ht x⟩
  connected := fun k => hes.connected (k + N)

noncomputable def finiteArcInjectivityEstimatesTail (X : FiniteArcFlowSeq.{u, uE, uH} (I := I))
    (h : FiniteArcInjectivityEstimates X) (N : Nat) :
    FiniteArcInjectivityEstimates (X.tail N) :=
  ⟨h.radius, h.radius_pos, fun k => h.bound (k + N)⟩

noncomputable def windowCompactnessEstimatesInjectivityOfFiniteArcInjectivityEstimates
    (X : FiniteArcFlowSeq.{u, uE, uH} (I := I)) (h : FiniteArcInjectivityEstimates X)
    (A : Real) (hA : 0 < A) (hcov : ∀ k : Nat, A ≤ X.horizon k) :
    FlowScaleInjectivityBound (I := I) (X.window A hA hcov) :=
  ⟨h.radius, h.radius_pos, fun k => h.bound k⟩

noncomputable def finiteArcInjectivityEstimatesOfWindowCompactnessEstimatesInjectivity
    (X : FiniteArcFlowSeq.{u, uE, uH} (I := I)) (A : Real) (hA : 0 < A)
    (hcov : ∀ k : Nat, A ≤ X.horizon k)
    (h : FlowScaleInjectivityBound (I := I) (X.window A hA hcov)) :
    FiniteArcInjectivityEstimates X :=
  ⟨h.ρ, h.pos, fun k => h.bound k⟩

theorem nonempty_finiteArcInjectivityEstimates_iff_windowCompactnessEstimates_injectivity
    (X : FiniteArcFlowSeq.{u, uE, uH} (I := I)) (A : Real) (hA : 0 < A)
    (hcov : ∀ k : Nat, A ≤ X.horizon k) :
    Nonempty (FiniteArcInjectivityEstimates X) ↔
      Nonempty (FlowScaleInjectivityBound (I := I) (X.window A hA hcov)) :=
  ⟨fun h => ⟨windowCompactnessEstimatesInjectivityOfFiniteArcInjectivityEstimates X
      h.some A hA hcov⟩,
    fun h => ⟨finiteArcInjectivityEstimatesOfWindowCompactnessEstimatesInjectivity X
      A hA hcov h.some⟩⟩

noncomputable def finiteArcInjectivityEstimatesOfFlowInjOfVol
    (X : FiniteArcFlowSeq.{u, uE, uH} (I := I)) (A : Real) (hA : 0 < A)
    (hcov : ∀ k : Nat, A ≤ X.horizon k)
    (hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.SeqMetricComplete (I := I) ((X.window A hA hcov).atZero (I := I)))
    (hconn : ∀ i : Nat,
      letI : TopologicalSpace (((X.window A hA hcov).atZero (I := I)).obj i).M :=
        (((X.window A hA hcov).atZero (I := I)).obj i).topology
      ConnectedSpace (((X.window A hA hcov).atZero (I := I)).obj i).M)
    (hgeom : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.SeqBoundedGeometry (I := I) ((X.window A hA hcov).atZero (I := I)))
    (V : FlowNoncollapsingScale (I := I) (X.window A hA hcov))
    (hvol : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Compactness.Foundations.IsFlowNoncollapsingScaleBound (I := I) V) :
    FiniteArcInjectivityEstimates X :=
  finiteArcInjectivityEstimatesOfWindowCompactnessEstimatesInjectivity X A hA hcov
    (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Compactness.Foundations.flowInjOfVol (I := I) (X.window A hA hcov) hcomplete hconn hgeom V hvol)

noncomputable def windowCompactnessEstimatesOfFiniteArcEstimates
    (X : FiniteArcFlowSeq.{u, uE, uH} (I := I)) (hes : FiniteArcEstimates X)
    (hinj : FiniteArcInjectivityEstimates X) (A : Real) (hA : 0 < A)
    (hcov : ∀ k : Nat, A ≤ X.horizon k) :
    WindowCompactnessEstimates X A hA hcov where
  complete := windowCompactnessEstimates_complete_of_finiteArcEstimates X hes A hA hcov
  curvature := windowCompactnessEstimates_curvature_of_finiteArcEstimates X hes A hA hcov
  injectivity :=
    windowCompactnessEstimatesInjectivityOfFiniteArcInjectivityEstimates X hinj A hA hcov
  connected := windowCompactnessEstimates_connected_of_finiteArcEstimates X hes A hA hcov

structure WindowCompactnessFrontier (X : FiniteArcFlowSeq.{u, uE, uH} (I := I))
    (hT : Tendsto X.horizon atTop atTop) : Prop where
  compact : ∀ (m : Nat) (φ : Nat → Nat), StrictMono φ →
    WindowCompactnessEstimates (X.tail (X.windowShift hT m)) (windowHorizon m)
      (windowHorizon_pos m) (fun k => X.le_horizon_add_windowShift hT m k) →
    ∃ ψ : Nat → Nat, StrictMono ψ ∧ X.WindowConverges hT m (φ ∘ ψ)

theorem windowCompactnessFrontier_of_finiteArcWindowCompactnessInput
    (X : FiniteArcFlowSeq.{u, uE, uH} (I := I))
    (hT : Tendsto X.horizon atTop atTop) (h : FiniteArcWindowCompactnessInput X hT) :
    WindowCompactnessFrontier X hT where
  compact := fun m φ hφ _ => h m φ hφ

noncomputable def windowCompactnessEstimatesWindowOfFiniteArcEstimates
    (X : FiniteArcFlowSeq.{u, uE, uH} (I := I))
    (hT : Tendsto X.horizon atTop atTop) (hes : FiniteArcEstimates X)
    (hinj : FiniteArcInjectivityEstimates X) (m : Nat) :
    WindowCompactnessEstimates (X.tail (X.windowShift hT m)) (windowHorizon m)
      (windowHorizon_pos m) (fun k => X.le_horizon_add_windowShift hT m k) :=
  windowCompactnessEstimatesOfFiniteArcEstimates (X.tail (X.windowShift hT m))
    (finiteArcEstimates_tail X hes (X.windowShift hT m))
    (finiteArcInjectivityEstimatesTail X hinj (X.windowShift hT m))
    (windowHorizon m) (windowHorizon_pos m) (fun k => X.le_horizon_add_windowShift hT m k)

theorem finiteArcWindowCompactnessInput_of_windowCompactnessEstimates
    (X : FiniteArcFlowSeq.{u, uE, uH} (I := I))
    (hT : Tendsto X.horizon atTop atTop) (hfrontier : WindowCompactnessFrontier X hT)
    (hest : ∀ m : Nat, WindowCompactnessEstimates (X.tail (X.windowShift hT m))
      (windowHorizon m) (windowHorizon_pos m)
      (fun k => X.le_horizon_add_windowShift hT m k)) :
    FiniteArcWindowCompactnessInput X hT :=
  fun m φ hφ => hfrontier.compact m φ hφ (hest m)

theorem finiteArcWindowCompactnessInput_of_finiteArcEstimates
    (X : FiniteArcFlowSeq.{u, uE, uH} (I := I))
    (hT : Tendsto X.horizon atTop atTop) (hfrontier : WindowCompactnessFrontier X hT)
    (hes : FiniteArcEstimates X) (hinj : FiniteArcInjectivityEstimates X) :
    FiniteArcWindowCompactnessInput X hT :=
  finiteArcWindowCompactnessInput_of_windowCompactnessEstimates X hT hfrontier
    (fun m => windowCompactnessEstimatesWindowOfFiniteArcEstimates X hT hes hinj m)

theorem exists_strictMono_forall_shift_windowConverges_of_finiteArcEstimates
    (X : FiniteArcFlowSeq.{u, uE, uH} (I := I))
    (hT : Tendsto X.horizon atTop atTop) (hfrontier : WindowCompactnessFrontier X hT)
    (hes : FiniteArcEstimates X) (hinj : FiniteArcInjectivityEstimates X) :
    ∃ φ : Nat → Nat, StrictMono φ ∧
      ∀ m : Nat, X.WindowConverges hT m (fun k => φ (m + k)) :=
  exists_strictMono_forall_shift_windowConverges X hT
    (finiteArcWindowCompactnessInput_of_finiteArcEstimates X hT hfrontier hes hinj)
    (fun _ _ ψ _ hψ hconv => ⟨(Classical.choice hconv).compSubseq ψ hψ⟩)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

noncomputable section
set_option autoImplicit false

namespace DifferentialGeometry
namespace Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M]

structure AncientMetricInput
    (gSeq : Nat → Real → SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M) : Prop where
  lipschitz_in_time : ∀ (n : Nat) (K : Set M), IsCompact K → ∀ p : Nat,
    ∃ L : Real, 0 ≤ L ∧
      ∀ (k : Nat) (s : Real), s ∈ Set.Icc (-(n : Real)) 0 →
        ∀ t : Real, t ∈ Set.Icc (-(n : Real)) 0 → ∀ a : Nat, a ≤ p →
          ∀ x : M, x ∈ K →
            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a (gSeq k s) (gSeq k t) gRef x ≤ L * |s - t|
  covariant_derivative_bounds :
    ∀ (ρ : Nat → Nat), StrictMono ρ → ∀ t : Real, t ≤ 0 →
      ∀ q : Nat, ∀ K : Set M, IsCompact K → ∃ C : Real, ∀ k : Nat, ∀ z : M, z ∈ K →
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q (gSeq (ρ k) t) gRef z ≤ C
  local_lower_bound : ∀ (ρ : Nat → Nat), StrictMono ρ → ∀ t : Real, t ≤ 0 →
    ∃ c : Real, 0 < c ∧ ∀ (k : Nat) (x : M) (v : TangentSpace I x),
      c * gRef.inner x v v ≤ (gSeq (ρ k) t).inner x v v

theorem nonempty_ancientMetricSubsequence
    [I.Boundaryless] [IsManifold I 1 M] [SigmaCompactSpace M] [WeaklyLocallyCompactSpace M]
    (gSeq : Nat → Real → SmoothRiemannianMetric I M) (gRef : SmoothRiemannianMetric I M)
    (hne : Nonempty M) (h : AncientMetricInput (I := I) gSeq gRef) :
    Nonempty (DifferentialGeometry.Geometry.Metric.Convergence.Window.AncientMetricSubsequence (I := I) gSeq gRef) := by
  obtain ⟨φ, hφ, gInf, hconv⟩ :=
    DifferentialGeometry.Geometry.Metric.Convergence.Window.exists_ancient_locally_uniform_subsequence (I := I) hne gSeq gRef
      h.lipschitz_in_time h.covariant_derivative_bounds h.local_lower_bound
  exact ⟨{ subseq := φ, strictMono := hφ, limit := gInf, converges := hconv }⟩

theorem ancientMetricInput_const (gRef : SmoothRiemannianMetric I M) :
    AncientMetricInput (I := I) (fun _ _ => gRef) gRef where
  lipschitz_in_time := by
    intro n K hK p
    exact ⟨0, le_rfl, fun k s hs t ht a ha x hx => by
      rw [zero_mul, DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.metricDerivNorm_self]⟩
  covariant_derivative_bounds := by
    intro ρ hρ t ht q K hK
    obtain ⟨C, hC⟩ := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivNorm_bddOn (I := I) hK q gRef gRef
    exact ⟨C, fun k z hz => hC z hz⟩
  local_lower_bound := by
    intro ρ hρ t ht
    exact ⟨1, one_pos, fun k x v => by rw [one_mul]⟩

end Geometry.Flow.RicciFlow.Perelman.KappaSolutions
end DifferentialGeometry

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

section SameManifold

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [T2Space M] [SigmaCompactSpace M]

structure SameManifoldFlowSeq (I : ModelWithCorners Real E H) (M : Type u)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold I 1 M]
    [T2Space M] where
  horizon : Nat → Real
  horizon_pos : ∀ n : Nat, 0 < horizon n
  basepoint : Nat → M
  [t2TangentBundle : T2Space (TangentBundle I M)]
  solution : (n : Nat) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)
  isSolution : ∀ n : Nat, IsSolutionOn (I := I) (solution n) (arcInterval (horizon n))

namespace SameManifoldFlowSeq

noncomputable def toFiniteArcFlowSeq (Y : SameManifoldFlowSeq I M) :
    FiniteArcFlowSeq.{u, uE, uH} (I := I) where
  horizon := Y.horizon
  horizon_pos := Y.horizon_pos
  term n :=
    letI : T2Space (TangentBundle I M) := Y.t2TangentBundle
    { M := M
      basepoint := Y.basepoint n
      S := Y.solution n
      isSolution := Y.isSolution n }

@[simp] theorem toFiniteArcFlowSeq_horizon (Y : SameManifoldFlowSeq I M) :
    Y.toFiniteArcFlowSeq.horizon = Y.horizon := rfl

@[simp] theorem toFiniteArcFlowSeq_term_basepoint (Y : SameManifoldFlowSeq I M) (n : Nat) :
    (Y.toFiniteArcFlowSeq.term n).basepoint = Y.basepoint n := rfl

@[simp] theorem toFiniteArcFlowSeq_term_atTime_metric (Y : SameManifoldFlowSeq I M)
    (n : Nat) (t : Real) :
    ((Y.toFiniteArcFlowSeq.term n).atTime (I := I) t).metric =
      (Y.solution n).metric t := rfl

noncomputable def metricFamily (Y : SameManifoldFlowSeq I M) :
    Nat → Real → SmoothRiemannianMetric I M :=
  fun n t => (Y.solution n).metric t

omit [SigmaCompactSpace M] in
@[simp] theorem metricFamily_apply (Y : SameManifoldFlowSeq I M) (n : Nat) (t : Real) :
    Y.metricFamily n t = (Y.solution n).metric t := rfl

noncomputable def windowMetricFamily (Y : SameManifoldFlowSeq I M) (N : Nat) :
    Nat → Real → SmoothRiemannianMetric I M :=
  fun k t => Y.metricFamily (k + N) t

omit [SigmaCompactSpace M] in
@[simp] theorem windowMetricFamily_apply (Y : SameManifoldFlowSeq I M) (N k : Nat) (t : Real) :
    Y.windowMetricFamily N k t = Y.metricFamily (k + N) t := rfl

@[simp] theorem windowSeq_term_atTime_metric (Y : SameManifoldFlowSeq I M)
    (hT : Tendsto Y.horizon atTop atTop) (m : Nat) (k : Nat) (t : Real) :
    (((Y.toFiniteArcFlowSeq.windowSeq hT m).term k).atTime (I := I) t).metric =
      Y.windowMetricFamily (Y.toFiniteArcFlowSeq.windowShift hT m) k t := rfl

end SameManifoldFlowSeq

end SameManifold

section Window

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable [NeZero (Module.finrank Real E)]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [T2Space M] [SigmaCompactSpace M]

def SameManifoldWindowCompactness (Y : SameManifoldFlowSeq.{u, uE, uH} I M)
    (hT : Tendsto Y.horizon atTop atTop) : Prop :=
  ∀ (m : Nat) (φ : Nat → Nat), StrictMono φ →
    WindowCompactnessEstimates (Y.toFiniteArcFlowSeq.tail
        (Y.toFiniteArcFlowSeq.windowShift hT m))
      (windowHorizon m) (windowHorizon_pos m)
      (fun k => Y.toFiniteArcFlowSeq.le_horizon_add_windowShift hT m k) →
    ∃ ψ : Nat → Nat, StrictMono ψ ∧
      Y.toFiniteArcFlowSeq.WindowConverges hT m (φ ∘ ψ)

omit [NeZero (Module.finrank Real E)] in
theorem SameManifoldFlowSeq.nonempty_ancientMetricSubsequence [WeaklyLocallyCompactSpace M]
    (Y : SameManifoldFlowSeq.{u, uE, uH} I M) (gRef : SmoothRiemannianMetric I M)
    (hne : Nonempty M) (h : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientMetricInput (I := I) Y.metricFamily gRef) :
    Nonempty (DifferentialGeometry.Geometry.Metric.Convergence.Window.AncientMetricSubsequence (I := I) Y.metricFamily gRef) :=
  DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.nonempty_ancientMetricSubsequence
    (I := I) Y.metricFamily gRef hne h

theorem sameManifoldWindowCompactness_of_finiteArcWindowCompactnessInput
    (Y : SameManifoldFlowSeq.{u, uE, uH} I M) (hT : Tendsto Y.horizon atTop atTop)
    (h : FiniteArcWindowCompactnessInput Y.toFiniteArcFlowSeq hT) :
    SameManifoldWindowCompactness Y hT :=
  fun m φ hφ _ => h m φ hφ

theorem sameManifoldWindowCompactness_of_windowCompactnessFrontier
    (Y : SameManifoldFlowSeq.{u, uE, uH} I M) (hT : Tendsto Y.horizon atTop atTop)
    (hfrontier : WindowCompactnessFrontier Y.toFiniteArcFlowSeq hT) :
    SameManifoldWindowCompactness Y hT :=
  fun m φ hφ hest => hfrontier.compact m φ hφ hest

end Window

section SubsequenceClosure

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}

theorem FiniteArcFlowSeq.windowConverges_subseqClosure
    (X : FiniteArcFlowSeq.{u, uE, uH} (I := I))
    (hT : Tendsto X.horizon atTop atTop) :
    ∀ (_m : Nat) (_φ _ψ : Nat → Nat)
      (_L : PointedFlowData.{u, uE, uH} (I := I) (arcInterval (windowHorizon _m))),
      StrictMono _ψ →
      Nonempty (SmoothCGHConverges (I := I) (X.windowSeq hT _m) _L _φ) →
      Nonempty (SmoothCGHConverges (I := I) (X.windowSeq hT _m) _L (_φ ∘ _ψ)) :=
  fun _m _φ _ψ _L hψ hconv => ⟨(Classical.choice hconv).compSubseq _ψ hψ⟩

theorem FiniteArcFlowSeq.windowConverges_compSubseq
    (X : FiniteArcFlowSeq.{u, uE, uH} (I := I))
    (hT : Tendsto X.horizon atTop atTop) {m : Nat} {ρ σ : Nat → Nat}
    (h : X.WindowConverges hT m ρ) (hσ : StrictMono σ) :
    X.WindowConverges hT m (ρ ∘ σ) := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L, ⟨(Classical.choice hL).compSubseq σ hσ⟩⟩

end SubsequenceClosure

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

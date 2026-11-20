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
namespace CheegerGromovCompactness

open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}

namespace MetricInnerPullbackTendsto

theorem compSubseq
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    {Φ : PointedCGHMaps (I := I) X P subseq}
    {gInf : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      Real -> SmoothRiemannianMetric I P.M}
    (h : MetricInnerPullbackTendsto (I := I) Φ gInf)
    (φ : Nat -> Nat) (hφ : StrictMono φ) :
    MetricInnerPullbackTendsto (I := I) (Φ.compSubseq φ hφ) gInf := by
  intro t ht x v w
  refine Filter.Tendsto.congr' ?_ ((h t ht x v w).comp hφ.tendsto_atTop)
  filter_upwards with k
  rfl

theorem limit_unique
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    {Φ : PointedCGHMaps (I := I) X P subseq}
    {g₁ g₂ : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      Real -> SmoothRiemannianMetric I P.M}
    (h₁ : MetricInnerPullbackTendsto (I := I) Φ g₁)
    (h₂ : MetricInnerPullbackTendsto (I := I) Φ g₂) :
    ∀ t : Real, t ∈ X.D.carrier -> g₁ t = g₂ t := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : IsManifold I ∞ P.M := P.smooth
  intro t ht
  refine SmoothRiemannianMetric.ext_inner (fun x v w => ?_)
  exact tendsto_nhds_unique (h₁ t ht x v w) (h₂ t ht x v w)

end MetricInnerPullbackTendsto

namespace MetricPullbackTendsto

theorem compSubseq
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D}
    {subseq : Nat -> Nat}
    {Φ : PointedCGHMaps (I := I) X (L.atTime 0) subseq}
    (h : MetricPullbackTendsto (I := I) Φ)
    (φ : Nat -> Nat) (hφ : StrictMono φ) :
    MetricPullbackTendsto (I := I) (Φ.compSubseq φ hφ) :=
  MetricInnerPullbackTendsto.compSubseq (I := I) h φ hφ

end MetricPullbackTendsto

namespace MetricRicciPullbackTendsto

theorem compSubseq
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    {Φ : PointedCGHMaps (I := I) X P subseq}
    {gInf : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      Real -> SmoothRiemannianMetric I P.M}
    (h : MetricRicciPullbackTendsto (I := I) Φ gInf)
    (φ : Nat -> Nat) (hφ : StrictMono φ) :
    MetricRicciPullbackTendsto (I := I) (Φ.compSubseq φ hφ) gInf := by
  intro t ht x v w
  refine Filter.Tendsto.congr' ?_ ((h t ht x v w).comp hφ.tendsto_atTop)
  filter_upwards with k
  rfl

theorem limit_unique
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    {Φ : PointedCGHMaps (I := I) X P subseq}
    {g₁ g₂ : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      Real -> SmoothRiemannianMetric I P.M}
    (h₁ : MetricRicciPullbackTendsto (I := I) Φ g₁)
    (h₂ : MetricRicciPullbackTendsto (I := I) Φ g₂) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    ∀ t : Real, t ∈ X.D.carrier -> ∀ (x : P.M) (v w : TangentSpace I x),
      Geometry.Curvature.metricRicciAt (I := I) (g₁ t) x
        (Geometry.Curvature.vec2 v w) =
      Geometry.Curvature.metricRicciAt (I := I) (g₂ t) x
        (Geometry.Curvature.vec2 v w) := by
  intro t ht x v w
  exact tendsto_nhds_unique (h₁ t ht x v w) (h₂ t ht x v w)

end MetricRicciPullbackTendsto

namespace RicciPullbackTendsto

theorem compSubseq
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D}
    {subseq : Nat -> Nat}
    {Φ : PointedCGHMaps (I := I) X (L.atTime 0) subseq}
    (h : RicciPullbackTendsto (I := I) Φ)
    (φ : Nat -> Nat) (hφ : StrictMono φ) :
    RicciPullbackTendsto (I := I) (Φ.compSubseq φ hφ) :=
  MetricRicciPullbackTendsto.compSubseq (I := I) h φ hφ

end RicciPullbackTendsto

namespace FunctionPullbackTendsto

theorem limit_unique
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    {Φ : PointedCGHMaps (I := I) X P subseq}
    {uSeq : ∀ k : Nat, Real -> (X.term (subseq k)).M -> Real}
    {u₁ u₂ : Real -> P.M -> Real}
    (h₁ : FunctionPullbackTendsto (I := I) Φ uSeq u₁)
    (h₂ : FunctionPullbackTendsto (I := I) Φ uSeq u₂) :
    ∀ t : Real, t ∈ X.D.carrier -> ∀ x : P.M, u₁ t x = u₂ t x := by
  intro t ht x
  exact tendsto_nhds_unique (h₁ t ht x) (h₂ t ht x)

end FunctionPullbackTendsto

namespace ScalarPullbackTendsto

theorem compSubseq
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D}
    {subseq : Nat -> Nat}
    {Φ : PointedCGHMaps (I := I) X (L.atTime 0) subseq}
    (h : ScalarPullbackTendsto (I := I) Φ)
    (φ : Nat -> Nat) (hφ : StrictMono φ) :
    ScalarPullbackTendsto (I := I) (Φ.compSubseq φ hφ) := by
  intro t ht x
  refine Filter.Tendsto.congr' ?_ ((h t ht x).comp hφ.tendsto_atTop)
  filter_upwards with k
  rfl

end ScalarPullbackTendsto

namespace RicNormPullback

theorem compSubseq
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D}
    {subseq : Nat -> Nat}
    {Φ : PointedCGHMaps (I := I) X (L.atTime 0) subseq}
    (h : RicNormPullback (I := I) Φ)
    (φ : Nat -> Nat) (hφ : StrictMono φ) :
    RicNormPullback (I := I) (Φ.compSubseq φ hφ) := by
  intro t ht x
  refine Filter.Tendsto.congr' ?_ ((h t ht x).comp hφ.tendsto_atTop)
  filter_upwards with k
  rfl

end RicNormPullback

namespace SourceDomainMetricData

noncomputable def compSubseq
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    {Φ : PointedCGHMaps (I := I) X P subseq}
    (φ : Nat -> Nat) (hφ : StrictMono φ) (k : Nat)
    (D : SourceDomainMetricData (I := I) Φ (φ k)) :
    SourceDomainMetricData (I := I) (Φ.compSubseq φ hφ) k where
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

theorem compSubseq_derivNormSupOn
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    {Φ : PointedCGHMaps (I := I) X P subseq}
    (φ : Nat -> Nat) (hφ : StrictMono φ) (k : Nat)
    (D : SourceDomainMetricData (I := I) Φ (φ k)) (K : Set P.M) (p : Nat) (t : Real) :
    (compSubseq (I := I) φ hφ k D).derivNormSupOn (I := I) K p t =
      D.derivNormSupOn (I := I) K p t := rfl

end SourceDomainMetricData

namespace SourceMetricConvergenceData

noncomputable def compSubseq
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    {Φ : PointedCGHMaps (I := I) X P subseq}
    (Cd : SourceMetricConvergenceData (I := I) Φ)
    (φ : Nat -> Nat) (hφ : StrictMono φ) :
    SourceMetricConvergenceData (I := I) (Φ.compSubseq φ hφ) where
  domain k := SourceDomainMetricData.compSubseq (I := I) φ hφ k (Cd.domain (φ k))
  converges := by
    intro K hK p t ht ε hε
    obtain ⟨k0, hk0⟩ := Cd.converges K hK p t ht ε hε
    refine ⟨k0, fun k hk => ?_⟩
    obtain ⟨hsrc, hconv⟩ := hk0 (φ k) (le_trans hk (hφ.id_le k))
    exact ⟨hsrc, hconv⟩

end SourceMetricConvergenceData

namespace SourceSpacetimeConvergenceData

theorem compSubseq
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    {Φ : PointedCGHMaps (I := I) X P subseq}
    {D : ∀ k : Nat, SourceDomainMetricData (I := I) Φ k}
    (Hst : SourceSpacetimeConvergenceData (I := I) Φ D)
    (φ : Nat -> Nat) (hφ : StrictMono φ) :
    SourceSpacetimeConvergenceData (I := I) (Φ.compSubseq φ hφ)
      (fun k => SourceDomainMetricData.compSubseq (I := I) φ hφ k (D (φ k))) where
  converges_on_windows := by
    intro K hK p a b hwin ε hε
    obtain ⟨k0, hk0⟩ := Hst.converges_on_windows K hK p a b hwin ε hε
    refine ⟨k0, fun k hk => ?_⟩
    obtain ⟨hsrc, hconv⟩ := hk0 (φ k) (le_trans hk (hφ.id_le k))
    exact ⟨hsrc, hconv⟩

end SourceSpacetimeConvergenceData

namespace PointedCGConverges

noncomputable def compSubseq
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D}
    {subseq : Nat -> Nat}
    (C : PointedCGConverges (I := I) X L subseq)
    (φ : Nat -> Nat) (hφ : StrictMono φ) :
    PointedCGConverges (I := I) X L (subseq ∘ φ) where
  maps := C.maps.compSubseq φ hφ
  metrics := C.metrics.compSubseq φ hφ

end PointedCGConverges

namespace SmoothCGHConverges

noncomputable def compSubseq
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D}
    {subseq : Nat -> Nat}
    (h : SmoothCGHConverges (I := I) X L subseq)
    (φ : Nat -> Nat) (hφ : StrictMono φ) :
    SmoothCGHConverges (I := I) X L (subseq ∘ φ) where
  spatial := h.spatial.compSubseq φ hφ
  metric_converges := h.metric_converges.compSubseq φ hφ
  scalar_converges := h.scalar_converges.compSubseq φ hφ
  ricci_converges := h.ricci_converges.compSubseq φ hφ
  ricciNorm_converges := h.ricciNorm_converges.compSubseq φ hφ
  spacetime := h.spacetime.compSubseq φ hφ

end SmoothCGHConverges

end CheegerGromovCompactness
end DifferentialGeometry

end

noncomputable section
set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter
open DifferentialGeometry.CheegerGromovCompactness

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
  bound : ∀ k : Nat, HasInjRadiusAt (I := I) ((X.term k).atTime (I := I) 0)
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
    (hcomplete : SeqMetricComplete (I := I) ((X.window A hA hcov).atZero (I := I)))
    (hconn : ∀ i : Nat,
      letI : TopologicalSpace (((X.window A hA hcov).atZero (I := I)).obj i).M :=
        (((X.window A hA hcov).atZero (I := I)).obj i).topology
      ConnectedSpace (((X.window A hA hcov).atZero (I := I)).obj i).M)
    (hgeom : SeqBoundedGeometry (I := I) ((X.window A hA hcov).atZero (I := I)))
    (V : FlowNoncollapsingScale (I := I) (X.window A hA hcov))
    (hvol : IsFlowNoncollapsingScaleBound (I := I) V) :
    FiniteArcInjectivityEstimates X :=
  finiteArcInjectivityEstimatesOfWindowCompactnessEstimatesInjectivity X A hA hcov
    (flowInjOfVol (I := I) (X.window A hA hcov) hcomplete hconn hgeom V hvol)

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
namespace CheegerGromovCompactness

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
            metricDerivNorm (I := I) a (gSeq k s) (gSeq k t) gRef x ≤ L * |s - t|
  covariant_derivative_bounds :
    ∀ (ρ : Nat → Nat), StrictMono ρ → ∀ t : Real, t ≤ 0 →
      ∀ q : Nat, ∀ K : Set M, IsCompact K → ∃ C : Real, ∀ k : Nat, ∀ z : M, z ∈ K →
        metricCovDerivNorm (I := I) q (gSeq (ρ k) t) gRef z ≤ C
  local_lower_bound : ∀ (ρ : Nat → Nat), StrictMono ρ → ∀ t : Real, t ≤ 0 →
    ∃ c : Real, 0 < c ∧ ∀ (k : Nat) (x : M) (v : TangentSpace I x),
      c * gRef.inner x v v ≤ (gSeq (ρ k) t).inner x v v

structure AncientMetricSubsequence
    (gSeq : Nat → Real → SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M) where
  subseq : Nat → Nat
  strictMono : StrictMono subseq
  limit : Real → SmoothRiemannianMetric I M
  converges : ∀ (n : Nat) (K : Set M), IsCompact K → ∀ (p : Nat) (ε : Real), 0 < ε →
    ∃ k0 : Nat, ∀ k : Nat, k0 ≤ k → ∀ t : Real, t ∈ Set.Icc (-(n : Real)) 0 →
      metricDerivNormSupOn (I := I) K p (gSeq (subseq k) t) (limit t) gRef < ε

namespace AncientMetricSubsequence

noncomputable def comp {gSeq : Nat → Real → SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M}
    (h : AncientMetricSubsequence (I := I) gSeq gRef) (ψ : Nat → Nat) (hψ : StrictMono ψ) :
    AncientMetricSubsequence (I := I) gSeq gRef where
  subseq := h.subseq ∘ ψ
  strictMono := h.strictMono.comp hψ
  limit := h.limit
  converges := by
    intro n K hK p ε hε
    obtain ⟨k0, hk0⟩ := h.converges n K hK p ε hε
    exact ⟨k0, fun k hk t ht => hk0 (ψ k) (le_trans hk (hψ.id_le k)) t ht⟩

end AncientMetricSubsequence

theorem nonempty_ancientMetricSubsequence
    [I.Boundaryless] [IsManifold I 1 M] [SigmaCompactSpace M] [WeaklyLocallyCompactSpace M]
    (gSeq : Nat → Real → SmoothRiemannianMetric I M) (gRef : SmoothRiemannianMetric I M)
    (hne : Nonempty M) (h : AncientMetricInput (I := I) gSeq gRef) :
    Nonempty (AncientMetricSubsequence (I := I) gSeq gRef) := by
  obtain ⟨φ, hφ, gInf, hconv⟩ :=
    exists_ancient_locally_uniform_subsequence (I := I) hne gSeq gRef
      h.lipschitz_in_time h.covariant_derivative_bounds h.local_lower_bound
  exact ⟨{ subseq := φ, strictMono := hφ, limit := gInf, converges := hconv }⟩

theorem ancientMetricInput_const (gRef : SmoothRiemannianMetric I M) :
    AncientMetricInput (I := I) (fun _ _ => gRef) gRef where
  lipschitz_in_time := by
    intro n K hK p
    exact ⟨0, le_rfl, fun k s hs t ht a ha x hx => by
      rw [zero_mul, metricDerivNorm_self]⟩
  covariant_derivative_bounds := by
    intro ρ hρ t ht q K hK
    obtain ⟨C, hC⟩ := metricCovDerivNorm_bddOn (I := I) hK q gRef gRef
    exact ⟨C, fun k z hz => hC z hz⟩
  local_lower_bound := by
    intro ρ hρ t ht
    exact ⟨1, one_pos, fun k x v => by rw [one_mul]⟩

theorem nonempty_ancientMetricSubsequence_const (gRef : SmoothRiemannianMetric I M)
    [I.Boundaryless] [IsManifold I 1 M] [SigmaCompactSpace M] [WeaklyLocallyCompactSpace M]
    (hne : Nonempty M) :
    Nonempty (AncientMetricSubsequence (I := I) (fun _ _ => gRef) gRef) :=
  nonempty_ancientMetricSubsequence (I := I) (fun _ _ => gRef) gRef hne
    (ancientMetricInput_const (I := I) gRef)

end CheegerGromovCompactness
end DifferentialGeometry

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter
open DifferentialGeometry.CheegerGromovCompactness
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
    [T2Space M] [SigmaCompactSpace M] where
  horizon : Nat → Real
  horizon_pos : ∀ n : Nat, 0 < horizon n
  basepoint : Nat → M
  [t2TangentBundle : T2Space (TangentBundle I M)]
  solution : (n : Nat) → SolutionOn (I := I) (M := M) (arcInterval (horizon n))
  isSolution : ∀ n : Nat, IsSolutionOn (I := I) (solution n)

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
      (Y.solution n).family.metric t := rfl

noncomputable def metricFamily (Y : SameManifoldFlowSeq I M) :
    Nat → Real → SmoothRiemannianMetric I M :=
  fun n t => (Y.solution n).family.metric t

@[simp] theorem metricFamily_apply (Y : SameManifoldFlowSeq I M) (n : Nat) (t : Real) :
    Y.metricFamily n t = (Y.solution n).family.metric t := rfl

noncomputable def windowMetricFamily (Y : SameManifoldFlowSeq I M) (N : Nat) :
    Nat → Real → SmoothRiemannianMetric I M :=
  fun k t => Y.metricFamily (k + N) t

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
    (hne : Nonempty M) (h : AncientMetricInput (I := I) Y.metricFamily gRef) :
    Nonempty (AncientMetricSubsequence (I := I) Y.metricFamily gRef) :=
  DifferentialGeometry.CheegerGromovCompactness.nonempty_ancientMetricSubsequence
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

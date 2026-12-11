module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedMaps
public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Stationary
public import DifferentialGeometry.Geometry.Metric.Convergence.Time.Lipschitz
public import DifferentialGeometry.Topology.Exhaustion.Constant
public import DifferentialGeometry.Topology.FiberBundle.Separation
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Composition
public import DifferentialGeometry.Geometry.Curvature.CompactPositive
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.FlowLimit
public import DifferentialGeometry.Geometry.Metric.DirectLimit.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations


open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}

namespace PointedFlowSeq

def subseq (X : PointedFlowSeq.{u, uE, uH} (I := I)) (f : Nat -> Nat) :
    PointedFlowSeq.{u, uE, uH} (I := I) where
  D := X.D
  term := fun i => X.term (f i)

@[simp] theorem subseq_D (X : PointedFlowSeq.{u, uE, uH} (I := I)) (f : Nat -> Nat) :
    (X.subseq f).D = X.D := rfl

@[simp] theorem subseq_term (X : PointedFlowSeq.{u, uE, uH} (I := I)) (f : Nat -> Nat)
    (i : Nat) : (X.subseq f).term i = X.term (f i) := rfl

@[simp] theorem subseq_atTime (X : PointedFlowSeq.{u, uE, uH} (I := I)) (f : Nat -> Nat)
    (t : Real) : (X.subseq f).atTime (I := I) t = (X.atTime (I := I) t).subseq f := rfl

end PointedFlowSeq

namespace PointedCGHMaps

def ofSeqSubseq
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    (f : Nat -> Nat)
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {inner : Nat -> Nat}
    (Φ : PointedCGHMaps (I := I) (X.subseq f) P inner) :
    PointedCGHMaps (I := I) X P (f ∘ inner) where
  partialDiffeomorph := Φ.partialDiffeomorph
  source_exhausts := Φ.source_exhausts
  base_mem := Φ.base_mem
  basepoint_map := Φ.basepoint_map

def ofSubseq
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    (f : Nat -> Nat)
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
    (Φ : PointedCGHMaps (I := I) (X.subseq f) P id) :
    PointedCGHMaps (I := I) X P f :=
  Φ.ofSeqSubseq f

@[simp] theorem ofSeqSubseq_source
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    (f : Nat -> Nat)
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {inner : Nat -> Nat}
    (Φ : PointedCGHMaps (I := I) (X.subseq f) P inner) (k : Nat) :
    (Φ.ofSeqSubseq f).source k = Φ.source k := rfl

@[simp] theorem ofSeqSubseq_map
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    (f : Nat -> Nat)
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {inner : Nat -> Nat}
    (Φ : PointedCGHMaps (I := I) (X.subseq f) P inner) (k : Nat) :
    (Φ.ofSeqSubseq f).map k = Φ.map k := rfl

@[simp] theorem ofSubseq_source
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    (f : Nat -> Nat)
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
    (Φ : PointedCGHMaps (I := I) (X.subseq f) P id) (k : Nat) :
    (Φ.ofSubseq f).source k = Φ.source k := rfl

@[simp] theorem ofSubseq_map
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    (f : Nat -> Nat)
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
    (Φ : PointedCGHMaps (I := I) (X.subseq f) P id) (k : Nat) :
    (Φ.ofSubseq f).map k = Φ.map k := rfl

end PointedCGHMaps


namespace SourceDomainMetricData

def ofSeqSubseq
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {inner : Nat -> Nat} (f : Nat -> Nat)
    {Φ : PointedCGHMaps (I := I) (X.subseq f) P inner}
    (k : Nat) (D : SourceDomainMetricData (I := I) Φ k) :
    SourceDomainMetricData (I := I) (Φ.ofSeqSubseq f) k where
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

@[simp] theorem ofSeqSubseq_derivNormSupOn
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {inner : Nat -> Nat} (f : Nat -> Nat)
    {Φ : PointedCGHMaps (I := I) (X.subseq f) P inner}
    (k : Nat) (D : SourceDomainMetricData (I := I) Φ k)
    (K : Set P.M) (p : Nat) (t : Real) :
    (ofSeqSubseq (I := I) f k D).derivNormSupOn (I := I) K p t =
      D.derivNormSupOn (I := I) K p t := rfl

end SourceDomainMetricData

namespace SourceMetricConvergenceData

def ofSeqSubseq
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {inner : Nat -> Nat} (f : Nat -> Nat)
    {Φ : PointedCGHMaps (I := I) (X.subseq f) P inner}
    (Cd : SourceMetricConvergenceData (I := I) Φ) :
    SourceMetricConvergenceData (I := I) (Φ.ofSeqSubseq f) where
  domain k := SourceDomainMetricData.ofSeqSubseq (I := I) f k (Cd.domain k)
  converges := by
    intro K hK p t ht ε hε
    obtain ⟨k0, hk0⟩ := Cd.converges K hK p t ht ε hε
    exact ⟨k0, fun k hk => by
      simpa only [PointedCGHMaps.ofSeqSubseq_source,
        SourceDomainMetricData.ofSeqSubseq_derivNormSupOn] using hk0 k hk⟩

end SourceMetricConvergenceData

namespace SourceSpacetimeConvergenceData

theorem ofSeqSubseq
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {inner : Nat -> Nat} (f : Nat -> Nat)
    {Φ : PointedCGHMaps (I := I) (X.subseq f) P inner}
    {D : forall k : Nat, SourceDomainMetricData (I := I) Φ k}
    (Hst : SourceSpacetimeConvergenceData (I := I) Φ D) :
    SourceSpacetimeConvergenceData (I := I) (Φ.ofSeqSubseq f)
      (fun k => SourceDomainMetricData.ofSeqSubseq (I := I) f k (D k)) where
  converges_on_windows := by
    intro K hK p a b hwin ε hε
    obtain ⟨k0, hk0⟩ := Hst.converges_on_windows K hK p a b hwin ε hε
    exact ⟨k0, fun k hk => by
      simpa only [PointedCGHMaps.ofSeqSubseq_source,
        SourceDomainMetricData.ofSeqSubseq_derivNormSupOn] using hk0 k hk⟩

end SourceSpacetimeConvergenceData

namespace PointedCGConverges

def ofSeqSubseq
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D}
    {inner : Nat -> Nat} (f : Nat -> Nat)
    (C : PointedCGConverges (I := I) (X.subseq f) L inner) :
    PointedCGConverges (I := I) X L (f ∘ inner) where
  maps := C.maps.ofSeqSubseq f
  metrics := C.metrics.ofSeqSubseq f

def ofSubseq
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D}
    (f : Nat -> Nat)
    (C : PointedCGConverges (I := I) (X.subseq f) L id) :
    PointedCGConverges (I := I) X L f :=
  C.ofSeqSubseq f

end PointedCGConverges

namespace SmoothCGHConverges

def ofSeqSubseq
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D}
    {inner : Nat -> Nat} (f : Nat -> Nat)
    (h : SmoothCGHConverges (I := I) (X.subseq f) L inner) :
    SmoothCGHConverges (I := I) X L (f ∘ inner) where
  spatial := h.spatial.ofSeqSubseq f
  metric_converges := by
    intro t ht x v w
    refine Filter.Tendsto.congr' ?_ (h.metric_converges t ht x v w)
    filter_upwards with k
    rfl
  scalar_converges := by
    intro t ht x
    refine Filter.Tendsto.congr' ?_ (h.scalar_converges t ht x)
    filter_upwards with k
    rfl
  ricci_converges := by
    intro t ht x v w
    refine Filter.Tendsto.congr' ?_ (h.ricci_converges t ht x v w)
    filter_upwards with k
    rfl
  ricciNorm_converges := by
    intro t ht x
    refine Filter.Tendsto.congr' ?_ (h.ricciNorm_converges t ht x)
    filter_upwards with k
    rfl
  spacetime := h.spacetime.ofSeqSubseq f

def ofSubseq
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D}
    (f : Nat -> Nat)
    (h : SmoothCGHConverges (I := I) (X.subseq f) L id) :
    SmoothCGHConverges (I := I) X L f :=
  h.ofSeqSubseq f

end SmoothCGHConverges

namespace SourceMetricCPConvergenceOnWindow

theorem mono
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    {Φ : PointedCGHMaps (I := I) X P subseq}
    {D : forall k : Nat, SourceDomainMetricData (I := I) Φ k}
    {K : Set P.M} {p : Nat} {a b a' b' : Real}
    (h : SourceMetricCPConvergenceOnWindow (I := I) Φ D K p a b)
    (hwin : Set.Icc a' b' ⊆ Set.Icc a b) :
    SourceMetricCPConvergenceOnWindow (I := I) Φ D K p a' b' := by
  intro ε hε
  obtain ⟨k0, hk0⟩ := h ε hε
  exact ⟨k0, fun k hk => ⟨(hk0 k hk).1, fun t ht => (hk0 k hk).2 t (hwin ht)⟩⟩

end SourceMetricCPConvergenceOnWindow

namespace SourceSpacetimeConvergenceData

theorem of_exhausting_windows
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    {Φ : PointedCGHMaps (I := I) X P subseq}
    {D : forall k : Nat, SourceDomainMetricData (I := I) Φ k}
    {T U : Nat -> Real}
    (h : forall K : Set P.M,
      (letI : TopologicalSpace P.M := P.topology; IsCompact K) ->
      forall p : Nat, forall m : Nat,
        SourceMetricCPConvergenceOnWindow (I := I) Φ D K p (T m) (U m))
    (hcov : forall a b : Real, Set.Icc a b ⊆ X.D.carrier ->
      exists m : Nat, Set.Icc a b ⊆ Set.Icc (T m) (U m)) :
    SourceSpacetimeConvergenceData (I := I) Φ D where
  converges_on_windows := by
    intro K hK p a b hwin
    obtain ⟨m, hm⟩ := hcov a b hwin
    exact SourceMetricCPConvergenceOnWindow.mono (I := I) (h K hK p m) hm

end SourceSpacetimeConvergenceData

namespace PointedCGHMaps

end PointedCGHMaps

namespace PointedFlowData

noncomputable def staticEuclideanLine (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) :
    PointedFlowData.{0, 0, 0} (I := 𝓘(Real, Real)) D where
  M := Real
  basepoint := 0
  S := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.const (euclideanMetric (E := Real))
  isSolution := DifferentialGeometry.RicciFlow.isSolutionOn_const_euclidean_real D

end PointedFlowData

namespace PointedFlowSeq

noncomputable def const
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) :
    PointedFlowSeq.{u, uE, uH} (I := I) where
  D := D
  term := fun _ => F

end PointedFlowSeq

namespace PointedCGHMaps

noncomputable def staticEuclideanLine
    (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) :
    PointedCGHMaps (I := 𝓘(Real, Real))
      (PointedFlowSeq.const (PointedFlowData.staticEuclideanLine D))
      ((PointedFlowData.staticEuclideanLine D).atTime (I := 𝓘(Real, Real)) 0) id where
  partialDiffeomorph _ := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := 𝓘(Real, Real)) Real
  source_exhausts := by
    have hfun :
        (fun _ : Nat => (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := 𝓘(Real, Real)) Real).source) =
          (fun _ : Nat => (Set.univ : Set Real)) := by
      funext _
      rfl
    rw [hfun]
    exact DifferentialGeometry.Topology.ExhaustsByOpen.univ Real
  base_mem _ := Set.mem_univ _
  basepoint_map _ := rfl

end PointedCGHMaps
@[simp] theorem PointedCGHMaps.staticEuclideanLine_source
    (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (k : Nat) :
    (PointedCGHMaps.staticEuclideanLine D).source (I := 𝓘(Real, Real)) k =
      (Set.univ : Set Real) := rfl

@[simp] theorem PointedCGHMaps.staticEuclideanLine_map
    (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (k : Nat) (x : Real) :
    (PointedCGHMaps.staticEuclideanLine D).map (I := 𝓘(Real, Real)) k x = x := rfl

@[simp] theorem PointedFlowSeq.const_subseq
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) (f : Nat -> Nat) :
    (PointedFlowSeq.const F).subseq f = PointedFlowSeq.const F := rfl

noncomputable def PointedCGHMaps.staticEuclideanLineOfSubseq
    (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) :
    PointedCGHMaps (I := 𝓘(Real, Real))
      (PointedFlowSeq.const (PointedFlowData.staticEuclideanLine D))
      ((PointedFlowData.staticEuclideanLine D).atTime (I := 𝓘(Real, Real)) 0) id :=
  (show PointedCGHMaps (I := 𝓘(Real, Real))
      ((PointedFlowSeq.const (PointedFlowData.staticEuclideanLine D)).subseq id)
      ((PointedFlowData.staticEuclideanLine D).atTime (I := 𝓘(Real, Real)) 0) id from
    PointedCGHMaps.staticEuclideanLine D).ofSubseq id


end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations

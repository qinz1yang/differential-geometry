module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Defs

@[expose] public section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence


open scoped _root_.Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E]
variable [NormedSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]

namespace PointedRiemannianConvergenceMaps

def compSubseq
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    (Φ : PointedRiemannianConvergenceMaps (I := I) X L subseq)
    (φ : Nat -> Nat) (hφ : StrictMono φ) :
    PointedRiemannianConvergenceMaps (I := I) X L (subseq ∘ φ) where
  partialDiffeomorph k := Φ.partialDiffeomorph (φ k)
  source_exhausts := by
    let : TopologicalSpace L.M := L.topology
    let : ChartedSpace H L.M := L.charted
    exact Φ.source_exhausts.comp_subseq hφ
  base_mem k := Φ.base_mem (φ k)
  basepoint_map k := Φ.basepoint_map (φ k)

def ofSeqSubseq
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (f : Nat -> Nat)
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {inner : Nat -> Nat}
    (Φ : PointedRiemannianConvergenceMaps (I := I) (X.subseq f) L inner) :
    PointedRiemannianConvergenceMaps (I := I) X L (f ∘ inner) where
  partialDiffeomorph := Φ.partialDiffeomorph
  source_exhausts := Φ.source_exhausts
  base_mem := Φ.base_mem
  basepoint_map := Φ.basepoint_map

def ofSubseq
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (f : Nat -> Nat)
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    (Φ : PointedRiemannianConvergenceMaps (I := I) (X.subseq f) L id) :
    PointedRiemannianConvergenceMaps (I := I) X L f :=
  Φ.ofSeqSubseq f

end PointedRiemannianConvergenceMaps

namespace MetricSourceData

def compSubseq
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    {Φ : PointedRiemannianConvergenceMaps (I := I) X L subseq}
    (φ : Nat -> Nat) (hφ : StrictMono φ) (k : Nat)
    (D : MetricSourceData (I := I) Φ (φ k)) :
    MetricSourceData (I := I) (Φ.compSubseq φ hφ) k where
  topology := D.topology
  charted := D.charted
  t2 := D.t2
  smooth := D.smooth
  sigmaCompact := D.sigmaCompact
  limitMetric := D.limitMetric
  pullbackMetric := D.pullbackMetric
  referenceMetric := D.referenceMetric
  compact_preimage := D.compact_preimage
  limit_inner := D.limit_inner
  pullback_inner := D.pullback_inner

def ofSeqSubseq
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (f : Nat -> Nat)
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {inner : Nat -> Nat}
    {Φ : PointedRiemannianConvergenceMaps (I := I) (X.subseq f) L inner}
    (k : Nat) (D : MetricSourceData (I := I) Φ k) :
    MetricSourceData (I := I) (Φ.ofSeqSubseq f) k where
  topology := D.topology
  charted := D.charted
  t2 := D.t2
  smooth := D.smooth
  sigmaCompact := D.sigmaCompact
  limitMetric := D.limitMetric
  pullbackMetric := D.pullbackMetric
  referenceMetric := D.referenceMetric
  compact_preimage := D.compact_preimage
  limit_inner := D.limit_inner
  pullback_inner := D.pullback_inner

def ofSubseq
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (f : Nat -> Nat)
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {Φ : PointedRiemannianConvergenceMaps (I := I) (X.subseq f) L id}
    (k : Nat) (D : MetricSourceData (I := I) Φ k) :
    MetricSourceData (I := I) (Φ.ofSubseq f) k :=
  MetricSourceData.ofSeqSubseq (I := I) f k D

end MetricSourceData

namespace MetricConvergenceData

def compSubseq
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    {Φ : PointedRiemannianConvergenceMaps (I := I) X L subseq}
    (Cd : MetricConvergenceData (I := I) Φ)
    (φ : Nat -> Nat) (hφ : StrictMono φ) :
    MetricConvergenceData (I := I) (Φ.compSubseq φ hφ) where
  domain k := MetricSourceData.compSubseq (I := I) φ hφ k (Cd.domain (φ k))
  converges := by
    intro K hK p ε hε
    obtain ⟨k0, hk0⟩ := Cd.converges K hK p ε hε
    exact ⟨k0, fun k hk => hk0 (φ k) (le_trans hk (hφ.id_le k))⟩

end MetricConvergenceData

namespace PointedRiemannianConverges

def compSubseq
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    {Φ : PointedRiemannianConvergenceMaps (I := I) X L subseq}
    (C : PointedRiemannianConverges (I := I) X L subseq Φ)
    (φ : Nat -> Nat) (hφ : StrictMono φ) :
    PointedRiemannianConverges (I := I) X L (subseq ∘ φ) (Φ.compSubseq φ hφ) where
  metrics := C.metrics.compSubseq φ hφ

end PointedRiemannianConverges

namespace MetricCompactLimit

def compSubseq
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (mc : MetricCompactLimit (I := I) X)
    (φ : Nat -> Nat) (hφ : StrictMono φ) :
    MetricCompactLimit (I := I) X where
  subseq := mc.subseq ∘ φ
  strictMono := mc.strictMono.comp hφ
  limit := mc.limit
  limit_complete := mc.limit_complete
  maps := mc.maps.compSubseq φ hφ
  convergence := mc.convergence.compSubseq φ hφ

end MetricCompactLimit


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

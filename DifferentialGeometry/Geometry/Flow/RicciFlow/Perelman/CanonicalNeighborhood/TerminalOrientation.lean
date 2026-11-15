module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BlowupConvergence
public import DifferentialGeometry.Topology.Manifold.OrientationExhaustion
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
public import DifferentialGeometry.Topology.Manifold.OrientationLimit

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.CheegerGromovCompactness

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Topology.Manifold

universe u

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_subsequence_preserves_tangentOrientation
    {X : PointedRiemannianSeq.{u, 0, 0} ThreeSpaceModel}
    {P : PointedRiemannianManifold.{u, 0, 0} ThreeSpaceModel} {f : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps X P f)
    (hconn : ∀ i, IsPreconnected (F.partialDiffeomorph i).source)
    (o : ∀ i, TangentOrientationSection (X.obj i).M) :
    ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ, ∃ O : TangentOrientationSection P.M,
      ∀ i y, y ∈ ((F.compSubseq σ hσ).partialDiffeomorph i).source →
        ∃ hf : Function.Bijective
            (mfderiv ThreeSpaceModel ThreeSpaceModel ((F.compSubseq σ hσ).partialDiffeomorph i) y),
          PreservesTangentOrientationAt O (o ((f ∘ σ) i))
            ((F.compSubseq σ hσ).partialDiffeomorph i) y hf :=
  DifferentialGeometry.Topology.Manifold.exists_subsequence_preserves_tangentOrientation F hconn o

theorem exists_oriented_subsequence_with_canonical_domains
    {X : PointedRiemannianSeq.{u, 0, 0} ThreeSpaceModel}
    {P : PointedRiemannianManifold.{u, 0, 0} ThreeSpaceModel} {f : ℕ → ℕ}
    (hf : StrictMono f) (F : PointedRiemannianConvergenceMaps X P f)
    (C : MetricConvergenceData F)
    (hC : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData F k)
    (hcapture : MetricSourceCapture F)
    (hcompact : ∀ i, IsCompact (closure (F.partialDiffeomorph i).source))
    (hconn : ∀ i, IsConnected (F.partialDiffeomorph i).source)
    (hnested : ∀ i,
      closure (F.partialDiffeomorph i).source ⊆ (F.partialDiffeomorph (i + 1)).source)
    (o : ∀ i, TangentOrientationSection (X.obj i).M) :
    ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ, ∃ O : TangentOrientationSection P.M,
      StrictMono (f ∘ σ) ∧
      (∀ k, (C.compSubseq σ hσ).domain k =
        CanonicalMetricCompactness.canonicalSourceData (F.compSubseq σ hσ) k) ∧
      MetricSourceCapture (F.compSubseq σ hσ) ∧
      (∀ i, IsCompact (closure ((F.compSubseq σ hσ).partialDiffeomorph i).source)) ∧
      (∀ i, IsConnected ((F.compSubseq σ hσ).partialDiffeomorph i).source) ∧
      (∀ i, closure ((F.compSubseq σ hσ).partialDiffeomorph i).source ⊆
        ((F.compSubseq σ hσ).partialDiffeomorph (i + 1)).source) ∧
      ∀ i y, y ∈ ((F.compSubseq σ hσ).partialDiffeomorph i).source →
        ∃ hg : Function.Bijective
            (mfderiv ThreeSpaceModel ThreeSpaceModel ((F.compSubseq σ hσ).partialDiffeomorph i) y),
          PreservesTangentOrientationAt O (o ((f ∘ σ) i))
            ((F.compSubseq σ hσ).partialDiffeomorph i) y hg := by
  obtain ⟨σ, hσ, O, hO⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_subsequence_preserves_tangentOrientation
      F (fun i => (hconn i).isPreconnected) o
  refine ⟨σ, hσ, O, hf.comp hσ, ?_, ?_, fun i => hcompact (σ i),
    fun i => hconn (σ i), ?_, hO⟩
  · intro k
    change MetricSourceData.compSubseq σ hσ k (C.domain (σ k)) = _
    rw [hC (σ k)]
    rfl
  · intro r hr
    exact hσ.tendsto_atTop.eventually (hcapture r hr)
  · intro i
    exact (hnested (σ i)).trans
      (F.source_exhausts.subset_of_le (hσ (Nat.lt_succ_self i)))

end DifferentialGeometry.CheegerGromovCompactness

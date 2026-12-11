module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.MetricExtension
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.DomainMetric
public import DifferentialGeometry.Topology.Manifold.Background
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence
universe u

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

def PointedRiemannianConvergenceMaps.pullback {X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel}
    {L N : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel} {σ : ℕ → ℕ}
    (Φ : PointedRiemannianConvergenceMaps X L σ)
    (e : N.M ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ L.M) (hp : e N.basepoint = L.basepoint) :
    PointedRiemannianConvergenceMaps X N σ where
  partialDiffeomorph n := e.toPartialDiffeomorph.trans (Φ.partialDiffeomorph n)
  source_exhausts := by
    have hsrc (n : ℕ) : (e.toPartialDiffeomorph.trans (Φ.partialDiffeomorph n)).source =
        e ⁻¹' Φ.source n := by
      ext x
      simp [PartialDiffeomorph.trans, Diffeomorph.toPartialDiffeomorph, PointedRiemannianConvergenceMaps.source]
    simp_rw [hsrc]
    refine ⟨fun n => (Φ.source_exhausts.isOpen n).preimage e.continuous,
      fun n x hx => Φ.source_exhausts.mono_step n hx, ?_⟩
    intro K hK
    obtain ⟨n, hn⟩ := Φ.source_subset (hK.image e.continuous)
    exact ⟨n, fun j hj x hx => hn j hj ⟨x, hx, rfl⟩⟩
  base_mem n := by
    change N.basepoint ∈ univ ∧ e N.basepoint ∈ Φ.source n
    exact ⟨mem_univ _, hp ▸ Φ.base_mem n⟩
  basepoint_map n := by
    change Φ.map n (e N.basepoint) = (X.obj (σ n)).basepoint
    rw [hp]; exact Φ.basepoint_map n

theorem PointedRiemannianConvergenceMaps.source_pullback {X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel}
    {L N : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel} {σ : ℕ → ℕ}
    (Φ : PointedRiemannianConvergenceMaps X L σ)
    (e : N.M ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ L.M) (hp : e N.basepoint = L.basepoint) (n : ℕ) :
    (Φ.pullback e hp).source n = e ⁻¹' Φ.source n := by
  ext x
  change (x ∈ univ ∧ e x ∈ Φ.source n) ↔ e x ∈ Φ.source n
  simp

theorem PointedRiemannianConvergenceMaps.exists_metricConvergenceData_canonicalSourceData_pullback {X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel}
    {L N : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel} {σ : ℕ → ℕ}
    (Φ : PointedRiemannianConvergenceMaps X L σ) (C : MetricConvergenceData Φ)
    (hcan : ∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData Φ n)
    (e : N.M ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ L.M) (hp : e N.basepoint = L.basepoint)
    (hg : N.metric = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross L.metric e) :
    ∃ C' : MetricConvergenceData (Φ.pullback e hp),
      ∀ n, C'.domain n = CanonicalMetricCompactness.canonicalSourceData (Φ.pullback e hp) n := by
  let Ψ := Φ.pullback e hp
  obtain ⟨C', hC', _⟩ := exists_metricConvergenceData_canonicalSourceData Ψ (by
    intro K hK p ε hε
    obtain ⟨n₀, hn₀⟩ := C.converges (e '' K) (hK.image e.continuous) p ε hε
    refine ⟨n₀, fun n hn => ?_⟩
    have hsrc : K ⊆ Ψ.source n := by
      rw [PointedRiemannianConvergenceMaps.source_pullback]
      exact fun x hx => (hn₀ n hn).1 ⟨x, hx, rfl⟩
    let U := metricSourceOpenSubset Ψ n
    have hU : e '' (U : Set N.M) ⊆ Φ.source n := by
      rintro _ ⟨x, hx, rfl⟩
      exact (show x ∈ e ⁻¹' Φ.source n from (Φ.source_pullback e hp n) ▸ hx)
    let A := Geometry.Metric.immersionInducedMetric (X.obj (σ n)).metric
      (pointedMaps_restrict_isSmoothEmbedding Φ e U n hU).isImmersion
    have hA : ∀ (x : U) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
        A.inner x v w = (X.obj (σ n)).metric.inner (Ψ.map n x)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Ψ.map n) x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Ψ.map n) x w) := by
      intro x v w
      rw [Geometry.Metric.immersionInducedMetric_inner]
      have hd : mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun y : U => Φ.map n (e y)) x =
          mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Ψ.map n) (x : N.M) :=
        mfderiv_restrict_open (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (J := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (Ψ.map n) U x
      rw [hd]
      rfl
    rw [canonicalSourceData_derivNormSupOn_eq_of_open_pullback Ψ n U (Subset.refl _) A K hsrc p hA, hg]
    rw [canonicalSource_fixedDomain_sup_eq Φ e U n hU]
    have himage : (Subtype.val : U → N.M) '' ((Subtype.val : U → N.M) ⁻¹' K) = K := by
      apply image_preimage_eq_of_subset
      intro x hx
      exact ⟨⟨x, hsrc hx⟩, rfl⟩
    rw [himage, ← hcan n]
    exact (hn₀ n hn).2)
  exact ⟨C', hC'⟩

def PointedRiemannianConvergenceMaps.subseq {X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel}
    {L : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel} {σ : ℕ → ℕ}
    (Φ : PointedRiemannianConvergenceMaps X L σ) :
    PointedRiemannianConvergenceMaps (X.subseq σ) L id where
  partialDiffeomorph := Φ.partialDiffeomorph
  source_exhausts := Φ.source_exhausts
  base_mem := Φ.base_mem
  basepoint_map := Φ.basepoint_map

theorem exists_canonical_subseq_convergence
    {X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel}
    {L : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel} {σ : ℕ → ℕ}
    (Φ : PointedRiemannianConvergenceMaps X L σ) (C : MetricConvergenceData Φ)
    (hcan : ∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData Φ n) :
    ∃ C' : MetricConvergenceData Φ.subseq,
      ∀ n, C'.domain n = CanonicalMetricCompactness.canonicalSourceData Φ.subseq n := by
  obtain ⟨C', hC', _⟩ := exists_metricConvergenceData_canonicalSourceData
    Φ.subseq (by
      intro K hK p ε hε
      obtain ⟨n₀, hn₀⟩ := C.converges K hK p ε hε
      refine ⟨n₀, fun n hn => ?_⟩
      change (CanonicalMetricCompactness.canonicalSourceData Φ n).derivNormSupOn K p < ε
      rw [← hcan n]
      exact (hn₀ n hn).2)
  exact ⟨C', hC'⟩

end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

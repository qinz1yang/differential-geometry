module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardSliceSequence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedVolumeNormalization.Defs
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval}

section BackwardSliceBlowdown

variable {kappa : ℝ} (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)

local instance blowdownSourceTopology : TopologicalSpace F.M := F.topology
local instance blowdownSourceCharted : ChartedSpace H F.M := F.charted
local instance blowdownSourceSmooth : IsManifold I ∞ F.M := F.smooth
local instance blowdownSourceT2 : T2Space F.M := F.t2
local instance blowdownSourceSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance blowdownSourceTangentT2 : T2Space (TangentBundle I F.M) := F.t2TangentBundle

def backwardSliceApproximateMetricCompactness (hF : IsAncientKappaSolution kappa F)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M) : Prop :=
  HasSubsequencePairwiseApproximateIsometries (I := I) (backwardSliceSequence F tau htau q)
    (fun k => Compactness.CheegerGromov.Pointed.Metric.properMetricOn (I := I) ((backwardSliceSequence F tau htau q).obj k)
      ((backwardSliceSequence_complete F hF tau htau q).complete k)
      (backwardSliceSequence_connected F hF tau htau q k))

def backwardSliceLimitGradientShrinker
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M) (p : F.M) : Prop :=
  AntitoneOn (intrinsicReducedVolume F.S 0 p) (Ioi 0) →
    ∀ L : PointedRiemannianManifold.{u, uE, uH} (I := I),
      (∃ (phi : ℕ → ℕ) (Phi : Convergence.PointedRiemannianConvergenceMaps (I := I)
          (backwardSliceSequence F tau htau q) L phi)
          (C : Convergence.MetricConvergenceData (I := I) Phi),
        StrictMono phi ∧
        (∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData (I := I) Phi k)) →
      MetricComplete (I := I) L →
      (let _ : TopologicalSpace L.M := L.topology
       let _ : ChartedSpace H L.M := L.charted
       let _ : IsManifold I ∞ L.M := L.smooth
       let _ : T2Space L.M := L.t2
       ConnectedSpace L.M →
       (∃ x : L.M, metricScalarAt (I := I) L.metric x ≠ 0) ∧
       ∃ f : C^∞⟮I, L.M; ℝ⟯, gradientRicciSoliton (I := I) L.metric f 1)

theorem exists_backward_slice_pointed_limit
    (hF : IsAncientKappaSolution kappa F)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    (hcompact : backwardSliceApproximateMetricCompactness F hF tau htau q) :
    ∃ (L : PointedRiemannianManifold.{u, uE, uH} (I := I)) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ (Phi : Convergence.PointedRiemannianConvergenceMaps (I := I)
            (backwardSliceSequence F tau htau q) L phi)
        (C : Convergence.MetricConvergenceData (I := I) Phi),
        (∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData (I := I) Phi k) ∧
        (∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric) ∧
        MetricComplete (I := I) L ∧
        (let _ : TopologicalSpace L.M := L.topology
         let _ : ChartedSpace H L.M := L.charted
         let _ : IsManifold I ∞ L.M := L.smooth
         let _ : T2Space L.M := L.t2
         ConnectedSpace L.M) := by
  classical
  obtain ⟨CC⟩ :=
    exists_connectedCanonicalMetricCompactness_of_hasSubsequencePairwiseApproximateIsometries
      (I := I) (backwardSliceSequence F tau htau q)
      (backwardSliceSequence_complete F hF tau htau q)
      (backwardSliceSequence_connected F hF tau htau q) hcompact
  refine ⟨CC.canonical.compactness.limit, CC.canonical.compactness.subseq,
    CC.canonical.compactness.strictMono, CC.canonical.compactness.maps,
    CC.canonical.compactness.convergence.metrics, ?_, ?_, ?_, ?_⟩
  · intro k
    exact CC.canonical.domain_eq_canonical k
  · intro k
    exact CC.canonical.reference_eq_limit k
  · exact CC.canonical.compactness.limit_complete
  · exact CC.connected

theorem exists_backward_slice_asymptotic_shrinker_of_blowdownInput
    (hF : IsAncientKappaSolution kappa F)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i)
    (q : ℕ → F.M) (p : F.M)
    (hmono : AntitoneOn (intrinsicReducedVolume F.S 0 p) (Ioi 0))
    (hcompact : backwardSliceApproximateMetricCompactness F hF tau htau q)
    (hlimit : backwardSliceLimitGradientShrinker F tau htau q p) :
    ∃ (L : PointedRiemannianManifold.{u, uE, uH} (I := I)) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ (Phi : Convergence.PointedRiemannianConvergenceMaps (I := I)
            (backwardSliceSequence F tau htau q) L phi)
        (C : Convergence.MetricConvergenceData (I := I) Phi),
        (∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData (I := I) Phi k) ∧
        (∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric) ∧
        MetricComplete (I := I) L ∧
        (let _ : TopologicalSpace L.M := L.topology
         let _ : ChartedSpace H L.M := L.charted
         let _ : IsManifold I ∞ L.M := L.smooth
         let _ : T2Space L.M := L.t2
         ConnectedSpace L.M ∧
         (∃ x : L.M, metricScalarAt (I := I) L.metric x ≠ 0) ∧
         ∃ f : C^∞⟮I, L.M; ℝ⟯, gradientRicciSoliton (I := I) L.metric f 1) := by
  obtain ⟨L, phi, hphi, Phi, C, hdomain, hreference, hcomplete, hconnected⟩ :=
    exists_backward_slice_pointed_limit F hF tau htau q hcompact
  exact ⟨L, phi, hphi, Phi, C, hdomain, hreference, hcomplete,
    hconnected, hlimit hmono L ⟨phi, Phi, C, hphi, hdomain⟩ hcomplete hconnected⟩

end BackwardSliceBlowdown



end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

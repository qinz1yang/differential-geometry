module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Construction
public import DifferentialGeometry.Geometry.Curvature.RicciRestriction
public import DifferentialGeometry.Geometry.Curvature.Metric.MetricRicciDifference
public import DifferentialGeometry.Geometry.Curvature.Convergence.Ricci

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle Filter _root_.Manifold Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Topology ContDiff _root_.Manifold

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
  (Phi : PointedRiemannianConvergenceMaps (I := I) X L subseq)

attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedRicciLimitTopology
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedRicciLimitCharted
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedRicciLimitSmooth
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedRicciLimitT2
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedRicciLimitSigma
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedRicciApproxTopology
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedRicciApproxCharted
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedRicciApproxSmooth
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedRicciApproxT2
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedRicciApproxSigma
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedRicciSourceTopology
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedRicciSourceCharted
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedRicciSourceSmooth
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedRicciSourceT2
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedRicciSourceSigma
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedRicciTargetTopology
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedRicciTargetCharted
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedRicciTargetSmooth
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedRicciTargetT2
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedRicciTargetSigma

variable {Phi}

theorem pointedRicci_tendsto_of_metricCG_canonical_domains
    (C : MetricConvergenceData (I := I) Phi)
    (hcanonical : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Phi k)
    (x : L.M) (v : TangentSpace I x) :
    Tendsto (fun k => ricciTensor (I := I) (X.obj (subseq k)).metric (Phi.map k x)
      (mfderiv I I (Phi.map k) x v) (mfderiv I I (Phi.map k) x v))
      atTop (𝓝 (ricciTensor (I := I) L.metric x v v)) := by
  apply DifferentialGeometry.Geometry.Curvature.pointedRicci_tendsto_of_canonical_metric_convergence
  intro K hK
  have ht := C.converges K hK 2
  have hD : C.domain = CanonicalMetricCompactness.canonicalSourceData Phi := funext hcanonical
  rw [hD] at ht
  exact ht

end DifferentialGeometry.Geometry.Curvature

end

module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Cutoff
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.HalfLine

public section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

open Filter Set
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff CompactlySupported _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle
  Foundations.PointedFlowData.topology Foundations.PointedFlowData.charted Foundations.PointedFlowData.smooth
  Foundations.PointedFlowData.t2 Foundations.PointedFlowData.sigmaCompact

theorem exists_inverse_capture_cutoff_at
    (Phi : Foundations.PointedCGHMaps X P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : BumpFamily Phi} {hsrc : SourceIsSigmaCompact Phi}
    (co : HalfLineMetricConvergenceData Phi R bf hsrc)
    {t : ℝ} (ht : t ≤ 0)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete (I := I)
      ({ P with metric := co.gInf t } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)))
    (z : P.M) (A : Set P.M) (hA : IsCompact A)
    {s epsilon : ℝ} (hs : 0 ≤ s) (hepsilon : 0 < epsilon) :
    ∃ f : C_c(P.M, ℝ),
      (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      EqOn (⇑f) 1 (A ∪ riemannianClosedBallOf (co.gInf t) z ((1 + epsilon) * s)) ∧
      ∀ᶠ k in atTop,
        tsupport f ⊆ (Phi.partialDiffeomorph (co.φ k)).source ∧
        ∀ y ∈ riemannianClosedBallOf ((X.term (phi (co.φ k))).S.metric t)
            (Phi.map (co.φ k) z) s,
          y ∈ (Phi.partialDiffeomorph (co.φ k)).target ∧
          (Phi.partialDiffeomorph (co.φ k)).symm y ∈
            (Phi.partialDiffeomorph (co.φ k)).source ∧
          (Phi.partialDiffeomorph (co.φ k))
            ((Phi.partialDiffeomorph (co.φ k)).symm y) = y ∧
          f ((Phi.partialDiffeomorph (co.φ k)).symm y) = 1 := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let Q : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I) :=
    { P with metric := co.gInf t }
  let Psi : Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := I) (X.atTime t) Q (phi ∘ co.φ) :=
    (Phi.compSubseq co.φ co.strictMono).atTimeWithMetric t (co.gInf t)
  have hmetricComplete : RiemannianMetricComplete (I := I) Q.metric :=
    ⟨Compactness.CheegerGromov.Pointed.MetricComplete.complete (I := I) Q hcomplete⟩
  let K := riemannianClosedBallOf Q.metric z ((1 + epsilon) * s + 1)
  have hK : IsCompact K :=
    RiemannianMetricComplete.closedEBall_isCompact hmetricComplete z _
  obtain ⟨C, hcanonical, _hreference⟩ :=
    co.exists_canonicalMetricConvergenceData Phi ht
  have hconv : Compactness.CheegerGromov.Pointed.Convergence.metricSourceConvergesOn Psi
      (Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData Psi) K 0 := by
    have h := C.converges K hK 0
    rw [funext hcanonical] at h
    exact h
  exact Compactness.CheegerGromov.Pointed.Convergence.exists_pointed_inverse_capture_cutoff_at Psi z A hA hs
    (by linarith : 1 < 1 + epsilon)
    (by linarith : (1 + epsilon) * s < (1 + epsilon) * s + 1) hK hconv

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

end

module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NormalizedRescaledLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Compactness.ConeExclusion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NormalizedNeckSequence
public import DifferentialGeometry.Analysis.Pinching.Admissible

public section
public section


set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
universe u
attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.intrinsic_end_cone_solution_exclusion
    (L : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    (W : TopologicalSpace.Opens L.M) (hW : PathConnectedSpace W) :
    let _ : PathConnectedSpace W := hW
    let _ : PseudoMetricSpace W := (L.metric.restrictOpen W).toPseudoMetricSpace
    let _ : MetricSpace W := MetricSpace.ofT0PseudoMetricSpace W
    ∀ (q0 : UniformSpace.Completion W) (d : ℝ)
    (cone : DifferentialGeometry.Toponogov.PuncturedConeApproximation q0 d)
    (x : ℕ → W) (j : ℕ → ℕ) (hj : StrictMono j) (A : ℕ → ℝ) (hA : ∀ n, 0 < A n)
    (hQ : Tendsto (fun n => metricScalarAt L.metric (x n : L.M)) atTop atTop)
    (hratio : Tendsto (fun n => A n / metricScalarAt L.metric (x (j n) : L.M)) atTop (𝓝 1))
    (hlower : ∀ᶠ n in atTop, 196 < metricScalarAt L.metric (x n : L.M) * dist (x n : UniformSpace.Completion W) q0 ^ 2)
    (hupper : ∃ B : ℝ, ∀ᶠ n in atTop, metricScalarAt L.metric (x n : L.M) * dist (x n : UniformSpace.Completion W) q0 ^ 2 ≤ B)
    (P : PointedRiemannianManifold.{0, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (hpath : PathConnectedSpace P.M)
    (tau : ℝ) (htau : 0 < tau)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M))
    (C : ℕ → PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M W ∞) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (-tau) 0 (by linarith))) (hterminal : S.metric 0 = P.metric)
    (hsec : ∀ t ∈ Icc (-tau) 0, SecLower (S.metric t) 0 univ)
    (hscalar : metricScalarAt P.metric P.basepoint = 1)
    (hbase : ∀ n, C n P.basepoint = x (j n))
    (r : ℝ) (hr : 0 < r) (hK : IsCompact (riemannianClosedBallOf P.metric P.basepoint r)),
    (∀ᶠ n in atTop, riemannianClosedBallOf P.metric P.basepoint r ⊆ (C n).source ∧
      riemannianClosedBallOf (scaleMetric (A n) (hA n) (L.metric.restrictOpen W)) (x (j n)) (r / 4) ⊆
        (C n) '' riemannianClosedBallOf P.metric P.basepoint r) →
    (∀ eta : ℝ, 0 < eta → ∀ᶠ n in atTop,
      ∀ a ∈ riemannianClosedBallOf P.metric P.basepoint r,
      ∀ b ∈ riemannianClosedBallOf P.metric P.basepoint r,
        |DifferentialGeometry.Geometry.Neck.metricDistance (scaleMetric (A n) (hA n) (L.metric.restrictOpen W)) (C n a) (C n b) -
          DifferentialGeometry.Geometry.Neck.metricDistance P.metric a b| < eta) → False := by
  intro instPath instPseudo instMetric
  let _ : PathConnectedSpace W := instPath
  let _ : PseudoMetricSpace W := instPseudo
  let _ : MetricSpace W := instMetric
  intro q0 d cone x j hj A hA hQ hratio hlower hupper P hpath tau htau S C hS hterminal
    hsec hscalar hbase r hr hK hcapture hdist
  exact Compactness.rescaled_end_cone_exclusion (L.metric.restrictOpen W) (fun _ _ => rfl)
    cone x j hj A hA (fun n => metricScalarAt L.metric (x n : L.M))
    hQ hratio (c := 196) (by norm_num) (hlower.mono fun _ h => h.le)
    hupper P hpath tau htau S (fun n a => C n a) hS hterminal
    hsec (by rw [hscalar]; norm_num) hbase r hr hK (hcapture.mono fun _ h => h.2) hdist

theorem normalized_end_cone_exclusion {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
      ∀ f : ℕ → ℕ, StrictMono f →
      ∀ L : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel,
      ∀ maps : Convergence.PointedRiemannianConvergenceMaps (X.toFlowSequence.atTime 0) L f,
      ∀ conv : Convergence.MetricConvergenceData maps,
      (∀ i, conv.domain i = CanonicalMetricCompactness.canonicalSourceData maps i) →
      (∀ eta : ℝ, 0 < eta → ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
        ∀ y ∈ maps.source i, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
          (1 - eta) * L.metric.inner y v v ≤
            ((X.term (f i)).S.metric 0).inner (maps.partialDiffeomorph i y)
              (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (maps.partialDiffeomorph i) y v)
              (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (maps.partialDiffeomorph i) y v) ∧
          ((X.term (f i)).S.metric 0).inner (maps.partialDiffeomorph i y)
              (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (maps.partialDiffeomorph i) y v)
              (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (maps.partialDiffeomorph i) y v) ≤
            (1 + eta) * L.metric.inner y v v) →
      ∀ W : TopologicalSpace.Opens L.M, ∀ hW : PathConnectedSpace W,
      let _ : PathConnectedSpace W := hW
      let _ : PseudoMetricSpace W := (L.metric.restrictOpen W).toPseudoMetricSpace
      let _ : MetricSpace W := MetricSpace.ofT0PseudoMetricSpace W
      ∀ q0 : UniformSpace.Completion W, ∀ d : ℝ, 0 < d →
        IsCompact (Metric.closedBall q0 d) →
        Metric.closedBall q0 d ⊆ insert q0 (range (fun x : W => (x : UniformSpace.Completion W))) →
      ∀ x : ℕ → W, Tendsto (fun n => (x n : UniformSpace.Completion W)) atTop (𝓝 q0) →
        Tendsto (fun n => metricScalarAt L.metric (x n : L.M)) atTop atTop →
        (∀ᶠ n in atTop, 196 < metricScalarAt L.metric (x n : L.M) *
          dist (x n : UniformSpace.Completion W) q0 ^ 2) →
        (∃ B : ℝ, ∀ᶠ n in atTop, metricScalarAt L.metric (x n : L.M) *
          dist (x n : UniformSpace.Completion W) q0 ^ 2 ≤ B) →
        Nonempty (DifferentialGeometry.Toponogov.PuncturedConeApproximation q0 d) → False := by
  obtain ⟨epsStar, hepsStar, hproduce⟩ := exists_local_backward_limit_on_normalized_end.{u} hkappa
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X f hf L maps conv hcanonical hcomp W hW
    instPath instPseudo instMetric
  let _ : PathConnectedSpace W := instPath
  let _ : PseudoMetricSpace W := instPseudo
  let _ : MetricSpace W := instMetric
  intro q0 d hd hKd hcover x hx hQ hlower hupper hcone
  obtain ⟨cone⟩ := hcone
  obtain ⟨j, k, hj, _, hq, hratio, P, hpath, tau, htau, S, C, hS, hterminal, hsec,
    hscalar, hbase, r, hr, hK, hcapture, hdist⟩ :=
    hproduce eps heps hle sigma hsigma Phi hPhi X f hf L maps conv hcanonical hcomp
      W hW q0 d hd hKd hcover x hx hQ hlower
  let A := fun n => (X.term (f (k n))).S.scalar 0
    (maps.partialDiffeomorph (k n) (x (j n) : L.M))
  have hA (n : ℕ) : 0 < A n := lt_of_lt_of_le zero_lt_one (hq n)
  exact DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.intrinsic_end_cone_solution_exclusion L W hW q0 d cone x j hj A hA
    hQ hratio hlower hupper P hpath tau htau S C hS hterminal hsec hscalar hbase r hr hK
    hcapture hdist

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end


set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
universe u
attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem exists_boundedAtDistance {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, BoundedAtDistance X := by
  obtain ⟨epsEnd, c, hepsEnd, _, hend⟩ :=
    exists_terminal_pointed_limit_with_missing_endpoint_and_disjoint_neck_sequence.{u}
      hkappa (A := 0) le_rfl (alpha := 1 / 4000000) (by norm_num) (by norm_num)
  obtain ⟨epsCone, hepsCone, hcone⟩ := normalized_end_cone_exclusion.{u} hkappa
  refine ⟨min epsEnd epsCone, lt_min hepsEnd hepsCone, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X
  by_contra hnot
  obtain ⟨f, hf, F, r, _, _, L, hL, hrest⟩ :=
    hend eps heps (hle.trans (min_le_left _ _)) sigma hsigma Phi hPhi X hnot
  clear hend
  let _ : PathConnectedSpace L.M := hL
  rcases hrest with ⟨maps, C, hdata⟩
  have hcanonical := hdata.1
  have hmetrics := hdata.2.2.1
  have hrest := hdata.2.2.2.2.2.2
  clear hdata
  let _ : EMetricSpace L.M := L.emetricSpace
  let _ : MetricSpace L.M := EMetricSpace.toMetricSpace
    (fun x y => riemannianEDistOf_ne_top L.metric x y)
  rcases hrest with ⟨phi, γ, s, g, hdata⟩
  have hblow := hdata.2.2.2.2.2.2.1
  have hrest := hdata.2.2.2.2.2.2.2
  clear hdata
  rcases hrest with ⟨q, hdata⟩
  have hrest := hdata.2.2.2.2.2
  clear hdata
  rcases hrest with ⟨t, nk, hdata⟩
  have htstrict := hdata.1
  have htend := hdata.2.1
  have hrest := hdata.2.2.2.2.2.2
  clear hdata
  rcases hrest with ⟨eta, Ψ, hdata⟩
  have hann := hdata.1
  have hrest := hdata.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  clear hdata
  rcases hrest with ⟨E, theta, hdata⟩
  have hrest := hdata.2.2.2.2
  clear hdata
  rcases hrest with ⟨D, hdata⟩
  have hrest := hdata.2
  clear hdata
  let W : TopologicalSpace.Opens L.M :=
    ⟨interior (⋃ n, Ψ (n + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)), isOpen_interior⟩
  rcases hrest with ⟨gW, hdata⟩
  have hgW := hdata.1
  have hrest := hdata.2.2.2
  clear hdata
  rcases hrest with ⟨hW, hrest⟩
  let _ : PathConnectedSpace W := hW
  let mW : MetricSpace W :=
    let _ : PseudoMetricSpace W := (L.metric.restrictOpen W).toPseudoMetricSpace
    MetricSpace.ofT0PseudoMetricSpace W
  let _ : MetricSpace W := mW
  let _ : PseudoMetricSpace W := mW.toPseudoMetricSpace
  let _ : UniformSpace W := mW.toPseudoMetricSpace.toUniformSpace
  let eW : PseudoEMetricSpace W :=
    @PseudoMetricSpace.toPseudoEMetricSpace W mW.toPseudoMetricSpace
  let _ : WeakPseudoEMetricSpace W :=
    @PseudoEMetricSpace.toWeakPseudoEMetricSpace W eW
  rcases hrest with ⟨qW, hdata⟩
  have hqW := hdata.1
  have hdistW := hdata.2.1
  have hquantW := hdata.2.2.2.2.2.2.2.2.2.1
  have hupper := hdata.2.2.2.2.2.2.2.2.2.2.2.1
  have hrest := hdata.2.2.2.2.2.2.2.2.2.2.2.2
  clear hdata
  rcases hrest with ⟨delta, hdata⟩
  have hdelta := hdata.1
  have hcompact := hdata.2.1
  have hcover := hdata.2.2.1
  have happrox := hdata.2.2.2.1
  clear hdata
  let u : ℕ → Ico (t 2 : ℝ) F.radius := fun n =>
    ⟨t (n + 2), htstrict.monotone (by omega), (t (n + 2)).property.2⟩
  let x : ℕ → W := fun n => gW (u n)
  have hux : ∀ n, (x n : L.M) = g (t (n + 2)) := fun n => hgW (u n)
  have hu : Tendsto u atTop
      (comap (Subtype.val : Ico (t 2 : ℝ) F.radius → ℝ) (𝓝 F.radius)) := by
    apply tendsto_comap_iff.mpr
    exact htend.comp (tendsto_add_atTop_nat 2)
  have hx : Tendsto (fun n => (x n : UniformSpace.Completion W)) atTop (𝓝 qW) :=
    hqW.comp hu
  have hQ : Tendsto (fun n => metricScalarAt L.metric (x n : L.M)) atTop atTop := by
    simp only [hux]
    exact hblow.comp (tendsto_comap_iff.mpr (htend.comp (tendsto_add_atTop_nat 2)))
  have hxdist (n : ℕ) : dist (x n : UniformSpace.Completion W) qW =
      F.radius - (t (n + 2) : ℝ) := by
    rw [dist_comm]
    exact hdistW (u n)
  have hlower : ∀ᶠ n in atTop, 196 < metricScalarAt L.metric (x n : L.M) *
      dist (x n : UniformSpace.Completion W) qW ^ 2 := by
    apply Eventually.of_forall
    intro n
    have hmem : (x n : L.M) ∈ Ψ (n + 2) '' (univ ×ˢ Icc (0 : ℝ) 1) := by
      rw [hux]
      refine ⟨((nk (n + 2)).center, 0), ⟨mem_univ _, le_rfl, zero_le_one⟩, ?_⟩
      exact ((hann (n + 2)).2.1 _).trans (nk (n + 2)).center_eq
    have hquant := hquantW n (x n) hmem
    rw [RicciRestriction.metricScalarAt_restrictOpen, dist_comm qW] at hquant
    exact lt_of_lt_of_le (by norm_num) hquant
  have hupper' : ∃ B : ℝ, ∀ᶠ n in atTop, metricScalarAt L.metric (x n : L.M) *
      dist (x n : UniformSpace.Completion W) qW ^ 2 ≤ B := by
    obtain ⟨B, _, hB⟩ := hupper
    refine ⟨B, ?_⟩
    simpa only [hux, hxdist] using hB
  exact hcone eps heps (hle.trans (min_le_right _ _)) sigma hsigma Phi hPhi X f hf L maps
    C.metrics hcanonical hmetrics W hW qW delta hdelta hcompact hcover x hx hQ hlower hupper' happrox

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

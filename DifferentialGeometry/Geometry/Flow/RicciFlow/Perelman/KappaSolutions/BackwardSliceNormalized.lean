module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.ModelChange
public import DifferentialGeometry.Geometry.Curvature.ModelChange
public import DifferentialGeometry.Geometry.Metric.Convergence.Scaling
public import DifferentialGeometry.Analysis.Integration.Measure.ModelChange
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedVolumeNormalization
public import DifferentialGeometry.Geometry.Operator.ModelChange
public import DifferentialGeometry.Geometry.Curvature.PointedCurvatureOperator
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.ShrinkerMass
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientReducedVolumeRigidity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardFlowRigidity
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.GaussianMass
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.ShrinkerMassRigidity

open DifferentialGeometry.Geometry.Metric.Convergence

public section

section

noncomputable section

open DifferentialGeometry.RicciFlow.Entropy

open Set Filter MeasureTheory

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff _root_.Topology NNReal
open DifferentialGeometry.Geometry.Metric.RicciSoliton
universe u uH
variable {n : ℕ} {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} [I.Boundaryless]
attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem backward_flow_reducedLength_limit_normalized_shrinker_and_mass
    (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 < tau n) (q : ℕ → F.M)
    (L : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    [PreconnectedSpace L.M]
    {subseq : ℕ → ℕ}
    (Phi : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ n in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source n ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G n t).inner x v w = (((backwardFlowSequence F tau htau q).term (subseq n)).S.metric t).inner
            (Phi.map n x) (mfderiv I I (Phi.map n) x v) (mfderiv I I (Phi.map n) x w))
    (hmetric : ∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
      ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        metricDerivNormSupOn K r (G n t) (L.S.metric t) R < epsilon)
    {T : ℝ} (hT : 1 < T) (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hell : ∀ Q : Set (L.M × Icc (1 : ℝ) T), IsCompact Q → TendstoUniformlyOn
      (fun n w => redLength F.S 0 p (Phi.map n w.1) (tau (subseq n) * w.2)) ell atTop Q)
    (hLip : ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ≥0,
      ∀ x ∈ riemannianClosedBallOf (L.S.metric 0) L.basepoint B,
      ∀ y ∈ riemannianClosedBallOf (L.S.metric 0) L.basepoint B,
      ∀ s t : Icc (1 : ℝ) T, |ell (x, s) - ell (y, t)| ≤
        (K : ℝ) * ((riemannianEDistOf (L.S.metric 0) x y).toReal + |(s : ℝ) - t|))
    (hescape : Tendsto (tau ∘ subseq) atTop atTop)
    (hconv : ∀ t ∈ Icc (1 - T) (0 : ℝ),
      ∃ C : Convergence.MetricConvergenceData (Phi.atTime
        (X := backwardFlowSequence F tau htau q) (L := L) t),
      ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData
        (Phi.atTime (X := backwardFlowSequence F tau htau q) (L := L) t) i)
    (hcomplete : ∀ t ∈ Icc (1 - T) (0 : ℝ), MetricComplete (L.atTime t))
    {t : ℝ} (ht : t ∈ Ioo 1 T) :
    ∃ hf : ContMDiff I 𝓘(ℝ) ∞ (fun x => ell (x, projIcc 1 T hT.le t)),
      Geometry.normalizedGradientRicciSoliton
        (scaleMetric t⁻¹ (inv_pos.mpr (zero_lt_one.trans ht.1)) (L.S.metric (1 - t)))
        ⟨(fun x => ell (x, projIcc 1 T hT.le t)), hf⟩ ∧
      normalizedShrinkerMass
        (scaleMetric t⁻¹ (inv_pos.mpr (zero_lt_one.trans ht.1)) (L.S.metric (1 - t)))
        (fun x => ell (x, projIcc 1 T hT.le t)) = asymptoticReducedVolume F.S 0 p := by
  have htpos := zero_lt_one.trans ht.1
  have hs : 1 - t ∈ Icc (1 - T) (0 : ℝ) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨hf, hsol, hham⟩ :=
    backward_flow_reducedLength_limit_gradientRicciSoliton_and_hamiltonNormalized
      F hF p tau htau q L Phi R G hG hmetric hT ell hell hLip hescape hconv hcomplete ht
  refine ⟨hf, ?_, ?_⟩
  · have hc : RiemannianMetricComplete (L.S.metric (1 - t)) := ⟨hcomplete (1 - t) hs⟩
    simpa only [one_div] using Geometry.normalizedGradientRicciSoliton_scaleMetric_of_hamiltonNormalized
      hc hsol hham (one_div_pos.mpr htpos)
  · rw [normalizedShrinkerMass_scaleMetric_inv_eq_lintegral_perelmanDensity _ htpos]
    obtain ⟨C, hcanonical⟩ := hconv (1 - t) hs
    apply lintegral_perelmanDensity_eq_asymptoticReducedVolume_of_backward_flow_limit
      F hF p tau htau q htpos (L.atTime (1 - t)) hescape
      (Phi.atTime (X := backwardFlowSequence F tau htau q) (L := L) (1 - t))
      C hcanonical (hcomplete (1 - t) hs)
    intro x
    let theta : Icc (1 : ℝ) T := ⟨t, ht.1.le, ht.2.le⟩
    have h := (hell {(x, theta)} isCompact_singleton).tendsto_at (x := (x, theta)) (mem_singleton _)
    change Tendsto (fun i => redLength F.S 0 p (Phi.map i x) (tau (subseq i) * t)) atTop
      (𝓝 (ell (x, projIcc 1 T hT.le t)))
    rw [projIcc_of_mem hT.le ⟨ht.1.le, ht.2.le⟩]
    convert h using 1
    rfl

theorem backward_flow_reducedLength_limit_scalar_pos
    (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 < tau n) (q : ℕ → F.M)
    (L : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    [PreconnectedSpace L.M]
    {subseq : ℕ → ℕ}
    (Phi : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ n in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source n ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G n t).inner x v w = (((backwardFlowSequence F tau htau q).term (subseq n)).S.metric t).inner
            (Phi.map n x) (mfderiv I I (Phi.map n) x v) (mfderiv I I (Phi.map n) x w))
    (hmetric : ∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
      ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        metricDerivNormSupOn K r (G n t) (L.S.metric t) R < epsilon)
    {T : ℝ} (hT : 1 < T) (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hell : ∀ Q : Set (L.M × Icc (1 : ℝ) T), IsCompact Q → TendstoUniformlyOn
      (fun n w => redLength F.S 0 p (Phi.map n w.1) (tau (subseq n) * w.2)) ell atTop Q)
    (hLip : ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ≥0,
      ∀ x ∈ riemannianClosedBallOf (L.S.metric 0) L.basepoint B,
      ∀ y ∈ riemannianClosedBallOf (L.S.metric 0) L.basepoint B,
      ∀ s t : Icc (1 : ℝ) T, |ell (x, s) - ell (y, t)| ≤
        (K : ℝ) * ((riemannianEDistOf (L.S.metric 0) x y).toReal + |(s : ℝ) - t|))
    (hescape : Tendsto (tau ∘ subseq) atTop atTop)
    (hconv : ∀ t ∈ Icc (1 - T) (0 : ℝ),
      ∃ C : Convergence.MetricConvergenceData (Phi.atTime
        (X := backwardFlowSequence F tau htau q) (L := L) t),
      ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData
        (Phi.atTime (X := backwardFlowSequence F tau htau q) (L := L) t) i)
    (hcomplete : ∀ t ∈ Icc (1 - T) (0 : ℝ), MetricComplete (L.atTime t))
    {t : ℝ} (ht : t ∈ Ioo 1 T) (x : L.M) :
    0 < metricScalarAt (L.S.metric (1 - t)) x := by
  have hmass : asymptoticReducedVolume F.S 0 p ≠ 1 :=
    (ancient_asymptoticReducedVolume_lt_one F hF p).ne
  let _ : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := neZero_finrank_of_isAncientKappaSolution F hF
  let _ : ConnectedSpace L.M := { toNonempty := ⟨L.basepoint⟩ }
  obtain ⟨hf, hsol, heq⟩ := backward_flow_reducedLength_limit_normalized_shrinker_and_mass
    F hF p tau htau q L Phi R G hG hmetric hT ell hell hLip hescape hconv hcomplete ht
  have hs := scalar_pos_of_normalizedShrinkerMass_ne_one hsol (by
    change normalizedShrinkerMass _ (fun x => ell (x, projIcc 1 T hT.le t)) ≠ 1
    rwa [heq]) x
  rw [metricScalarAt_scaleMetric, inv_inv] at hs
  exact (mul_pos_iff.mp hs).resolve_right (fun h => (not_lt_of_ge (zero_lt_one.trans ht.1).le) h.1) |>.2

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

section

noncomputable section
open Set Filter
namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Geometry.Metric.RicciSoliton
universe u uE uH
section EuclideanModel
variable {n : ℕ} {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} [I.Boundaryless]
attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

private theorem exists_backward_slice_normalized_shrinker_of_euclidean_model
    (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i)
    (hescape : Tendsto tau atTop atTop) (q : ℕ → F.M)
    {A : ℝ} (hbase : ∀ i, redLength F.S 0 p (q i) (tau i) ≤ A) :
    ∃ (P : PointedRiemannianManifold.{u, 0, uH} (I := I)) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ (Psi : Convergence.PointedRiemannianConvergenceMaps (backwardSliceSequence F tau htau q) P phi)
        (C : Convergence.MetricConvergenceData Psi),
        (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Psi i) ∧
        (∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric) ∧
        MetricComplete P ∧ ConnectedSpace P.M ∧
        (∀ x : P.M, 0 < metricScalarAt P.metric x) ∧
        (∀ x : P.M, metricAlgebraicCurvatureTensorAt P.metric x ∈
          algebraicCurvatureOperatorNonnegativeCone) ∧
        ∃ f : C^∞⟮I, P.M; ℝ⟯,
          Geometry.normalizedGradientRicciSoliton P.metric f ∧
          normalizedShrinkerMass P.metric f = asymptoticReducedVolume F.S 0 p ∧
          ∀ K : Set P.M, IsCompact K → TendstoUniformlyOn
            (fun i x => redLength F.S 0 p (Psi.map i x) (tau (phi i))) f atTop K := by
  let _ : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := neZero_finrank_of_isAncientKappaSolution F hF
  let sigma := fun i => tau i / 2
  have hsigma (i : ℕ) : 0 < sigma i := half_pos (htau i)
  have hsbase (i : ℕ) : redLength F.S 0 p (q i) (sigma i) ≤
      2 * (1 + Real.sqrt 3) ^ 2 * A := by
    as_aux_lemma =>
      have h := redLength_le_of_backward_time_le F hF p (q i)
        (s := tau i / 2) (hsigma i) (by linarith [htau i]) (hbase i)
      have heq : tau i / (tau i / 2) = 2 := by field_simp [(htau i).ne']
      simpa only [sigma, heq, mul_comm ((1 + Real.sqrt 3) ^ 2) 2] using h
  have hses : Tendsto sigma atTop atTop := hescape.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  obtain ⟨L, phi, hphi, Phi, hconn, hcomp, hconv, R, G, hG, hmetric,
    ell, _hnonneg, _hellbase, hLip, hell⟩ :=
    exists_backward_flow_reducedLength_limit_with_uniform_metric_convergence
      F hF p sigma hsigma q hsbase (T := 3) (by norm_num)
  let _ : ConnectedSpace L.M := hconn
  have hconv' (t : ℝ) (ht : t ∈ Icc (1 - 3) (0 : ℝ)) :=
    (hconv t ht.2).imp (fun C hC => hC.1)
  have hcomp' (t : ℝ) (ht : t ∈ Icc (1 - 3) (0 : ℝ)) := hcomp t ht.2
  have hsescape := hses.comp hphi.tendsto_atTop
  obtain ⟨hf, hsol, hmass⟩ := backward_flow_reducedLength_limit_normalized_shrinker_and_mass
    F hF p sigma hsigma q L Phi R G hG hmetric (by norm_num : (1 : ℝ) < 3)
    ell hell hLip hsescape hconv' hcomp' (t := 2) (by norm_num)
  have hpos := backward_flow_reducedLength_limit_scalar_pos
    F hF p sigma hsigma q L Phi R G hG hmetric (by norm_num : (1 : ℝ) < 3)
    ell hell hLip hsescape hconv' hcomp' (t := 2) (by norm_num)
  let P : PointedRiemannianManifold.{u, 0, uH} (I := I) :=
    { L.atTime (-1) with metric := scaleMetric (2 : ℝ)⁻¹ (by norm_num) (L.S.metric (-1)) }
  let Psi : Convergence.PointedRiemannianConvergenceMaps (backwardSliceSequence F tau htau q) P phi := {
    partialDiffeomorph := Phi.partialDiffeomorph
    source_exhausts := Phi.source_exhausts
    base_mem := Phi.base_mem
    basepoint_map := Phi.basepoint_map }
  have hmetric' : MetricCInfConvergenceOnCompacts (fun i => G i (-1))
      (L.S.metric (-1)) R := by
    as_aux_lemma =>
      intro K hK r epsilon hepsilon
      obtain ⟨N, hN⟩ := hmetric (-1) (-1) (fun _ ht => ht.2.trans (by norm_num)) K hK r epsilon hepsilon
      exact ⟨N, fun i hi => hN i hi (-1) ⟨le_rfl, le_rfl⟩⟩
  let GS := fun i => scaleMetric (2 : ℝ)⁻¹ (by norm_num) (G i (-1))
  have hscaled : MetricCInfConvergenceOnCompacts GS P.metric P.metric :=
    (metricCInfConvOnCompacts_scale_all (2 : ℝ)⁻¹ (by norm_num)
      (fun i => G i (-1)) (L.S.metric (-1)) R hmetric').change_reference P.metric
  have hscaledG : ∀ K : Set P.M, IsCompact K → ∀ᶠ i in atTop,
      ∃ U : Set P.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Psi.source i ∧
        ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (GS i).inner x v w = ((backwardSliceSequence F tau htau q).obj (phi i)).metric.inner
            (Psi.map i x) (mfderiv I I (Psi.map i) x v) (mfderiv I I (Psi.map i) x w) := by
    as_aux_lemma =>
      intro K hK
      filter_upwards [hG K hK] with i hi
      obtain ⟨U, hU, hKU, hUsrc, hGi⟩ := hi
      refine ⟨U, hU, hKU, hUsrc, ?_⟩
      intro x hx v w
      change (2 : ℝ)⁻¹ * (G i (-1)).inner x v w = _
      rw [hGi (-1) x hx v w, backwardFlowSequence_metric]
      have htime : sigma (phi i) * ((-1 : ℝ) - 1) = -tau (phi i) := by dsimp [sigma]; ring
      rw [htime]
      change (2 : ℝ)⁻¹ * ((sigma (phi i))⁻¹ *
        (F.S.metric (-tau (phi i))).inner (Phi.map i x)
          (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x w)) =
        (tau (phi i))⁻¹ * (F.S.metric (-tau (phi i))).inner (Phi.map i x)
          (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x w)
      dsimp only [sigma]
      have hscale (s : ℝ) : (2 : ℝ)⁻¹ * (s / 2)⁻¹ = s⁻¹ := by
        simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, ← mul_assoc,
          inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]
      rw [← mul_assoc, hscale]
  obtain ⟨C, hcanonical, href⟩ :=
    exists_canonicalMetricConvergenceData_of_metric_extension Psi GS hscaled hscaledG
  have hcone : ∀ x : P.M, metricAlgebraicCurvatureTensorAt P.metric x ∈
      algebraicCurvatureOperatorNonnegativeCone := by
    as_aux_lemma =>
      apply curvatureOperator_nonnegative_of_canonical_metricCGConvergence C hcanonical
      intro K _hK
      filter_upwards [] with i
      intro y _hy _hysrc
      change metricAlgebraicCurvatureTensorAt
        (scaleMetric (tau (phi i))⁻¹ (inv_pos.mpr (htau _))
          (F.S.metric (-tau (phi i)))) (Psi.map i y) ∈ _
      rw [metricAlgebraicCurvatureTensorAt_scaleMetric]
      apply algebraicCurvatureOperatorNonnegativeCone.smul_mem ?_ (inv_pos.mpr (htau _)).le
      apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff _ _).mpr
      intro m c v w
      simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04StandardAt_apply, metricRm04_apply] using
        hF.nonnegativeCurvatureOperator (-tau (phi i)) (neg_nonpos.mpr (htau _).le)
          (Psi.map i y) m c v w
  have hcomplete : MetricComplete P := by
    as_aux_lemma =>
      have hc : RiemannianMetricComplete (L.S.metric (-1)) := ⟨hcomp (-1) (by norm_num)⟩
      exact (hc.of_lower (by norm_num : (0 : ℝ) < 2⁻¹) (fun _ _ => le_rfl)).complete
  refine ⟨P, phi, hphi, Psi, C, hcanonical, href, hcomplete, hconn, ?_, hcone,
    ⟨fun x => ell (x, projIcc 1 3 (by norm_num) 2), hf⟩, ?_, ?_, ?_⟩
  · intro x
    change L.M at x
    change 0 < metricScalarAt (scaleMetric (2 : ℝ)⁻¹ (by norm_num) (L.S.metric (-1))) x
    rw [metricScalarAt_scaleMetric, inv_inv]
    exact mul_pos (by norm_num) (by simpa only [show (1 : ℝ) - 2 = -1 by norm_num] using hpos x)
  · change Geometry.normalizedGradientRicciSoliton
      (scaleMetric (2 : ℝ)⁻¹ (by norm_num) (L.S.metric (-1)))
      ⟨fun x => ell (x, projIcc 1 3 (by norm_num) 2), hf⟩
    simpa only [show (1 : ℝ) - 2 = -1 by norm_num] using hsol
  · change normalizedShrinkerMass
      (scaleMetric (2 : ℝ)⁻¹ (by norm_num) (L.S.metric (-1)))
      (fun x => ell (x, projIcc 1 3 (by norm_num) 2)) = _
    simpa only [show (1 : ℝ) - 2 = -1 by norm_num] using hmass
  · intro K hK
    let theta : Icc (1 : ℝ) 3 := ⟨2, by norm_num, by norm_num⟩
    have hc : Continuous (fun x : P.M => (x, theta)) := continuous_id.prodMk continuous_const
    have h := (hell ((fun x : P.M => (x, theta)) '' K) (hK.image hc)).comp (fun x : P.M => (x, theta))
    have h' := h.mono (show K ⊆ (fun x : P.M => (x, theta)) ⁻¹'
      ((fun x : P.M => (x, theta)) '' K) from fun x hx => mem_image_of_mem _ hx)
    have hscale (i : ℕ) : sigma (phi i) * (theta : ℝ) = tau (phi i) := by dsimp [sigma, theta]; ring
    change TendstoUniformlyOn
      (fun i x => redLength F.S 0 p (Phi.map i x) (tau (phi i)))
      (fun x => ell (x, projIcc 1 3 (by norm_num) 2)) atTop K
    rw [projIcc_of_mem (by norm_num : (1 : ℝ) ≤ 3) (show (2 : ℝ) ∈ Icc 1 3 by norm_num)]
    dsimp only [P, DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.atTime] at h' ⊢
    simpa only [Function.comp_def, hscale, theta] using h'

end EuclideanModel

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem exists_backward_slice_normalized_shrinker_of_reducedLength_bound
    (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i)
    (hescape : Tendsto tau atTop atTop) (q : ℕ → F.M)
    {A : ℝ} (hbase : ∀ i, redLength F.S 0 p (q i) (tau i) ≤ A) :
    ∃ (P : PointedRiemannianManifold.{u, uE, uH} (I := I)) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ (Psi : Convergence.PointedRiemannianConvergenceMaps (backwardSliceSequence F tau htau q) P phi)
        (C : Convergence.MetricConvergenceData Psi),
        (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Psi i) ∧
        (∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric) ∧
        MetricComplete P ∧ ConnectedSpace P.M ∧
        (∀ x : P.M, 0 < metricScalarAt P.metric x) ∧
        (∀ x : P.M, metricAlgebraicCurvatureTensorAt P.metric x ∈
          algebraicCurvatureOperatorNonnegativeCone) ∧
        ∃ f : C^∞⟮I, P.M; ℝ⟯,
          Geometry.normalizedGradientRicciSoliton P.metric f ∧
          normalizedShrinkerMass P.metric f = asymptoticReducedVolume F.S 0 p ∧
          ∀ K : Set P.M, IsCompact K → TendstoUniformlyOn
            (fun i x => redLength F.S 0 p (Psi.map i x) (tau (phi i))) f atTop K := by
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  let J := I.transContinuousLinearEquiv e
  let Phi : F.M ≃ₘ⟮I, J⟯ F.M := ContinuousLinearEquiv.toTransContinuousLinearEquiv I F.M e
  let G := F.pullback Phi.symm
  have hG : IsAncientKappaSolution kappa G := F.pullback_isAncientKappaSolution Phi.symm hF
  have hell (x : F.M) (t : ℝ) : redLength G.S 0 p x t = redLength F.S 0 p x t := by
    exact congrArg (fun a => a / (2 * Real.sqrt t)) (lCost_pullback_cross F.S Phi.symm 0 p x t)
  obtain ⟨P, phi, hphi, Psi, C, hcanonical, _href, hcomplete, hconnected,
    hpos, hcone, f, hsol, hmass, hpotential⟩ :=
    exists_backward_slice_normalized_shrinker_of_euclidean_model G hG p tau htau hescape q
      (fun i => (hell (q i) (tau i)).trans_le (hbase i))
  obtain ⟨L, rfl⟩ := PointedRiemannianManifold.transContinuousLinearEquiv_surjective e P
  change Convergence.PointedRiemannianConvergenceMaps ((backwardSliceSequence F tau htau q).transContinuousLinearEquiv e)
    (L.transContinuousLinearEquiv e) phi at Psi
  obtain ⟨C', hcanonical', href'⟩ :=
    Convergence.exists_canonicalMetricConvergenceData_of_transContinuousLinearEquiv e C hcanonical
  let Xi : L.M ≃ₘ⟮I, J⟯ L.M := ContinuousLinearEquiv.toTransContinuousLinearEquiv I L.M e
  let f' : C^∞⟮I, L.M; ℝ⟯ := f.comp Xi.toContMDiffMap
  have hcomplete' : RiemannianMetricComplete L.metric := by
    have h := RiemannianMetricComplete.pullbackCross (L.metric.transContinuousLinearEquiv e)
      Xi ⟨hcomplete⟩
    rwa [SmoothRiemannianMetric.pullback_transContinuousLinearEquiv] at h
  have hsol' : Geometry.normalizedGradientRicciSoliton L.metric f' := by
    refine ⟨hcomplete', ?_, ?_⟩
    · have h := Geometry.gradientRicciSoliton_pullbackCross hsol.2.1 Xi
      change Geometry.gradientRicciSoliton
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (L.metric.transContinuousLinearEquiv e) Xi) f' 1 at h
      rwa [SmoothRiemannianMetric.pullback_transContinuousLinearEquiv] at h
    · intro x
      have h := hsol.2.2 x
      change metricScalarAt (L.metric.transContinuousLinearEquiv e) x +
        Geometry.Operator.normGradSqFun (L.metric.transContinuousLinearEquiv e) f' x = f' x at h
      rwa [metricScalarAt_transContinuousLinearEquiv,
        Geometry.Operator.normGradSqFun_transContinuousLinearEquiv L.metric e f' x
          (f'.contMDiff.mdifferentiableAt (by simp))] at h
  refine ⟨L, phi, hphi, Psi.ofTransContinuousLinearEquiv e, C', hcanonical', href',
    hcomplete'.complete, hconnected, ?_, ?_, f', hsol', ?_, ?_⟩
  · intro x
    exact (metricScalarAt_transContinuousLinearEquiv L.metric e x).symm ▸ hpos x
  · intro x
    have hc : metricAlgebraicCurvatureTensorAt
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (L.metric.transContinuousLinearEquiv e) Xi) x ∈
          algebraicCurvatureOperatorNonnegativeCone := by
      apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff _ x).mpr
      intro m c v w
      simp_rw [metricRm04Standard_pullbackCross]
      exact (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
        (L.metric.transContinuousLinearEquiv e) x).mp (hcone x) m c _ _
    rwa [SmoothRiemannianMetric.pullback_transContinuousLinearEquiv] at hc
  · have hv : asymptoticReducedVolume G.S 0 p = asymptoticReducedVolume F.S 0 p := by
      unfold asymptoticReducedVolume
      apply iInf_congr
      intro t
      exact redVolume_transContinuousLinearEquiv F.S e 0 p t
    exact (normalizedShrinkerMass_transContinuousLinearEquiv L.metric e f').symm.trans
      (hmass.trans hv)
  · intro K hK
    apply (hpotential K hK).congr
    exact Filter.Eventually.of_forall fun i x _ => hell (Psi.map i x) (tau (phi i))

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalParabolicBallBounds.ScalarBallBaseScale
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.UniformJets
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.FixedDomain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalCommonExtraction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PullbackSectionalLowerLimit
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Nonnegative
public import DifferentialGeometry.Geometry.Curvature.ScalarControlsRm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CompactTimeComparison
public import DifferentialGeometry.Geometry.Metric.Convergence.ComparisonRestriction
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.OpenPullback

public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact

theorem exists_eventually_curvature_bound_of_terminal_scalar_le {kappa : ℝ}
    (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∀ A : ℝ, ∃ delta K : ℝ, 0 < delta ∧ 0 < K ∧
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ᶠ i in Filter.atTop,
            ∀ y : (X.term i).M, (X.term i).S.scalar 0 y ≤ A →
              Set.Icc (-delta) 0 ⊆ (X.interval i).carrier ∧
              ∀ t ∈ Set.Icc (-delta) 0,
                CurvatureOperator.Derivatives.curvDerivNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0 ((X.term i).S.metric t) y ≤ K := by
  obtain ⟨epsStar, c, C, hepsStar, hc, hC, hprop⟩ := local_propagation_of_modelBound hmod
  refine ⟨epsStar, hepsStar, fun eps heps hle sigma hsigma Phi hPhi A => ?_⟩
  let B : ℝ := 1 + max A (6 * Phi 0)
  have hPhi0 : 0 < Phi 0 := hPhi.pos 0
  have hB : 0 < B := by
    dsimp [B]
    linarith only [hPhi0, le_max_right A (6 * Phi 0)]
  refine ⟨c / B, (C * (B + 1)) ^ 2, div_pos hc hB, by positivity, fun X => ?_⟩
  filter_upwards [hprop eps heps hle sigma hsigma Phi hPhi X,
    X.scale_tendsto.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
    X.pinching_error_eventually hPhi (L0 := B) (eta := 1) one_pos]
    with i hcyl hscale hpinch
  intro y hy
  have hzero : (0 : ℝ) ∈ (X.interval i).carrier := by
    rw [X.carrier_eq i]
    exact ⟨by linarith only [X.depth_pos i], le_rfl⟩
  have hlow : -6 * Phi 0 ≤ (X.term i).S.scalar 0 y := by
    have h := neg_six_mul_phi_zero_le_scalar (hPhi.rescale (X.scale_pos i))
      (X.pinching i) (by simp [ThreeSpace]) hzero y
    have hres : DifferentialGeometry.Analysis.rescalePinchingFunction (X.scale i) Phi 0 = (X.scale i)⁻¹ * Phi 0 := by
      simp only [DifferentialGeometry.Analysis.rescalePinchingFunction, mul_zero]
    rw [hres] at h
    have hinv : (X.scale i)⁻¹ * Phi 0 ≤ Phi 0 := by
      have h1 : (X.scale i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hscale
      nlinarith only [h1, hPhi0]
    linarith only [h, hinv]
  let L : ℝ := 1 + |(X.term i).S.scalar 0 y|
  have hL1 : 1 ≤ L := by
    dsimp [L]
    linarith only [abs_nonneg ((X.term i).S.scalar 0 y)]
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hLB : L ≤ B := by
    have habs : |(X.term i).S.scalar 0 y| ≤ max A (6 * Phi 0) :=
      abs_le.mpr ⟨by linarith only [hlow, le_max_right A (6 * Phi 0)],
        hy.trans (le_max_left A (6 * Phi 0))⟩
    dsimp [L, B]
    linarith only [habs]
  have htime : c / B ≤ c / L := div_le_div_of_nonneg_left hc.le hL hLB
  have hs : (0 : ℝ) ∈ Set.Icc (-(X.depth i / 2)) 0 :=
    ⟨by linarith only [X.depth_pos i], le_rfl⟩
  obtain ⟨hcarrier, hcurv⟩ := hcyl 0 hs y
  have hsub : Set.Icc (-(c / B)) 0 ⊆ Set.Icc (0 - c / L) 0 := by
    intro t ht
    exact ⟨by linarith only [ht.1, htime], ht.2⟩
  refine ⟨hsub.trans hcarrier, fun t ht => ?_⟩
  have hmem : (y, t) ∈ frozenBackwardCylinder (X.term i).S y 0 c c L := by
    refine ⟨?_, hsub ht⟩
    change riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric 0) y y ≤ _
    rw [riemannianEDistOf_self]
    exact bot_le
  have herror : (Phi (4 * X.scale i * L) + Phi 0) / X.scale i < 1 :=
    hpinch L ⟨hL1, hLB⟩
  have hbound := (hcurv y t hmem).2.2
  have hrm : Real.sqrt (Noncollapsing.FlowMetricBall.rmNormSq (X.term i).S t y) ≤ C * (B + 1) := by
    refine hbound.trans ?_
    apply mul_le_mul_of_nonneg_left _ hC.le
    change L + (Phi (4 * X.scale i * L) + Phi 0) / X.scale i ≤ B + 1
    linarith only [hLB, herror]
  have hsquare := (Real.sqrt_le_iff.mp hrm).2
  exact hsquare

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem exists_eventually_curvature_bound_of_terminal_metric_scalar_le
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∀ A : ℝ, ∃ delta B : ℝ, 0 < delta ∧ 0 < B ∧
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            ∀ (L : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (f : ℕ → ℕ), StrictMono f →
              ∀ (F : Convergence.PointedRiemannianConvergenceMaps (X.toFlowSequence.atTime 0) L f)
                (C : Convergence.MetricConvergenceData F),
                (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i) →
                  ∀ K : Set L.M, IsCompact K →
                    (∀ x ∈ K, metricScalarAt L.metric x ≤ A) → ∀ᶠ i in atTop,
                      K ⊆ (F.partialDiffeomorph i).source ∧
                      Icc (-delta) 0 ⊆ (X.interval (f i)).carrier ∧
                      Ioo (-delta) 0 ⊆ (X.interval (f i)).regular ∧
                      ∀ t ∈ Icc (-delta) 0, ∀ x ∈ K,
                        CurvatureOperator.Derivatives.curvDerivNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0 ((X.term (f i)).S.metric t)
                          (F.partialDiffeomorph i x) ≤ B := by
  obtain ⟨epsStar, hepsStar, hprop⟩ :=
    exists_eventually_curvature_bound_of_terminal_scalar_le hmod
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi A
  obtain ⟨delta, B, hdelta, hB, hcurv⟩ :=
    hprop eps heps hle sigma hsigma Phi hPhi (A + 1)
  refine ⟨delta, B, hdelta, hB, ?_⟩
  intro X L f hf F C hcanonical K hK hlimit
  obtain ⟨N, hN⟩ := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.pointedScalar_uniform_on_compact_of_canonical_domains
    C hcanonical K hK 1 one_pos
  have hcurvSubseq := hf.tendsto_atTop.eventually (hcurv X)
  have hdepth := (X.depth_tendsto.comp hf.tendsto_atTop).eventually
    (eventually_ge_atTop delta)
  filter_upwards [eventually_ge_atTop N, hcurvSubseq, hdepth] with i hi hci hdi
  change delta ≤ X.depth (f i) at hdi
  refine ⟨(hN i hi).1, ?_, ?_, ?_⟩
  · intro t ht
    rw [X.carrier_eq (f i)]
    exact ⟨by linarith only [ht.1, hdi, hdelta], ht.2⟩
  · intro t ht
    rw [X.regular_eq (f i)]
    exact ⟨by linarith only [ht.1, hdi, hdelta], ht.2⟩
  · intro t ht x hx
    have herr := (abs_lt.mp ((hN i hi).2 x hx)).2
    have hscalarSource : (X.term (f i)).S.scalar 0 (F.partialDiffeomorph i x) ≤ A + 1 := by
      change metricScalarAt ((X.term (f i)).S.metric 0) (F.partialDiffeomorph i x) ≤ _
      have hlim := hlimit x hx
      change metricScalarAt ((X.term (f i)).S.metric 0) (F.partialDiffeomorph i x) -
        metricScalarAt L.metric x < 1 at herr
      linarith only [herr, hlim]
    exact (hci (F.partialDiffeomorph i x) hscalarSource).2 t ht

theorem exists_terminal_slab_curvature_bound
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X),
          ∃ delta B : ℝ, 0 < delta ∧ 0 < B ∧ delta ≤ 2 * modelDepth eps ∧
            ∀ K : Set L.space.M, IsCompact K → ∀ᶠ i in atTop,
              K ⊆ (L.maps.partialDiffeomorph i).source ∧
              Icc (-delta) 0 ⊆ (X.interval (L.subseq i)).carrier ∧
              Ioo (-delta) 0 ⊆ (X.interval (L.subseq i)).regular ∧
              ∀ t ∈ Icc (-delta) 0, ∀ x ∈ K,
                DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.rmNormSq (X.term (L.subseq i)) t
                  (L.maps.partialDiffeomorph i x) ≤ B := by
  obtain ⟨epsStar, hepsStar, hbound⟩ :=
    exists_eventually_curvature_bound_of_terminal_metric_scalar_le hmod
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X L
  obtain ⟨A, hA⟩ := L.scalar_bound
  obtain ⟨delta, B, hdelta, hB, hcurv⟩ := hbound eps heps hle sigma hsigma Phi hPhi A
  have hdepth : 0 < 2 * modelDepth eps := by
    apply mul_pos (by norm_num)
    exact inv_pos.mpr heps
  refine ⟨min delta (2 * modelDepth eps), B, lt_min hdelta hdepth, hB,
    min_le_right _ _, ?_⟩
  intro K hK
  filter_upwards [hcurv X L.space L.subseq L.strictMono L.maps L.converges
    L.canonical_domains K hK (fun x _ => hA x)] with i hi
  have hsub : Icc (-min delta (2 * modelDepth eps)) 0 ⊆ Icc (-delta) 0 :=
    Icc_subset_Icc (neg_le_neg (min_le_left _ _)) le_rfl
  refine ⟨hi.1, hsub.trans hi.2.1,
    (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) le_rfl).trans hi.2.2.1, ?_⟩
  intro t ht x hx
  exact (rmNormSq_eq_curvDerivNormSq X (L.subseq i) t
    (L.maps.partialDiffeomorph i x)).le.trans (hi.2.2.2 t (hsub ht) x hx)

theorem exists_eventually_curvature_bound_on_compact_of_terminal_metric_convergence
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          ∀ (L : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (f : ℕ → ℕ), StrictMono f →
            ∀ (F : Convergence.PointedRiemannianConvergenceMaps (X.toFlowSequence.atTime 0) L f)
              (C : Convergence.MetricConvergenceData F),
              (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i) →
                ∀ K : Set L.M, IsCompact K →
                  ∃ delta B : ℝ, 0 < delta ∧ 0 < B ∧ ∀ᶠ i in atTop,
                    K ⊆ (F.partialDiffeomorph i).source ∧
                    Icc (-delta) 0 ⊆ (X.interval (f i)).carrier ∧
                    Ioo (-delta) 0 ⊆ (X.interval (f i)).regular ∧
                    ∀ t ∈ Icc (-delta) 0, ∀ x ∈ K,
                      CurvatureOperator.Derivatives.curvDerivNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0 ((X.term (f i)).S.metric t)
                        (F.partialDiffeomorph i x) ≤ B := by
  obtain ⟨epsStar, hepsStar, hbound⟩ :=
    exists_eventually_curvature_bound_of_terminal_metric_scalar_le hmod
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X L f hf F C hcanonical K hK
  obtain ⟨A, hA⟩ := (hK.image (metricScalar_smooth L.metric).continuous).bddAbove
  obtain ⟨delta, B, hdelta, hB, hcurv⟩ := hbound eps heps hle sigma hsigma Phi hPhi A
  exact ⟨delta, B, hdelta, hB,
    hcurv X L f hf F C hcanonical K hK (fun x hx => hA ⟨x, hx, rfl⟩)⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem exists_eventually_curvature_jets_on_closed_ball_of_terminal_metric_convergence
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          ∀ P : Convergence.MetricCompactLimit (X.toFlowSequence.atTime 0),
            (∀ i, P.convergence.metrics.domain i =
              CanonicalMetricCompactness.canonicalSourceData P.maps i) →
              ∀ p : P.limit.M, ∀ radius : ℝ, 0 ≤ radius →
                ∃ delta : ℝ, 0 < delta ∧ ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧
                  ∀ᶠ i in atTop,
                    Icc (-delta) 0 ⊆ (X.interval (P.subseq i)).carrier ∧
                    Ioo (-delta) 0 ⊆ (X.interval (P.subseq i)).regular ∧
                    ∀ m : ℕ, ∀ t ∈ Icc (-delta) 0,
                      ∀ x ∈ riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric p radius,
                        Real.sqrt (nablaKRm04NormSqIntrinsic (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
                          (X.term (P.subseq i)).S m t (P.maps.partialDiffeomorph i x)) ≤ C m := by
  obtain ⟨epsStar, hepsStar, hcompact⟩ :=
    exists_eventually_curvature_bound_on_compact_of_terminal_metric_convergence hmod
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X P hcanonical p radius hradius
  have hcomplete : RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric :=
    ⟨MetricComplete.complete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit P.limit_complete⟩
  let K := riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric p (radius + 1)
  have hK : IsCompact K := hcomplete.closedEBall_isCompact p (radius + 1)
  obtain ⟨depthBound, B, hdepth, _hB, hbound⟩ := hcompact eps heps hle sigma hsigma
    Phi hPhi X P.limit P.subseq P.strictMono P.maps P.convergence.metrics hcanonical K hK
  have hslab : ∀ᶠ i in atTop,
      Icc (-depthBound) 0 ⊆ (X.interval (P.subseq i)).carrier ∧
      Ioo (-depthBound) 0 ⊆ (X.interval (P.subseq i)).regular ∧
      ∀ t ∈ Icc (-depthBound) 0, ∀ x ∈ K,
        DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.rmNormSq (X.term (P.subseq i)) t (P.maps.partialDiffeomorph i x) ≤ B := by
    filter_upwards [hbound] with i hi
    refine ⟨hi.2.1, hi.2.2.1, ?_⟩
    intro t ht x hx
    exact (rmNormSq_eq_curvDerivNormSq X (P.subseq i) t
      (P.maps.partialDiffeomorph i x)).le.trans (hi.2.2.2 t ht x hx)
  obtain ⟨C, hC, hjets⟩ :=
    DifferentialGeometry.RicciFlow.Estimates.source_curvature_jets_uniform_on_closed_ball
      P hcanonical (width := depthBound / 2) (half_pos hdepth) (half_lt_self hdepth)
      p hradius hslab
  refine ⟨depthBound / 2, half_pos hdepth, C, hC, ?_⟩
  filter_upwards [hslab, hjets] with i hi hji
  exact ⟨(Icc_subset_Icc (by linarith only [hdepth]) le_rfl).trans hi.1,
    (Ioo_subset_Ioo (by linarith only [hdepth]) le_rfl).trans hi.2.1, hji⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem exists_local_pullback_solutions_of_slab_curvature_bound
    {X : Compactness.Foundations.FlowSequence.{u}} (P : Convergence.MetricCompactLimit (X.atTime 0))
    (hcanonical : ∀ i, P.convergence.metrics.domain i =
      CanonicalMetricCompactness.canonicalSourceData P.maps i)
    {width depthBound : ℝ} (hw : 0 < width) (hwd : width < depthBound)
    (p : P.limit.M) {radius : ℝ} (hradius : 0 ≤ radius) {C₀ : ℝ}
    (hslab : ∀ᶠ i in atTop,
      Icc (-depthBound) 0 ⊆ (X.interval (P.subseq i)).carrier ∧
      Ioo (-depthBound) 0 ⊆ (X.interval (P.subseq i)).regular ∧
      ∀ t ∈ Icc (-depthBound) 0,
        ∀ x ∈ riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric p (radius + 1),
          DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.rmNormSq (X.term (P.subseq i)) t
            (P.maps.partialDiffeomorph i x) ≤ C₀)
    (U : TopologicalSpace.Opens P.limit.M)
    (hU : (U : Set P.limit.M) ⊆
      riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric p radius) :
    ∃ N : ℕ, ∃ S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U),
      (∀ i, IsSolutionOn (S i) (Analysis.TimeInterval.RealTimeInterval.closed (-width) 0 (by linarith))) ∧
      (∀ i, (U : Set P.limit.M) ⊆ (P.maps.partialDiffeomorph (i + N)).source) ∧
      (∀ i t (x : U) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
        ((S i).metric t).inner x v w =
          ((X.term (P.subseq (i + N))).S.metric t).inner
            (P.maps.partialDiffeomorph (i + N) x)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N)) x v)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N)) x w)) ∧
      DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts (fun i => (S i).metric 0)
        (P.limit.metric.restrictOpen U) (P.limit.metric.restrictOpen U) ∧
      ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧
        ∀ i m t, t ∈ Icc (-width) 0 → ∀ x : U,
          CurvatureOperator.Derivatives.curvDerivNorm m ((S i).metric t) x ≤ C m := by
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U.isOpen)
  obtain ⟨C, hC, hjets⟩ :=
    DifferentialGeometry.RicciFlow.Estimates.source_curvature_jets_uniform_on_closed_ball
      P hcanonical hw hwd p hradius hslab
  have hcomplete : RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric :=
    ⟨MetricComplete.complete P.limit P.limit_complete⟩
  obtain ⟨Ns, hs⟩ := P.maps.source_subset (hcomplete.closedEBall_isCompact p radius)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hslab.and hjets).and (eventually_ge_atTop Ns))
  have hsource (i : ℕ) : (U : Set P.limit.M) ⊆
      (P.maps.partialDiffeomorph (i + N)).source :=
    hU.trans (hs (i + N) (hN (i + N) (by omega)).2)
  let D := Analysis.TimeInterval.RealTimeInterval.closed (-width) 0 (by linarith : -width ≤ 0)
  have hpull (i : ℕ) : ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U),
      IsSolutionOn S D ∧ ∀ t (x : U) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
        (S.metric t).inner x v w =
          ((X.term (P.subseq (i + N))).S.metric t).inner
            (P.maps.partialDiffeomorph (i + N) x)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N)) x v)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N)) x w) := by
    obtain ⟨S', hS', hmetric⟩ := Compactness.Solutions.exists_local_solution_of_partialDiffeomorph
      (X.term (P.subseq (i + N))).S (X.term (P.subseq (i + N))).isSolution
      (P.maps.partialDiffeomorph (i + N)) U (hsource i)
    refine ⟨S', isSolutionOn_timeRestrict hS' ?_ ?_, hmetric⟩
    · exact (Icc_subset_Icc (by linarith) le_rfl).trans (hN (i + N) (by omega)).1.1.1
    · exact (Ioo_subset_Ioo (by linarith) le_rfl).trans (hN (i + N) (by omega)).1.1.2.1
  choose S hS hmetric using hpull
  refine ⟨N, S, hS, hsource, hmetric, ?_, C, hC, ?_⟩
  · exact Convergence.metricCInfConvergenceOnCompacts_of_pointed_pullback
      P.maps P.convergence.metrics hcanonical U N hsource
      (fun i => (S i).metric 0) (fun i => hmetric i 0)
  · intro i m t ht x
    have he := @CurvatureOperator.Derivatives.curvDerivNorm_eq_of_partialDiffeomorph_restriction ThreeSpace ThreeSpace
      P.limit.M (X.term (P.subseq (i + N))).M _ _ _ _ DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
      P.limit.topology P.limit.charted P.limit.smooth P.limit.t2
      (X.term (P.subseq (i + N))).topology (X.term (P.subseq (i + N))).charted
      (X.term (P.subseq (i + N))).smooth (X.term (P.subseq (i + N))).t2
      (P.maps.partialDiffeomorph (i + N)) U (hsource i) ((S i).metric t)
      ((X.term (P.subseq (i + N))).S.metric t) (hmetric i t) m x
    have hnorm := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.curvNormSq_eq
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.term (P.subseq (i + N))).S m t
      (P.maps.partialDiffeomorph (i + N) x)
    exact he.trans_le ((congrArg Real.sqrt hnorm).trans_le
      ((hN (i + N) (by omega)).1.2 m t ht x (hU x.property)))

theorem exists_local_pullback_solutions_of_terminal_scalar_bound
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∀ A : ℝ, ∃ delta : ℝ, ∃ hd : 0 < delta,
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            ∀ P : Convergence.MetricCompactLimit (X.toFlowSequence.atTime 0),
              (∀ i, P.convergence.metrics.domain i =
                CanonicalMetricCompactness.canonicalSourceData P.maps i) →
              (∀ x : P.limit.M, metricScalarAt P.limit.metric x ≤ A) →
              ∀ p : P.limit.M, ∀ radius : ℝ, 0 ≤ radius →
                ∀ U : TopologicalSpace.Opens P.limit.M,
                  (U : Set P.limit.M) ⊆
                    riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric p radius →
                  ∃ N : ℕ, ∃ S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U),
                    (∀ i, IsSolutionOn (S i) (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith))) ∧
                    (∀ i, (U : Set P.limit.M) ⊆
                      (P.maps.partialDiffeomorph (i + N)).source) ∧
                    (∀ i t (x : U) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
                      ((S i).metric t).inner x v w =
                        ((X.term (P.subseq (i + N))).S.metric t).inner
                          (P.maps.partialDiffeomorph (i + N) x)
                          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N)) x v)
                          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N)) x w)) ∧
                    DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts (fun i => (S i).metric 0)
                      (P.limit.metric.restrictOpen U) (P.limit.metric.restrictOpen U) ∧
                    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧
                      ∀ i m t, t ∈ Icc (-delta) 0 → ∀ x : U,
                        CurvatureOperator.Derivatives.curvDerivNorm m ((S i).metric t) x ≤ C m := by
  obtain ⟨epsStar, hepsStar, hbound⟩ :=
    exists_eventually_curvature_bound_of_terminal_metric_scalar_le hmod
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi A
  obtain ⟨depthBound, B, hdepth, _hB, hcurv⟩ := hbound eps heps hle sigma hsigma Phi hPhi A
  refine ⟨depthBound / 2, half_pos hdepth, ?_⟩
  intro X P hcanonical hscalar p radius hradius U hU
  have hcomplete : RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric :=
    ⟨MetricComplete.complete P.limit P.limit_complete⟩
  have hslab : ∀ᶠ i in atTop,
      Icc (-depthBound) 0 ⊆ (X.interval (P.subseq i)).carrier ∧
      Ioo (-depthBound) 0 ⊆ (X.interval (P.subseq i)).regular ∧
      ∀ t ∈ Icc (-depthBound) 0,
        ∀ x ∈ riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric p (radius + 1),
          DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.rmNormSq (X.term (P.subseq i)) t
            (P.maps.partialDiffeomorph i x) ≤ B := by
    filter_upwards [hcurv X P.limit P.subseq P.strictMono P.maps P.convergence.metrics
      hcanonical _ (hcomplete.closedEBall_isCompact p (radius + 1))
      (fun x _ => hscalar x)] with i hi
    refine ⟨hi.2.1, hi.2.2.1, ?_⟩
    intro t ht x hx
    exact (rmNormSq_eq_curvDerivNormSq X (P.subseq i) t
      (P.maps.partialDiffeomorph i x)).le.trans (hi.2.2.2 t ht x hx)
  exact exists_local_pullback_solutions_of_slab_curvature_bound P hcanonical
    (half_pos hdepth) (half_lt_self hdepth) p hradius hslab U hU

theorem exists_local_pullback_solutions_of_terminal_metric_convergence
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          ∀ P : Convergence.MetricCompactLimit (X.toFlowSequence.atTime 0),
            (∀ i, P.convergence.metrics.domain i =
              CanonicalMetricCompactness.canonicalSourceData P.maps i) →
              ∀ p : P.limit.M, ∀ radius : ℝ, 0 ≤ radius →
                ∀ U : TopologicalSpace.Opens P.limit.M,
                  (U : Set P.limit.M) ⊆
                    riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric p radius →
                  ∃ delta : ℝ, ∃ hd : 0 < delta, ∃ N : ℕ,
                    ∃ S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U),
                      (∀ i, IsSolutionOn (S i) (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith))) ∧
                      (∀ i, (U : Set P.limit.M) ⊆
                        (P.maps.partialDiffeomorph (i + N)).source) ∧
                      (∀ i t (x : U) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
                        ((S i).metric t).inner x v w =
                          ((X.term (P.subseq (i + N))).S.metric t).inner
                            (P.maps.partialDiffeomorph (i + N) x)
                            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N)) x v)
                            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N)) x w)) ∧
                      (∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧
                        ∀ i m t, t ∈ Icc (-delta) 0 → ∀ x : U,
                          Real.sqrt (nablaKRm04NormSqIntrinsic (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
                            (X.term (P.subseq (i + N))).S m t
                            (P.maps.partialDiffeomorph (i + N) x)) ≤ C m) := by
  obtain ⟨epsStar, hepsStar, hjets⟩ :=
    exists_eventually_curvature_jets_on_closed_ball_of_terminal_metric_convergence hmod
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X P hcanonical p radius hradius U hU
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U.isOpen)
  have hcomplete : RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric :=
    ⟨MetricComplete.complete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit P.limit_complete⟩
  let K := riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric p radius
  have hK : IsCompact K := hcomplete.closedEBall_isCompact p radius
  obtain ⟨delta, hdelta, C, hC, hbound⟩ :=
    hjets eps heps hle sigma hsigma Phi hPhi X P hcanonical p radius hradius
  obtain ⟨Nsource, hsource⟩ := P.maps.source_subset hK
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hbound.and (eventually_ge_atTop Nsource))
  have htail (i : ℕ) := hN (i + N) (Nat.le_add_left N i)
  have hsourceU (i : ℕ) : (U : Set P.limit.M) ⊆
      (P.maps.partialDiffeomorph (i + N)).source :=
    hU.trans (hsource (i + N) (htail i).2)
  let D := Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (neg_nonpos.mpr hdelta.le)
  have hpull (i : ℕ) :
      ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U),
        IsSolutionOn S D ∧ ∀ t (x : U) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
          (S.metric t).inner x v w =
            ((X.term (P.subseq (i + N))).S.metric t).inner
              (P.maps.partialDiffeomorph (i + N) x)
              (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N)) x v)
              (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N)) x w) := by
    obtain ⟨S', hS', hmetric⟩ := Compactness.Solutions.exists_local_solution_of_partialDiffeomorph
      (X.term (P.subseq (i + N))).S (X.term (P.subseq (i + N))).isSolution
      (P.maps.partialDiffeomorph (i + N)) U (hsourceU i)
    exact ⟨S', isSolutionOn_timeRestrict hS'
      (htail i).1.1 (htail i).1.2.1, hmetric⟩
  let S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U) := fun i => (hpull i).choose
  refine ⟨delta, hdelta, N, S, ?_, hsourceU, ?_, C, hC, ?_⟩
  · exact fun i => (hpull i).choose_spec.1
  · exact fun i => (hpull i).choose_spec.2
  · exact fun i m t ht x => (htail i).1.2.2 m t ht x (hU x.property)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem exists_local_pullback_curvature_bounds_of_terminal_metric_convergence
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          ∀ P : Convergence.MetricCompactLimit (X.toFlowSequence.atTime 0),
            (∀ i, P.convergence.metrics.domain i =
              CanonicalMetricCompactness.canonicalSourceData P.maps i) →
              ∀ p : P.limit.M, ∀ radius : ℝ, 0 ≤ radius →
                ∀ U : TopologicalSpace.Opens P.limit.M,
                  (U : Set P.limit.M) ⊆
                    riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric p radius →
                  ∃ delta : ℝ, ∃ hd : 0 < delta, ∃ N : ℕ,
                    ∃ S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U),
                      (∀ i, IsSolutionOn (S i) (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith))) ∧
                      (∀ i, (U : Set P.limit.M) ⊆
                        (P.maps.partialDiffeomorph (i + N)).source) ∧
                      (∀ i t (x : U) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
                        ((S i).metric t).inner x v w =
                          ((X.term (P.subseq (i + N))).S.metric t).inner
                            (P.maps.partialDiffeomorph (i + N) x)
                            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N)) x v)
                            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N)) x w)) ∧
                      DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts (fun i => (S i).metric 0)
                        (P.limit.metric.restrictOpen U) (P.limit.metric.restrictOpen U) ∧
                      (∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧
                        ∀ i m t, t ∈ Icc (-delta) 0 → ∀ x : U,
                          CurvatureOperator.Derivatives.curvDerivNorm m ((S i).metric t) x ≤ C m) := by
  obtain ⟨epsStar, hepsStar, hlocal⟩ :=
    exists_local_pullback_solutions_of_terminal_metric_convergence hmod
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X P hcanonical p radius hradius U hU
  obtain ⟨delta, hd, N, S, hS, hsource, hmetric, C, hC, hjet⟩ :=
    hlocal eps heps hle sigma hsigma Phi hPhi X P hcanonical p radius hradius U hU
  have hterminal := Convergence.metricCInfConvergenceOnCompacts_of_pointed_pullback
    P.maps P.convergence.metrics hcanonical U N hsource
    (fun i => (S i).metric 0) (fun i => hmetric i 0)
  refine ⟨delta, hd, N, S, hS, hsource, hmetric, hterminal, C, hC, ?_⟩
  intro i m t ht x
  let _ : TopologicalSpace (X.term (P.subseq (i + N))).M :=
    (X.term (P.subseq (i + N))).topology
  let _ : ChartedSpace ThreeSpace (X.term (P.subseq (i + N))).M :=
    (X.term (P.subseq (i + N))).charted
  let _ : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (X.term (P.subseq (i + N))).M :=
    (X.term (P.subseq (i + N))).smooth
  let _ : T2Space (X.term (P.subseq (i + N))).M :=
    (X.term (P.subseq (i + N))).t2
  have he : CurvatureOperator.Derivatives.curvDerivNorm m ((S i).metric t) x =
      CurvatureOperator.Derivatives.curvDerivNorm m ((X.term (P.subseq (i + N))).S.metric t)
        (P.maps.partialDiffeomorph (i + N) x) :=
    @CurvatureOperator.Derivatives.curvDerivNorm_eq_of_partialDiffeomorph_restriction ThreeSpace ThreeSpace
      P.limit.M (X.term (P.subseq (i + N))).M _ _ _ _ DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
      P.limit.topology P.limit.charted P.limit.smooth P.limit.t2
      (X.term (P.subseq (i + N))).topology (X.term (P.subseq (i + N))).charted
      (X.term (P.subseq (i + N))).smooth (X.term (P.subseq (i + N))).t2
      (P.maps.partialDiffeomorph (i + N)) U (hsource i) ((S i).metric t)
      ((X.term (P.subseq (i + N))).S.metric t) (hmetric i t) m x
  have hs := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.curvNormSq_eq
    (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.term (P.subseq (i + N))).S m t
      (P.maps.partialDiffeomorph (i + N) x)
  exact he.trans_le ((congrArg Real.sqrt hs).trans_le (hjet i m t ht x))

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem exists_local_metric_subsequence_of_terminal_metric_convergence
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          ∀ P : Convergence.MetricCompactLimit (X.toFlowSequence.atTime 0),
            (∀ i, P.convergence.metrics.domain i =
              CanonicalMetricCompactness.canonicalSourceData P.maps i) →
              ∀ p : P.limit.M, ∀ radius : ℝ, 0 ≤ radius →
                ∀ U : TopologicalSpace.Opens P.limit.M,
                  (U : Set P.limit.M) ⊆
                    riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric p radius →
                  ∃ delta : ℝ, ∃ hd : 0 < delta, ∃ N : ℕ,
                    ∃ S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U),
                      (∀ i, IsSolutionOn (S i) (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith))) ∧
                      (∀ i, (U : Set P.limit.M) ⊆
                        (P.maps.partialDiffeomorph (i + N)).source) ∧
                      (∀ i t (x : U) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
                        ((S i).metric t).inner x v w =
                          ((X.term (P.subseq (i + N))).S.metric t).inner
                            (P.maps.partialDiffeomorph (i + N) x)
                            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N)) x v)
                            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N)) x w)) ∧
                      DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts (fun i => (S i).metric 0)
                        (P.limit.metric.restrictOpen U) (P.limit.metric.restrictOpen U) ∧
                      (∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧
                        ∀ i m t, t ∈ Icc (-delta) 0 → ∀ x : U,
                          CurvatureOperator.Derivatives.curvDerivNorm m ((S i).metric t) x ≤ C m) ∧
                      (∃ rho : ℕ → ℕ, StrictMono rho ∧
                        ∃ g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U,
                          g 0 = P.limit.metric.restrictOpen U ∧ ∀ K : Set U, IsCompact K → ∀ p : ℕ,
                            ∀ epsilon : ℝ, 0 < epsilon → ∃ n : ℕ,
                              ∀ i ≥ n, ∀ t ∈ Icc (-delta / 2) 0,
                                DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p ((S (rho i)).metric t)
                                  (g t) (P.limit.metric.restrictOpen U) < epsilon) := by
  obtain ⟨epsStar, hepsStar, hlocal⟩ :=
    exists_local_pullback_curvature_bounds_of_terminal_metric_convergence hmod
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X P hcanonical p radius hradius U hU
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U.isOpen)
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  obtain ⟨delta, hd, N, S, hS, hsource, hmetric, hterminal, C, hC, hjet⟩ :=
    hlocal eps heps hle sigma hsigma Phi hPhi X P hcanonical p radius hradius U hU
  have hslab : Icc (-delta / 2) 0 ⊆
      (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith)).carrier := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have hreg : Ico (-delta / 2) 0 ⊆
      (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith)).regular := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have hextract := exists_metric_subsequence_on_closed_interval_of_terminal_convergence
    S hS (P.limit.metric.restrictOpen U) (show -delta / 2 < 0 by linarith)
    hslab hreg hterminal (by
      intro K _hK q
      exact ⟨C q, hC q, Eventually.of_forall fun i t ht x _ =>
        hjet i q t ⟨by linarith [ht.1], ht.2⟩ x⟩)
  exact ⟨delta, hd, N, S, hS, hsource, hmetric, hterminal,
    ⟨C, hC, hjet⟩, hextract⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem exists_local_backward_flow_of_terminal_metric_convergence
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          ∀ P : Convergence.MetricCompactLimit (X.toFlowSequence.atTime 0),
            (∀ i, P.convergence.metrics.domain i =
              CanonicalMetricCompactness.canonicalSourceData P.maps i) →
              ∀ p : P.limit.M, ∀ radius : ℝ, 0 ≤ radius →
                ∀ U : TopologicalSpace.Opens P.limit.M,
                  (U : Set P.limit.M) ⊆
                    riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric p radius → p ∈ U →
                  ∃ delta : ℝ, ∃ hd : 0 < delta, ∃ N : ℕ,
                    ∃ S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U),
                      (∀ i, IsSolutionOn (S i) (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith))) ∧
                      (∀ i, (U : Set P.limit.M) ⊆
                        (P.maps.partialDiffeomorph (i + N)).source) ∧
                      (∀ i t (x : U) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
                        ((S i).metric t).inner x v w =
                          ((X.term (P.subseq (i + N))).S.metric t).inner
                            (P.maps.partialDiffeomorph (i + N) x)
                            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N)) x v)
                            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N)) x w)) ∧
                      DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts (fun i => (S i).metric 0)
                        (P.limit.metric.restrictOpen U) (P.limit.metric.restrictOpen U) ∧
                      (∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧
                        ∀ i m t, t ∈ Icc (-delta) 0 → ∀ x : U,
                          CurvatureOperator.Derivatives.curvDerivNorm m ((S i).metric t) x ≤ C m) ∧
                      (∃ rho : ℕ → ℕ, StrictMono rho ∧
                        ∃ g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U,
                          g 0 = P.limit.metric.restrictOpen U ∧
                          IsSolutionOn ({ metric := g } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U)) (Analysis.TimeInterval.RealTimeInterval.closed (-delta / 2) 0 (by linarith)) ∧
                          ∀ K : Set U, IsCompact K → ∀ p : ℕ,
                            ∀ epsilon : ℝ, 0 < epsilon → ∃ n : ℕ,
                              ∀ i ≥ n, ∀ t ∈ Icc (-delta / 2) 0,
                                DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p ((S (rho i)).metric t)
                                  (g t) (P.limit.metric.restrictOpen U) < epsilon) := by
  obtain ⟨epsStar, hepsStar, hlocal⟩ :=
    exists_local_metric_subsequence_of_terminal_metric_convergence hmod
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X P hcanonical p radius hradius U hU hpU
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U.isOpen)
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  obtain ⟨delta, hd, N, S, hS, hsource, hmetric, hterminal, hjets,
    rho, hrho, g, hg0, hconv⟩ :=
    hlocal eps heps hle sigma hsigma Phi hPhi X P hcanonical p radius hradius U hU
  let Q : PointedRiemannianManifold (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) := {
    M := U
    topology := inferInstance
    charted := inferInstance
    smooth := inferInstance
    sigmaCompact := inferInstance
    t2 := inferInstance
    t2TangentBundle := inferInstance
    basepoint := ⟨p, hpU⟩
    metric := P.limit.metric.restrictOpen U }
  have hslab : Icc (-delta / 2) 0 ⊆
      (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith)).carrier := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have hreg : Ico (-delta / 2) 0 ⊆
      (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith)).regular := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have hsolution := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.isSolutionOn_of_fixed_domain_metric_convergence Q S hS
    (show -delta / 2 < 0 by linarith) hslab (Ioo_subset_Ico_self.trans hreg)
    rho hrho g hconv (by
      intro K hK p
      exact Eventually.of_forall fun i => by
        obtain ⟨L, _hL, hb⟩ := exists_metric_time_lipschitz_constant_on_compact_of_solution
          (S i) (hS i) (show -delta / 2 < 0 by linarith) hslab hreg Q.metric hK p
        exact ⟨L, fun s hs t ht q hq x hx => hb q hq s hs t ht x hx⟩)
  exact ⟨delta, hd, N, S, hS, hsource, hmetric, hterminal, hjets,
    rho, hrho, g, hg0, hsolution, hconv⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem exists_compatible_local_backward_flows_of_terminal_scalar_bound
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∀ A : ℝ, ∃ delta : ℝ, ∃ hd : 0 < delta,
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          ∀ P : Convergence.MetricCompactLimit (X.toFlowSequence.atTime 0),
            (∀ i, P.convergence.metrics.domain i =
              CanonicalMetricCompactness.canonicalSourceData P.maps i) →
            (∀ x : P.limit.M, metricScalarAt P.limit.metric x ≤ A) →
            ∀ U : ℕ → TopologicalSpace.Opens P.limit.M,
              (∀ n, P.limit.basepoint ∈ U n) →
              (∀ n, (U n : Set P.limit.M) ⊆
                riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric P.limit.basepoint ((n : ℝ) + 1)) →
              ∃ N : ℕ → ℕ,
                ∃ S : ∀ n, ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U n),
                  (∀ n i, IsSolutionOn (S n i) (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith))) ∧
                  (∀ n i, (U n : Set P.limit.M) ⊆
                    (P.maps.partialDiffeomorph (i + N n)).source) ∧
                  (∀ n i t (x : U n) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
                    ((S n i).metric t).inner x v w =
                      ((X.term (P.subseq (i + N n))).S.metric t).inner
                        (P.maps.partialDiffeomorph (i + N n) x)
                        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) x v)
                        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) x w)) ∧
                  ∃ rho : ℕ → ℕ, StrictMono rho ∧
                    ∃ g : ∀ n, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (U n),
                      (∀ n, g n 0 = P.limit.metric.restrictOpen (U n)) ∧
                      (∀ n, IsSolutionOn ({ metric := g n } :
                        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U n)) (Analysis.TimeInterval.RealTimeInterval.closed (-delta / 2) 0
                            (by linarith))) ∧
                      (∀ n, ∀ K : Set (U n), IsCompact K → ∀ p : ℕ,
                        ∀ epsilon : ℝ, 0 < epsilon → ∃ j : ℕ, ∀ i ≥ j,
                          ∀ t ∈ Icc (-delta / 2) 0,
                            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p ((S n (rho i - N n)).metric t)
                              (g n t) (P.limit.metric.restrictOpen (U n)) < epsilon) ∧
                      (∀ n m, ∀ W : TopologicalSpace.Opens P.limit.M,
                        (hWn : W ≤ U n) → (hWm : W ≤ U m) →
                        ∀ t, t ∈ Icc (-delta / 2) 0 →
                          (g n t).restrictOpenOfSubset hWn =
                            (g m t).restrictOpenOfSubset hWm) := by
  obtain ⟨epsStar, hepsStar, hlocal⟩ :=
    exists_local_pullback_solutions_of_terminal_scalar_bound hmod
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi A
  obtain ⟨delta, hd, hlocalA⟩ := hlocal eps heps hle sigma hsigma Phi hPhi A
  refine ⟨delta, hd, ?_⟩
  intro X P hcanonical hscalar U hpU hU
  let _ (n : ℕ) : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (U n).isOpen)
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  have hlocalU (n : ℕ) :=
    hlocalA X P hcanonical hscalar
      P.limit.basepoint ((n : ℝ) + 1) (by positivity) (U n) (hU n)
  choose N S hS hsource hmetric hterminal C hC hjet using hlocalU
  have hslab : Icc (-delta / 2) 0 ⊆
      (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith)).carrier := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have hreg : Ico (-delta / 2) 0 ⊆
      (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith)).regular := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨rho, hrho, g, hg0, hgsol, hconv, hoverlap⟩ :=
    exists_common_solution_subsequence_on_terminal_maps_of_terminal_convergence
      X.toFlowSequence P U hpU
      (fun _ => Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith))
      S hS (fun n => P.limit.metric.restrictOpen (U n))
      (fun _ => -delta / 2) (fun _ => 0) (fun _ => by linarith)
      (fun _ => hslab) (fun _ => hreg) hterminal (by
        intro n K _hK q
        exact ⟨C n q, hC n q, Eventually.of_forall fun i t ht x _ =>
          hjet n i q t ⟨by linarith [ht.1], ht.2⟩ x⟩)
      N hsource (fun n i t x v w _ht _hx => hmetric n i t x v w)
  exact ⟨N, S, hS, hsource, hmetric, rho, hrho, g, hg0, hgsol, hconv,
    fun n m W hn hm t ht => hoverlap n m W hn hm t ht ht⟩

private theorem compatible_backward_flows_on_bounded_open_sets
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          ∀ P : Convergence.MetricCompactLimit (X.toFlowSequence.atTime 0),
            (∀ i, P.convergence.metrics.domain i =
              CanonicalMetricCompactness.canonicalSourceData P.maps i) →
            ∀ U : ℕ → TopologicalSpace.Opens P.limit.M,
              (∀ n, P.limit.basepoint ∈ U n) →
              (∀ n, (U n : Set P.limit.M) ⊆
                riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric P.limit.basepoint ((n : ℝ) + 1)) →
              ∃ delta : ℕ → ℝ, ∃ hd : ∀ n, 0 < delta n, ∃ N : ℕ → ℕ,
                ∃ S : ∀ n, ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U n),
                  (∀ n i, IsSolutionOn (S n i) (Analysis.TimeInterval.RealTimeInterval.closed (-delta n) 0 (by have := hd n; linarith))) ∧
                  (∀ n i, (U n : Set P.limit.M) ⊆
                    (P.maps.partialDiffeomorph (i + N n)).source) ∧
                  (∀ n i t (x : U n) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
                    ((S n i).metric t).inner x v w =
                      ((X.term (P.subseq (i + N n))).S.metric t).inner
                        (P.maps.partialDiffeomorph (i + N n) x)
                        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) x v)
                        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) x w)) ∧
                  ∃ rho : ℕ → ℕ, StrictMono rho ∧
                    ∃ g : ∀ n, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (U n),
                      (∀ n, g n 0 = P.limit.metric.restrictOpen (U n)) ∧
                      (∀ n, IsSolutionOn ({ metric := g n } :
                        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U n)) (Analysis.TimeInterval.RealTimeInterval.closed (-delta n / 2) 0
                            (by have := hd n; linarith))) ∧
                      (∀ n, ∀ K : Set (U n), IsCompact K → ∀ p : ℕ,
                        ∀ epsilon : ℝ, 0 < epsilon → ∃ j : ℕ, ∀ i ≥ j,
                          ∀ t ∈ Icc (-delta n / 2) 0,
                            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p ((S n (rho i - N n)).metric t)
                              (g n t) (P.limit.metric.restrictOpen (U n)) < epsilon) ∧
                      (∀ n m, ∀ W : TopologicalSpace.Opens P.limit.M,
                        (hWn : W ≤ U n) → (hWm : W ≤ U m) →
                        ∀ t, t ∈ Icc (-delta n / 2) 0 → t ∈ Icc (-delta m / 2) 0 →
                          (g n t).restrictOpenOfSubset hWn =
                            (g m t).restrictOpenOfSubset hWm) := by
  obtain ⟨epsStar, hepsStar, hlocal⟩ :=
    exists_local_pullback_curvature_bounds_of_terminal_metric_convergence hmod
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X P hcanonical U hpU hU
  let _ (n : ℕ) : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (U n).isOpen)
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  have hlocalU (n : ℕ) :=
    hlocal eps heps hle sigma hsigma Phi hPhi X P hcanonical
      P.limit.basepoint ((n : ℝ) + 1)
        (add_nonneg (Nat.cast_nonneg n) zero_le_one) (U n) (hU n)
  choose delta hd N S hS hsource hmetric hterminal C hC hjet using hlocalU
  have hslab (n : ℕ) : Icc (-delta n / 2) 0 ⊆
      (Analysis.TimeInterval.RealTimeInterval.closed (-delta n) 0 (neg_nonpos.mpr (hd n).le)).carrier := by
    intro t ht
    exact ⟨by linarith only [hd n, ht.1], ht.2⟩
  have hreg (n : ℕ) : Ico (-delta n / 2) 0 ⊆
      (Analysis.TimeInterval.RealTimeInterval.closed (-delta n) 0 (neg_nonpos.mpr (hd n).le)).regular := by
    intro t ht
    exact ⟨by linarith only [hd n, ht.1], ht.2⟩
  obtain ⟨rho, hrho, g, hg0, hgsol, hconv, hoverlap⟩ :=
    exists_common_solution_subsequence_on_terminal_maps_of_terminal_convergence
      X.toFlowSequence P U hpU
      (fun n => Analysis.TimeInterval.RealTimeInterval.closed (-delta n) 0 (neg_nonpos.mpr (hd n).le))
      S hS (fun n => P.limit.metric.restrictOpen (U n))
      (fun n => -delta n / 2) (fun _ => 0) (fun n => by linarith only [hd n])
      hslab hreg hterminal (by
        intro n K _hK q
        exact ⟨C n q, hC n q, Eventually.of_forall fun i t ht x _ =>
          hjet n i q t ⟨by linarith only [hd n, ht.1], ht.2⟩ x⟩)
      N hsource (fun n i t x v w _ht _hx => hmetric n i t x v w)
  exact ⟨delta, hd, N, S, hS, hsource, hmetric, rho, hrho, g, hg0, hgsol, hconv, hoverlap⟩

theorem exists_compatible_local_backward_flows_on_exhaustion_of_terminal_metric_convergence
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          ∀ P : Convergence.MetricCompactLimit (X.toFlowSequence.atTime 0),
            (∀ i, P.convergence.metrics.domain i =
              CanonicalMetricCompactness.canonicalSourceData P.maps i) →
            ConnectedSpace P.limit.M →
            ∃ U : ℕ → TopologicalSpace.Opens P.limit.M,
              (∀ n, (U n : Set P.limit.M) =
                riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric P.limit.basepoint ((n : ℝ) + 1)) ∧
              DifferentialGeometry.Topology.ExhaustsByOpen (fun n => (U n : Set P.limit.M)) ∧
              (∀ n, IsCompact (closure (U n : Set P.limit.M))) ∧
              ∃ delta : ℕ → ℝ, ∃ hd : ∀ n, 0 < delta n, ∃ N : ℕ → ℕ,
                ∃ S : ∀ n, ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U n),
                  (∀ n i, IsSolutionOn (S n i) (Analysis.TimeInterval.RealTimeInterval.closed (-delta n) 0 (by have := hd n; linarith))) ∧
                  (∀ n i, (U n : Set P.limit.M) ⊆
                    (P.maps.partialDiffeomorph (i + N n)).source) ∧
                  (∀ n i t (x : U n) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
                    ((S n i).metric t).inner x v w =
                      ((X.term (P.subseq (i + N n))).S.metric t).inner
                        (P.maps.partialDiffeomorph (i + N n) x)
                        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) x v)
                        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) x w)) ∧
                  ∃ rho : ℕ → ℕ, StrictMono rho ∧
                    ∃ g : ∀ n, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (U n),
                      (∀ n, g n 0 = P.limit.metric.restrictOpen (U n)) ∧
                      (∀ n, IsSolutionOn ({ metric := g n } :
                        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U n)) (Analysis.TimeInterval.RealTimeInterval.closed (-delta n / 2) 0
                            (by have := hd n; linarith))) ∧
                      (∀ n, ∀ K : Set (U n), IsCompact K → ∀ p : ℕ,
                        ∀ epsilon : ℝ, 0 < epsilon → ∃ j : ℕ, ∀ i ≥ j,
                          ∀ t ∈ Icc (-delta n / 2) 0,
                            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p ((S n (rho i - N n)).metric t)
                              (g n t) (P.limit.metric.restrictOpen (U n)) < epsilon) ∧
                      (∀ n m, ∀ W : TopologicalSpace.Opens P.limit.M,
                        (hWn : W ≤ U n) → (hWm : W ≤ U m) →
                        ∀ t, t ∈ Icc (-delta n / 2) 0 → t ∈ Icc (-delta m / 2) 0 →
                          (g n t).restrictOpenOfSubset hWn =
                            (g m t).restrictOpenOfSubset hWm) := by
  obtain ⟨epsStar, hepsStar, hlocal⟩ :=
    compatible_backward_flows_on_bounded_open_sets hmod
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X P hcanonical hconn
  let _ : ConnectedSpace P.limit.M := hconn
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let _ : EMetricSpace P.limit.M := P.limit.emetricSpace
  let U : ℕ → TopologicalSpace.Opens P.limit.M := fun n =>
    ⟨riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric P.limit.basepoint ((n : ℝ) + 1), by
      change IsOpen {x : P.limit.M | edist P.limit.basepoint x < ENNReal.ofReal ((n : ℝ) + 1)}
      exact isOpen_lt (continuous_const.edist continuous_id) continuous_const⟩
  have hbounded (n : ℕ) : (U n : Set P.limit.M) ⊆
      riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric P.limit.basepoint ((n : ℝ) + 1) :=
    fun x hx => (show riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric
      P.limit.basepoint x < ENNReal.ofReal ((n : ℝ) + 1) from hx).le
  have hbase (n : ℕ) : P.limit.basepoint ∈ U n := by
    change riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric P.limit.basepoint P.limit.basepoint < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hmono : Monotone (fun n => (U n : Set P.limit.M)) := by
    intro n m hnm
    exact riemannianBallOf_mono _ _ (by exact_mod_cast Nat.add_le_add_right hnm 1)
  have hcover : (⋃ n, (U n : Set P.limit.M)) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt (riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      P.limit.metric P.limit.basepoint x).toReal
    refine mem_iUnion.mpr ⟨n, ?_⟩
    exact (ENNReal.lt_ofReal_iff_toReal_lt
      (riemannianEDistOf_ne_top P.limit.metric _ _)).mpr (by linarith)
  have hexhausts : DifferentialGeometry.Topology.ExhaustsByOpen (fun n => (U n : Set P.limit.M)) := by
    refine ⟨fun n => (U n).isOpen, fun n => hmono (Nat.le_succ n), ?_⟩
    intro K hK
    obtain ⟨n, hn⟩ := hK.elim_directed_cover (fun n => (U n : Set P.limit.M))
      (fun n => (U n).isOpen) (by rw [hcover]; exact subset_univ K)
      (fun n m => ⟨max n m, hmono (le_max_left n m), hmono (le_max_right n m)⟩)
    exact ⟨n, fun m hnm => hn.trans (hmono hnm)⟩
  have hcomplete : RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric :=
    ⟨MetricComplete.complete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit P.limit_complete⟩
  have hcompact (n : ℕ) : IsCompact (closure (U n : Set P.limit.M)) := by
    have hK := hcomplete.closedEBall_isCompact P.limit.basepoint ((n : ℝ) + 1)
    exact hK.of_isClosed_subset isClosed_closure
      (closure_minimal (hbounded n) hK.isClosed)
  exact ⟨U, fun _ => rfl, hexhausts, hcompact,
    hlocal eps heps hle sigma hsigma Phi hPhi X P hcanonical U hbase hbounded⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Set Filter
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem exists_compatible_nonnegative_local_backward_flows_on_exhaustion_of_terminal_metric_convergence
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          ∀ P : Convergence.MetricCompactLimit (X.toFlowSequence.atTime 0),
            (∀ i, P.convergence.metrics.domain i =
              CanonicalMetricCompactness.canonicalSourceData P.maps i) →
            ConnectedSpace P.limit.M →
            ∃ U : ℕ → TopologicalSpace.Opens P.limit.M,
              (∀ n, (U n : Set P.limit.M) =
                riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric P.limit.basepoint ((n : ℝ) + 1)) ∧
              DifferentialGeometry.Topology.ExhaustsByOpen (fun n => (U n : Set P.limit.M)) ∧
              (∀ n, IsCompact (closure (U n : Set P.limit.M))) ∧
              ∃ delta : ℕ → ℝ, ∃ hd : ∀ n, 0 < delta n, ∃ N : ℕ → ℕ,
                ∃ S : ∀ n, ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U n),
                  (∀ n i, IsSolutionOn (S n i) (Analysis.TimeInterval.RealTimeInterval.closed (-delta n) 0 (by have := hd n; linarith))) ∧
                  (∀ n i, (U n : Set P.limit.M) ⊆
                    (P.maps.partialDiffeomorph (i + N n)).source) ∧
                  (∀ n i t (x : U n) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
                    ((S n i).metric t).inner x v w =
                      ((X.term (P.subseq (i + N n))).S.metric t).inner
                        (P.maps.partialDiffeomorph (i + N n) x)
                        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) x v)
                        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) x w)) ∧
                  ∃ rho : ℕ → ℕ, StrictMono rho ∧
                    ∃ g : ∀ n, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (U n),
                      (∀ n, g n 0 = P.limit.metric.restrictOpen (U n)) ∧
                      (∀ n, IsSolutionOn ({ metric := g n } :
                        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U n)) (Analysis.TimeInterval.RealTimeInterval.closed (-delta n / 2) 0
                            (by have := hd n; linarith))) ∧
                      (∀ n, ∀ K : Set (U n), IsCompact K → ∀ p : ℕ,
                        ∀ epsilon : ℝ, 0 < epsilon → ∃ j : ℕ, ∀ i ≥ j,
                          ∀ t ∈ Icc (-delta n / 2) 0,
                            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p ((S n (rho i - N n)).metric t)
                              (g n t) (P.limit.metric.restrictOpen (U n)) < epsilon) ∧
                      (∀ n m, ∀ W : TopologicalSpace.Opens P.limit.M,
                        (hWn : W ≤ U n) → (hWm : W ≤ U m) →
                        ∀ t, t ∈ Icc (-delta n / 2) 0 → t ∈ Icc (-delta m / 2) 0 →
                          (g n t).restrictOpenOfSubset hWn =
                            (g m t).restrictOpenOfSubset hWm) ∧
                      (∀ n t, t ∈ Icc (-delta n / 2) 0 → SecLower (g n t) 0 univ) := by
  obtain ⟨epsStar, hepsStar, hmain⟩ :=
    exists_compatible_local_backward_flows_on_exhaustion_of_terminal_metric_convergence hmod
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X P hcanonical hconn
  let _ : ConnectedSpace P.limit.M := hconn
  obtain ⟨U, hUeq, hexhausts, hcompact, delta, hd, N, S, hS, hsource, hmetric,
    rho, hrho, g, hg0, hsol, hconv, hoverlap⟩ :=
    hmain eps heps hle sigma hsigma Phi hPhi X P hcanonical hconn
  refine ⟨U, hUeq, hexhausts, hcompact, delta, hd, N, S, hS, hsource, hmetric,
    rho, hrho, g, hg0, hsol, hconv, hoverlap, ?_⟩
  intro n t ht
  have hpU : P.limit.basepoint ∈ U n := by
    change P.limit.basepoint ∈ (U n : Set P.limit.M)
    rw [hUeq n]
    change riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric P.limit.basepoint P.limit.basepoint < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  let G : ℕ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (U n) := fun j => (S n j).metric t
  have hconv_t : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts
      (fun i => G (rho i - N n)) (g n t)
        (P.limit.metric.restrictOpen (U n)) := by
    intro K hK p epsilon hepsilon
    obtain ⟨j, hj⟩ := hconv n K hK p epsilon hepsilon
    refine ⟨j, ?_⟩
    intro i hi
    exact hj i hi t ht
  exact secLower_zero_of_normalized_pullback_metric_convergence X hPhi P (U n) hpU
    (N n) rho hrho t ht.2 G (g n t)
    (P.limit.metric.restrictOpen (U n)) (fun j => hsource n j)
    (fun j x v w => hmetric n j t x v w) hconv_t

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff _root_.Topology
universe u
attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem exists_backward_metric_limit_of_terminal_scalar_bound
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∀ A : ℝ, ∃ delta : ℝ, ∃ hd : 0 < delta,
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            ∀ P : Convergence.MetricCompactLimit (X.toFlowSequence.atTime 0),
              (∀ i, P.convergence.metrics.domain i =
                CanonicalMetricCompactness.canonicalSourceData P.maps i) →
              ConnectedSpace P.limit.M →
              (∀ x : P.limit.M, metricScalarAt P.limit.metric x ≤ A) →
              ∃ U : ℕ → TopologicalSpace.Opens P.limit.M,
                (∀ n, (U n : Set P.limit.M) =
                  riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric P.limit.basepoint ((n : ℝ) + 1)) ∧
                DifferentialGeometry.Topology.ExhaustsByOpen (fun n => (U n : Set P.limit.M)) ∧
                (∀ n, IsCompact (closure (U n : Set P.limit.M))) ∧
                ∃ N : ℕ → ℕ,
                  ∃ S : ∀ n, ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U n),
                    (∀ n i, IsSolutionOn (S n i) (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith))) ∧
                    (∀ n i, (U n : Set P.limit.M) ⊆
                      (P.maps.partialDiffeomorph (i + N n)).source) ∧
                    (∀ n i t (x : U n) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
                      ((S n i).metric t).inner x v w =
                        ((X.term (P.subseq (i + N n))).S.metric t).inner
                          (P.maps.partialDiffeomorph (i + N n) x)
                          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) x v)
                          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) x w)) ∧
                    ∃ rho : ℕ → ℕ, StrictMono rho ∧
                      ∃ G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.limit.M,
                        G 0 = P.limit.metric ∧
                        IsSolutionOn ({ metric := G } :
                          DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.limit.M)) (Analysis.TimeInterval.RealTimeInterval.closed (-delta / 2) 0 (by linarith)) ∧
                        (∀ t ∈ Icc (-delta / 2) 0, SecLower (G t) 0 univ) ∧
                        (∀ t ∈ Icc (-delta / 2) 0, RiemannianMetricComplete (G t)) ∧
                        ∀ n, ∀ K : Set (U n), IsCompact K → ∀ p : ℕ,
                          ∀ epsilon : ℝ, 0 < epsilon → ∃ j : ℕ, ∀ i ≥ j,
                            ∀ t ∈ Icc (-delta / 2) 0,
                              DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p ((S n (rho i - N n)).metric t)
                                ((G t).restrictOpen (U n)) (P.limit.metric.restrictOpen (U n)) <
                                  epsilon := by
  obtain ⟨epsStar, hepsStar, hlocal⟩ :=
    exists_compatible_local_backward_flows_of_terminal_scalar_bound hmod
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi A
  obtain ⟨delta, hd, hlocalA⟩ := hlocal eps heps hle sigma hsigma Phi hPhi A
  refine ⟨delta, hd, ?_⟩
  intro X P hcanonical hconn hscalar
  let L := P.limit
  let _ : ConnectedSpace L.M := hconn
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let _ : EMetricSpace L.M := L.emetricSpace
  let g₀ := L.metric
  let x₀ := L.basepoint
  let U : ℕ → TopologicalSpace.Opens L.M := fun n =>
    ⟨riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g₀ x₀ ((n : ℝ) + 1), by
      change IsOpen {x : L.M | edist x₀ x < ENNReal.ofReal ((n : ℝ) + 1)}
      exact isOpen_lt (continuous_const.edist continuous_id) continuous_const⟩
  have hbounded (n : ℕ) : (U n : Set L.M) ⊆
      riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g₀ x₀ ((n : ℝ) + 1) :=
    fun x hx => (show riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g₀
      x₀ x < ENNReal.ofReal ((n : ℝ) + 1) from hx).le
  have hbase (n : ℕ) : x₀ ∈ U n := by
    change riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g₀ x₀ x₀ < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
  have hmono : Monotone (fun n => (U n : Set L.M)) := by
    intro n m hnm
    exact riemannianBallOf_mono _ _
      (add_le_add (Nat.cast_le.mpr hnm : (n : ℝ) ≤ (m : ℝ)) (le_rfl : (1 : ℝ) ≤ 1))
  have hcover : (⋃ n, (U n : Set L.M)) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt (riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      g₀ x₀ x).toReal
    refine mem_iUnion.mpr ⟨n, ?_⟩
    exact (ENNReal.lt_ofReal_iff_toReal_lt
      (riemannianEDistOf_ne_top g₀ _ _)).mpr (lt_trans hn (lt_add_one (n : ℝ)))
  have hexhausts : DifferentialGeometry.Topology.ExhaustsByOpen (fun n => (U n : Set L.M)) := by
    refine ⟨fun n => (U n).isOpen, fun n => hmono (Nat.le_succ n), ?_⟩
    intro K hK
    obtain ⟨n, hn⟩ := hK.elim_directed_cover (fun n => (U n : Set L.M))
      (fun n => (U n).isOpen) (by rw [hcover]; exact subset_univ K)
      (fun n m => ⟨max n m, hmono (le_max_left n m), hmono (le_max_right n m)⟩)
    exact ⟨n, fun m hnm => hn.trans (hmono hnm)⟩
  have hcomplete : RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g₀ :=
    ⟨MetricComplete.complete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) L P.limit_complete⟩
  have hcompact (n : ℕ) : IsCompact (closure (U n : Set L.M)) := by
    have hK := hcomplete.closedEBall_isCompact x₀ ((n : ℝ) + 1)
    exact hK.of_isClosed_subset isClosed_closure
      (closure_minimal (hbounded n) hK.isClosed)
  obtain ⟨N, S, hS, hsource, hmetric, rho, hrho, g, hg0, hgsol, hconv, hoverlap⟩ :=
    hlocalA X P hcanonical hscalar U hbase hbounded
  have hUcover : ∀ y : L.M, ∃ n, y ∈ U n := by
    intro y
    have hy : y ∈ (⋃ n, (U n : Set L.M)) := by rw [hcover]; trivial
    exact mem_iUnion.mp hy
  obtain ⟨G, hGsol, hG⟩ := exists_solution_of_compatible_open_cover U hUcover g hgsol
    (fun n m t ht => hoverlap n m (U n ⊓ U m) inf_le_left inf_le_right t ht)
  have hG0 : G 0 = g₀ := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    obtain ⟨n, hyn⟩ := hUcover y
    have heq := (hG n 0
      ⟨div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) zero_le_two, le_rfl⟩).trans (hg0 n)
    exact congrArg (fun k : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (U n) => k.inner ⟨y, hyn⟩ v w) heq
  have hsectional : ∀ t ∈ Icc (-delta / 2) 0, ∀ y : L.M,
      ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y, 0 ≤ metricRm04StandardAt (G t) y v w w v := by
    intro t ht y v w
    obtain ⟨n, hyn⟩ := hUcover y
    have hn := secLower_zero_of_normalized_pullback_metric_convergence X hPhi P
      (U n) (hbase n) (N n) rho hrho t ht.2
      (fun i => (S n i).metric t) (g n t) (g₀.restrictOpen (U n))
      (hsource n) (fun i => hmetric n i t) (by
        intro K hK p epsilon hepsilon
        obtain ⟨j, hj⟩ := hconv n K hK p epsilon hepsilon
        exact ⟨j, fun i hi => hj i hi t ht⟩)
    have hn' (x : U n) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :
        0 ≤ metricRm04StandardAt (g n t) x v w w v := by
      have hvec : (fun i => ![v, w, w, v] i) = vec4 (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) v w w v := by
        funext i
        fin_cases i <;> rfl
      simpa only [zero_mul, metricRm04StandardAt_apply, hvec] using hn x (mem_univ _) v w
    have hh' := hn' ⟨y, hyn⟩ v w
    rw [← hG n t ht, metricRm04StandardAt_restrictOpen (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (G t) (U n)
      (⟨y, hyn⟩ : U n) v w w v,
      mfderiv_subtype_val (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (U n) (⟨y, hyn⟩ : U n)] at hh'
    exact hh'
  refine ⟨U, fun _ => rfl, hexhausts, hcompact,
    N, S, hS, hsource, hmetric, rho, hrho, G, hG0, hGsol, ?_, ?_, ?_⟩
  · intro t ht y _hy v w
    have hvec : (fun i => ![v, w, w, v] i) = vec4 (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) v w w v := by
      funext i
      fin_cases i <;> rfl
    simpa only [zero_mul, metricRm04StandardAt_apply, hvec] using hsectional t ht y v w
  · intro t ht
    apply complete_at_earlier_time_of_ricci_nonnegative
      ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.M)) hGsol
      (a := -delta / 2) (b := 0) (fun _ h => h) (fun _ h => h)
    · intro r hr y v
      change 0 ≤ metricRicciAt (G r) y (vec2 v v)
      rw [metricRicciAt_apply_eq_ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (G r) y v v]
      exact DifferentialGeometry.Geometry.Comparison.BonnetMyers.ricci_nonneg_of_sec
        (G r) y ((metricRm04At_mem_tensor04SectionalNonnegativeCone_iff (G r) y).mpr
          (hsectional r ⟨hr.1.le, hr.2.le⟩ y)) v
    · change RiemannianMetricComplete (G 0)
      rw [hG0]
      exact hcomplete
    · exact ht
  · intro n K hK p epsilon hepsilon
    obtain ⟨j, hj⟩ := hconv n K hK p epsilon hepsilon
    refine ⟨j, fun i hi t ht => ?_⟩
    rw [hG n t ht]
    exact hj i hi t ht

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
universe u
attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_backward_extension_of_model_curvature_bound
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa)
    {sigma : ℝ} {Phi : ℝ → ℝ} (hsigma : 0 < sigma)
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X),
        ∃ delta : ℝ, ∃ hd : 0 < delta,
          Nonempty (BackwardExtension L (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith))) := by
  obtain ⟨ef, hef, hflow⟩ := exists_backward_metric_limit_of_terminal_scalar_bound hmod
  obtain ⟨ec, hec, hbound⟩ := exists_eventually_curvature_bound_of_terminal_metric_scalar_le hmod
  refine ⟨min ef ec, lt_min hef hec, ?_⟩
  intro eps heps hle X L
  let P : Convergence.MetricCompactLimit (X.toFlowSequence.atTime 0) := {
    subseq := L.subseq
    strictMono := L.strictMono
    limit := L.space
    limit_complete := L.complete
    maps := L.maps
    convergence := { metrics := L.converges } }
  obtain ⟨A, hA⟩ := L.scalar_bound
  obtain ⟨width, hw, hflowA⟩ :=
    hflow eps heps (hle.trans (min_le_left _ _)) sigma hsigma Phi hPhi A
  obtain ⟨depthBound, B, hdepth, hB, hcurv⟩ :=
    hbound eps heps (hle.trans (min_le_right _ _)) sigma hsigma Phi hPhi A
  obtain ⟨U, hUeq, hexhausts, _hcompact, N, F, hF, hsource, hmetric,
    rho, hrho, G, hG0, hG, hsec, hcomplete, hconv⟩ :=
    hflowA X P L.canonical_domains L.connected hA
  let delta := min (width / 4) depthBound
  have hd : 0 < delta := lt_min (by positivity) hdepth
  have hdw : delta ≤ width / 4 := min_le_left _ _
  have hdc : delta ≤ depthBound := min_le_right _ _
  have hsub : Icc (-delta) 0 ⊆ Icc (-width / 2) 0 :=
    Icc_subset_Icc (by linarith) le_rfl
  let D := Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith : -delta ≤ 0)
  let S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.space.M) := { metric := G }
  have hS : IsSolutionOn S D := isSolutionOn_timeRestrict hG hsub
    (Ioo_subset_Ioo (by linarith) le_rfl)
  let C : ℝ := (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt B
  have hC : 0 ≤ C := by positivity
  have hscalar : ∀ t ∈ Icc (-delta) 0, ∀ y : L.space.M,
      |metricScalarAt (G t) y| ≤ C := by
    intro t ht y
    obtain ⟨n, hn⟩ := hexhausts.subset {y} isCompact_singleton
    have hyn : y ∈ U n := hn n le_rfl (mem_singleton y)
    have hpU : P.limit.basepoint ∈ U n := by
      change P.limit.basepoint ∈ (U n : Set P.limit.M)
      rw [hUeq n]
      change riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric P.limit.basepoint P.limit.basepoint < _
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    let f : ℕ → ℕ := fun i => P.subseq (rho i - N n + N n)
    let Psi (i : ℕ) := P.maps.partialDiffeomorph (rho i - N n + N n)
    obtain ⟨Q, hQmap, Qconv, hQcanonical⟩ :=
      Convergence.exists_pointed_metric_convergence_of_pullback_on_open
        (X.toFlowSequence.atTime t) P.limit f Psi (U n) hpU
        (fun i => hsource n (rho i - N n))
        (fun i => P.maps.basepoint_map (rho i - N n + N n))
        (fun i => (F n (rho i - N n)).metric t)
        ((G t).restrictOpen (U n)) (P.limit.metric.restrictOpen (U n))
        (fun i => hmetric n (rho i - N n) t) (by
          intro K hK p epsilon hepsilon
          obtain ⟨j, hj⟩ := hconv n K hK p epsilon hepsilon
          exact ⟨j, fun i hi => hj i hi t (hsub ht)⟩)
    have htconv := (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.pointedScalar_tendsto_of_metricCG_canonical_domains
      Qconv hQcanonical (⟨y, hyn⟩ : U n)).abs
    have hlimit : |metricScalarAt ((G t).restrictOpen (U n)) (⟨y, hyn⟩ : U n)| ≤ C := by
      apply le_of_tendsto htconv
      have hcurvy := hcurv X P.limit P.subseq P.strictMono P.maps P.convergence.metrics
        L.canonical_domains {y} isCompact_singleton (fun z _ => hA z)
      have hshift : Tendsto (fun i => rho i - N n + N n) atTop atTop := by
        apply hrho.tendsto_atTop.congr'
        filter_upwards [eventually_ge_atTop (N n)] with i hi
        exact (Nat.sub_add_cancel (hi.trans (hrho.id_le i))).symm
      filter_upwards [hshift.eventually hcurvy] with i hi
      rw [hQmap]
      dsimp only [f, Psi]
      have hrm := hi.2.2.2 t ⟨by linarith [ht.1], ht.2⟩ y (mem_singleton y)
      have hrm' : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
          ((X.term (P.subseq (rho i - N n + N n))).S.metric t)
          (P.maps.partialDiffeomorph (rho i - N n + N n) y) 4
          (metricRm04At ((X.term (P.subseq (rho i - N n + N n))).S.metric t)
            (P.maps.partialDiffeomorph (rho i - N n + N n) y)) ≤ B := by
        exact (rmNormSq_eq_curvDerivNormSq X (P.subseq (rho i - N n + N n)) t
          (P.maps.partialDiffeomorph (rho i - N n + N n) y)).le.trans hrm
      exact (scalar_abs_le_rm ((X.term (P.subseq (rho i - N n + N n))).S.metric t)
        (P.maps.partialDiffeomorph (rho i - N n + N n) y)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrm') (by positivity))
    simpa only [RicciRestriction.metricScalarAt_restrictOpen] using hlimit
  have hrm : ∀ t ∈ Icc (-delta) 0, ∀ y : L.space.M,
      Noncollapsing.FlowMetricBall.rmNormSq S t y ≤ 100 ^ 2 * C ^ 2 := by
    intro t ht y
    have hnonneg : metricAlgebraicCurvatureTensorAt (G t) y ∈
        algebraicCurvatureOperatorNonnegativeCone := by
      apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff_sectional
        (G t) y (by simp [ThreeSpace])).mpr
      intro v w
      have hvec : (fun i => ![v, w, w, v] i) = vec4 (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) v w w v := by
        funext i
        fin_cases i <;> simp [vec4]
      simpa only [zero_mul, metricRm04StandardAt_apply, hvec] using
        hsec t (hsub ht) y (mem_univ _) v w
    have hnorm := normSq_metricRm04_le_scalar_sq_of_curvatureOperator_nonnegative
      (G t) y (by simp [ThreeSpace]) hnonneg
    have hsquare : (metricScalarAt (G t) y) ^ 2 ≤ C ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hC).mpr (hscalar t ht y)
    exact hnorm.trans (mul_le_mul_of_nonneg_left hsquare (by positivity))
  have hcompare : ∀ K : Set L.space.M, IsCompact K → ∀ a b : ℝ, a ≤ b →
      Icc a b ⊆ Icc (-delta) 0 → ∀ order : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
        ∀ᶠ i in atTop, K ⊆ (P.maps.partialDiffeomorph (rho i)).source ∧
          Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn G ((X.term (P.subseq (rho i))).S.metric)
            (P.maps.partialDiffeomorph (rho i)) K (Icc a b) order epsilon) := by
    intro K hK a b hab htimes order epsilon hepsilon
    obtain ⟨n, hn⟩ := hexhausts.subset K hK
    have hKn : K ⊆ U n := hn n le_rfl
    let D' := Analysis.TimeInterval.RealTimeInterval.closed (-width / 2) 0 (by linarith : -width / 2 ≤ 0)
    let F' (i : ℕ) := F n (rho i - N n)
    have hF' (i : ℕ) : IsSolutionOn (F' i) D' := isSolutionOn_timeRestrict
      (hF n (rho i - N n)) (Icc_subset_Icc (by linarith) le_rfl)
      (Ioo_subset_Ioo (by linarith) le_rfl)
    have hconv' : ∀ K : Set (U n), IsCompact K → ∀ p : ℕ,
        ∀ eta : ℝ, 0 < eta → ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc (-width / 4) 0,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p ((F' i).metric t)
            ((G t).restrictOpen (U n)) (P.limit.metric.restrictOpen (U n)) < eta := by
      intro K hK p eta heta
      obtain ⟨j, hj⟩ := hconv n K hK p eta heta
      exact ⟨j, fun i hi t ht => hj i hi t ⟨by linarith [ht.1], ht.2⟩⟩
    have hcomp (J : Set ℝ) (hJ : UniqueDiffOn ℝ J) (hJsub : J ⊆ Icc (-width / 4) 0) :=
      eventually_metricComparisonOn_of_local_flow_convergence
        (U n) F' hF' ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.space.M)) hG
        (show -width / 2 < -width / 4 by linarith) (show -width / 4 < 0 by linarith)
        rfl Subset.rfl (P.limit.metric.restrictOpen (U n)) hconv'
        (fun i => (X.term (P.subseq (rho i - N n + N n))).S.metric)
        (fun i => P.maps.partialDiffeomorph (rho i - N n + N n))
        (fun i => hmetric n (rho i - N n)) hJ hJsub hK hKn order hepsilon
    have hcomp' : ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn G
          ((X.term (P.subseq (rho i - N n + N n))).S.metric)
          (P.maps.partialDiffeomorph (rho i - N n + N n)) K (Icc a b) order epsilon) := by
      rcases lt_or_eq_of_le hab with hab' | rfl
      · exact hcomp _ (uniqueDiffOn_Icc hab')
          (htimes.trans (Icc_subset_Icc (by linarith) le_rfl))
      · filter_upwards [hcomp (Icc (-width / 4) 0)
          (uniqueDiffOn_Icc (by linarith)) Subset.rfl] with i hi
        obtain ⟨Ci⟩ := hi
        rw [Icc_self]
        exact ⟨Ci.restrictTimeSingleton
          ((Icc_subset_Icc (by linarith) le_rfl) (htimes (by simp))) hepsilon.le⟩
    filter_upwards [hcomp', eventually_ge_atTop (N n)] with i hi hiN
    have heq : rho i - N n + N n = rho i := Nat.sub_add_cancel (hiN.trans (hrho.id_le i))
    have hsrc := hsource n (rho i - N n)
    rw [heq] at hi hsrc
    exact ⟨hKn.trans hsrc, hi⟩
  refine ⟨delta, hd, ⟨{
    solution := S
    isSolution := hS
    terminal := hG0
    subseq := rho
    strictMono := hrho
    convergence := ?_
    complete := ?_
    nonnegative := fun t ht => hsec t (hsub ht)
    compact_time_bound := ?_ }⟩⟩
  · intro K hK a b hab htimes order epsilon hepsilon
    have htime := (X.depth_tendsto.comp
      (P.strictMono.tendsto_atTop.comp hrho.tendsto_atTop)).eventually_ge_atTop delta
    filter_upwards [hcompare K hK a b hab htimes order epsilon hepsilon, htime] with i hi hitime
    refine ⟨?_, hi.1, hi.2⟩
    intro t ht
    rw [X.carrier_eq]
    have htd := htimes ht
    change delta ≤ X.depth (L.subseq (rho i)) at hitime
    refine ⟨?_, htd.2⟩
    change -(2 * X.depth (L.subseq (rho i))) ≤ t
    linarith [htd.1, X.depth_pos (L.subseq (rho i))]
  · intro t ht
    exact (hcomplete t (hsub ht)).complete
  · intro a b _hab htimes
    exact ⟨100 ^ 2 * C ^ 2, fun t ht y => hrm t (htimes ht) y⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

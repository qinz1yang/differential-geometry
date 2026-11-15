module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalParabolicBallBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.UniformJets
public import DifferentialGeometry.Analysis.Pinching.Admissible

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem exists_eventually_curvature_bound_of_terminal_scalar_le {kappa : ℝ}
    (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} Topology.Manifold.ThreeSpaceModel kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∀ A : ℝ, ∃ delta K : ℝ, 0 < delta ∧ 0 < K ∧
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ᶠ i in Filter.atTop,
            ∀ y : (X.term i).M, (X.term i).S.scalar 0 y ≤ A →
              Set.Icc (-delta) 0 ⊆ (X.interval i).carrier ∧
              ∀ t ∈ Set.Icc (-delta) 0,
                curvDerivNormSq (I := Topology.Manifold.ThreeSpaceModel) 0 ((X.term i).S.base.metric t) y ≤ K := by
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
    change riemannianEDistOf (I := Topology.Manifold.ThreeSpaceModel) ((X.term i).S.base.metric 0) y y ≤ _
    rw [riemannianEDistOf_self]
    exact bot_le
  have herror : (Phi (4 * X.scale i * L) + Phi 0) / X.scale i < 1 :=
    hpinch L ⟨hL1, hLB⟩
  have hbound := (hcurv y t hmem).2.2
  have hrm : Real.sqrt (FlowMetricBall.rmNormSq (X.term i).S t y) ≤ C * (B + 1) := by
    refine hbound.trans ?_
    apply mul_le_mul_of_nonneg_left _ hC.le
    change L + (Phi (4 * X.scale i * L) + Phi 0) / X.scale i ≤ B + 1
    linarith only [hLB, herror]
  have hsquare := (Real.sqrt_le_iff.mp hrm).2
  exact hsquare

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem exists_eventually_curvature_bound_of_terminal_metric_scalar_le
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} Topology.Manifold.ThreeSpaceModel kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∀ A : ℝ, ∃ delta B : ℝ, 0 < delta ∧ 0 < B ∧
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            ∀ (L : PointedRiemannianManifold.{u, 0, 0} Topology.Manifold.ThreeSpaceModel) (f : ℕ → ℕ), StrictMono f →
              ∀ (F : PointedRiemannianConvergenceMaps (X.toFlowSequence.atTime 0) L f)
                (C : MetricConvergenceData F),
                (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i) →
                  ∀ K : Set L.M, IsCompact K →
                    (∀ x ∈ K, metricScalarAt L.metric x ≤ A) → ∀ᶠ i in atTop,
                      K ⊆ (F.partialDiffeomorph i).source ∧
                      Icc (-delta) 0 ⊆ (X.interval (f i)).carrier ∧
                      Ioo (-delta) 0 ⊆ (X.interval (f i)).regular ∧
                      ∀ t ∈ Icc (-delta) 0, ∀ x ∈ K,
                        curvDerivNormSq (I := Topology.Manifold.ThreeSpaceModel) 0 ((X.term (f i)).S.base.metric t)
                          (F.partialDiffeomorph i x) ≤ B := by
  obtain ⟨epsStar, hepsStar, hprop⟩ :=
    exists_eventually_curvature_bound_of_terminal_scalar_le hmod
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi A
  obtain ⟨delta, B, hdelta, hB, hcurv⟩ :=
    hprop eps heps hle sigma hsigma Phi hPhi (A + 1)
  refine ⟨delta, B, hdelta, hB, ?_⟩
  intro X L f hf F C hcanonical K hK hlimit
  obtain ⟨N, hN⟩ := DifferentialGeometry.CheegerGromovCompactness.pointedScalar_uniform_on_compact_of_canonical_domains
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
      change metricScalarAt ((X.term (f i)).S.base.metric 0) (F.partialDiffeomorph i x) ≤ _
      have hlim := hlimit x hx
      change metricScalarAt ((X.term (f i)).S.base.metric 0) (F.partialDiffeomorph i x) -
        metricScalarAt L.metric x < 1 at herr
      linarith only [herr, hlim]
    exact (hci (F.partialDiffeomorph i x) hscalarSource).2 t ht

theorem exists_terminal_slab_curvature_bound
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} Topology.Manifold.ThreeSpaceModel kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X),
          ∃ delta B : ℝ, 0 < delta ∧ 0 < B ∧ delta ≤ 2 * modelDepth eps ∧
            ∀ K : Set L.space.M, IsCompact K → ∀ᶠ i in atTop,
              K ⊆ (L.maps.partialDiffeomorph i).source ∧
              Icc (-delta) 0 ⊆ (X.interval (L.subseq i)).carrier ∧
              Ioo (-delta) 0 ⊆ (X.interval (L.subseq i)).regular ∧
              ∀ t ∈ Icc (-delta) 0, ∀ x ∈ K,
                PointedFlowData.rmNormSq (X.term (L.subseq i)) t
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
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} Topology.Manifold.ThreeSpaceModel kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          ∀ (L : PointedRiemannianManifold.{u, 0, 0} Topology.Manifold.ThreeSpaceModel) (f : ℕ → ℕ), StrictMono f →
            ∀ (F : PointedRiemannianConvergenceMaps (X.toFlowSequence.atTime 0) L f)
              (C : MetricConvergenceData F),
              (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i) →
                ∀ K : Set L.M, IsCompact K →
                  ∃ delta B : ℝ, 0 < delta ∧ 0 < B ∧ ∀ᶠ i in atTop,
                    K ⊆ (F.partialDiffeomorph i).source ∧
                    Icc (-delta) 0 ⊆ (X.interval (f i)).carrier ∧
                    Ioo (-delta) 0 ⊆ (X.interval (f i)).regular ∧
                    ∀ t ∈ Icc (-delta) 0, ∀ x ∈ K,
                      curvDerivNormSq (I := Topology.Manifold.ThreeSpaceModel) 0 ((X.term (f i)).S.base.metric t)
                        (F.partialDiffeomorph i x) ≤ B := by
  obtain ⟨epsStar, hepsStar, hbound⟩ :=
    exists_eventually_curvature_bound_of_terminal_metric_scalar_le hmod
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X L f hf F C hcanonical K hK
  obtain ⟨A, hA⟩ := (hK.image (metricScalar_smooth L.metric).continuous).bddAbove
  obtain ⟨delta, B, hdelta, hB, hcurv⟩ := hbound eps heps hle sigma hsigma Phi hPhi A
  exact ⟨delta, B, hdelta, hB,
    hcurv X L f hf F C hcanonical K hK (fun x hx => hA ⟨x, hx, rfl⟩)⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem exists_eventually_curvature_jets_on_closed_ball_of_terminal_metric_convergence
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} Topology.Manifold.ThreeSpaceModel kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          ∀ P : MetricCompactLimit (X.toFlowSequence.atTime 0),
            (∀ i, P.convergence.metrics.domain i =
              CanonicalMetricCompactness.canonicalSourceData P.maps i) →
              ∀ p : P.limit.M, ∀ radius : ℝ, 0 ≤ radius →
                ∃ delta : ℝ, 0 < delta ∧ ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧
                  ∀ᶠ i in atTop,
                    Icc (-delta) 0 ⊆ (X.interval (P.subseq i)).carrier ∧
                    Ioo (-delta) 0 ⊆ (X.interval (P.subseq i)).regular ∧
                    ∀ m : ℕ, ∀ t ∈ Icc (-delta) 0,
                      ∀ x ∈ riemannianClosedBallOf (I := Topology.Manifold.ThreeSpaceModel) P.limit.metric p radius,
                        Real.sqrt (nablaKRm04NormSqIntrinsic (I := Topology.Manifold.ThreeSpaceModel)
                          (X.term (P.subseq i)).S m t (P.maps.partialDiffeomorph i x)) ≤ C m := by
  obtain ⟨epsStar, hepsStar, hcompact⟩ :=
    exists_eventually_curvature_bound_on_compact_of_terminal_metric_convergence hmod
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X P hcanonical p radius hradius
  have hcomplete : RiemannianMetricComplete (I := Topology.Manifold.ThreeSpaceModel) P.limit.metric :=
    ⟨MetricComplete.complete (I := Topology.Manifold.ThreeSpaceModel) P.limit P.limit_complete⟩
  let K := riemannianClosedBallOf (I := Topology.Manifold.ThreeSpaceModel) P.limit.metric p (radius + 1)
  have hK : IsCompact K := hcomplete.closedEBall_isCompact p (radius + 1)
  obtain ⟨depthBound, B, hdepth, _hB, hbound⟩ := hcompact eps heps hle sigma hsigma
    Phi hPhi X P.limit P.subseq P.strictMono P.maps P.convergence.metrics hcanonical K hK
  have hslab : ∀ᶠ i in atTop,
      Icc (-depthBound) 0 ⊆ (X.interval (P.subseq i)).carrier ∧
      Ioo (-depthBound) 0 ⊆ (X.interval (P.subseq i)).regular ∧
      ∀ t ∈ Icc (-depthBound) 0, ∀ x ∈ K,
        PointedFlowData.rmNormSq (X.term (P.subseq i)) t (P.maps.partialDiffeomorph i x) ≤ B := by
    filter_upwards [hbound] with i hi
    refine ⟨hi.2.1, hi.2.2.1, ?_⟩
    intro t ht x hx
    exact (rmNormSq_eq_curvDerivNormSq X (P.subseq i) t
      (P.maps.partialDiffeomorph i x)).le.trans (hi.2.2.2 t ht x hx)
  obtain ⟨C, hC, hjets⟩ :=
    DifferentialGeometry.PDE.RicciFlow.Estimates.source_curvature_jets_uniform_on_closed_ball
      P hcanonical (width := depthBound / 2) (half_pos hdepth) (half_lt_self hdepth)
      p hradius hslab
  refine ⟨depthBound / 2, half_pos hdepth, C, hC, ?_⟩
  filter_upwards [hslab, hjets] with i hi hji
  exact ⟨(Icc_subset_Icc (by linarith only [hdepth]) le_rfl).trans hi.1,
    (Ioo_subset_Ioo (by linarith only [hdepth]) le_rfl).trans hi.2.1, hji⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.OpenPullback
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Nonnegative
public import DifferentialGeometry.Geometry.Curvature.ScalarControlsRm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BackwardTimeConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CompactTimeComparison
public import DifferentialGeometry.Geometry.Metric.Convergence.ComparisonRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalCommonExtraction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalBackwardFlow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalSliceScalarTransfer
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Metric.Convergence.ComparisonGluing

public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_eventually_curvature_bound_of_scalar_le {kappa : ℝ}
    (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∀ A : ℝ, ∃ radius delta C : ℝ, 0 < radius ∧ 0 < delta ∧ 0 < C ∧
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ᶠ i in atTop,
            ∀ s ∈ Icc (-(X.depth i / 2)) 0, ∀ z : (X.term i).M,
              (X.term i).S.scalar s z ≤ A →
              Icc (s - delta) s ⊆ (X.interval i).carrier ∧
              ∀ t ∈ Icc (s - delta) s,
                ∀ y ∈ riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term i).S.metric s) z radius,
                  CurvatureOperator.Derivatives.curvDerivNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0 ((X.term i).S.metric t) y ≤ C := by
  obtain ⟨epsStar, c, C, hepsStar, hc, hC, hprop⟩ := local_propagation_of_modelBound hmod
  refine ⟨epsStar, hepsStar, fun eps heps hle sigma hsigma Phi hPhi A => ?_⟩
  let B : ℝ := 1 + max A (6 * Phi 0)
  have hPhi0 : 0 < Phi 0 := hPhi.pos 0
  have hB : 0 < B := by
    dsimp [B]
    linarith [le_max_right A (6 * Phi 0)]
  refine ⟨c / Real.sqrt B, c / B, (C * (B + 1)) ^ 2,
    div_pos hc (Real.sqrt_pos.mpr hB), div_pos hc hB, by positivity, fun X => ?_⟩
  filter_upwards [hprop eps heps hle sigma hsigma Phi hPhi X,
    X.scale_tendsto.eventually (eventually_ge_atTop (1 : ℝ)),
    X.pinching_error_eventually hPhi (L0 := B) (eta := 1) one_pos]
    with i hcyl hscale hpinch
  intro s hs z hz
  have htime : s ∈ (X.interval i).carrier := by
    rw [X.carrier_eq i]
    exact ⟨by linarith [X.depth_pos i, hs.1], hs.2⟩
  have hlow : -6 * Phi 0 ≤ (X.term i).S.scalar s z := by
    have h := neg_six_mul_phi_zero_le_scalar (hPhi.rescale (X.scale_pos i))
      (X.pinching i) (by simp [ThreeSpace]) htime z
    have hres : DifferentialGeometry.Analysis.rescalePinchingFunction (X.scale i) Phi 0 = (X.scale i)⁻¹ * Phi 0 := by
      simp only [DifferentialGeometry.Analysis.rescalePinchingFunction, mul_zero]
    rw [hres] at h
    have hinv : (X.scale i)⁻¹ * Phi 0 ≤ Phi 0 := by
      have h1 : (X.scale i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hscale
      nlinarith
    linarith
  let L : ℝ := 1 + |(X.term i).S.scalar s z|
  have hL1 : 1 ≤ L := by
    dsimp [L]
    linarith [abs_nonneg ((X.term i).S.scalar s z)]
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hLB : L ≤ B := by
    have habs : |(X.term i).S.scalar s z| ≤ max A (6 * Phi 0) :=
      abs_le.mpr ⟨by linarith [le_max_right A (6 * Phi 0)],
        hz.trans (le_max_left A (6 * Phi 0))⟩
    dsimp [L, B]
    linarith
  have hdelta : c / B ≤ c / L := div_le_div_of_nonneg_left hc.le hL hLB
  have hradius : c / Real.sqrt B ≤ c / Real.sqrt L :=
    div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.mpr hL) (Real.sqrt_le_sqrt hLB)
  obtain ⟨hcarrier, hcurv⟩ := hcyl s hs z
  have hsub : Icc (s - c / B) s ⊆ Icc (s - c / L) s :=
    Icc_subset_Icc (by linarith) le_rfl
  refine ⟨hsub.trans hcarrier, fun t ht y hy => ?_⟩
  have hmem : (y, t) ∈ frozenBackwardCylinder (X.term i).S z s c c L := by
    refine ⟨?_, hsub ht⟩
    exact hy.trans (ENNReal.ofReal_le_ofReal hradius)
  have herror : (Phi (4 * X.scale i * L) + Phi 0) / X.scale i < 1 :=
    hpinch L ⟨hL1, hLB⟩
  have hbound := (hcurv y t hmem).2.2
  have hrm : Real.sqrt (Noncollapsing.FlowMetricBall.rmNormSq (X.term i).S t y) ≤ C * (B + 1) := by
    refine hbound.trans ?_
    apply mul_le_mul_of_nonneg_left _ hC.le
    change L + (Phi (4 * X.scale i * L) + Phi 0) / X.scale i ≤ B + 1
    linarith
  exact (Real.sqrt_le_iff.mp hrm).2

theorem exists_source_curvature_bound_before_time_of_scalar_le
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa)
    (hsigma : 0 < sigma) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
        ∀ A : ℝ, ∃ radius delta C : ℝ, 0 < radius ∧ 0 < delta ∧ 0 < C ∧
          ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
            (J : Analysis.TimeInterval.RealTimeInterval) (B : BackwardExtension L J) (s : ℝ), s ∈ J.carrier →
            (∀ x : L.space.M, B.solution.scalar s x ≤ A) →
            ∀ K : Set L.space.M, IsCompact K → ∀ᶠ i in atTop,
              K ⊆ (L.maps.partialDiffeomorph (B.subseq i)).source ∧
              Icc (s - delta) s ⊆ (X.interval (L.subseq (B.subseq i))).carrier ∧
              Ioo (s - delta) s ⊆ (X.interval (L.subseq (B.subseq i))).regular ∧
              ∀ t ∈ Icc (s - delta) s, ∀ x ∈ K,
                ∀ y ∈ riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
                  ((X.term (L.subseq (B.subseq i))).S.metric s)
                  (L.maps.partialDiffeomorph (B.subseq i) x) radius,
                  CurvatureOperator.Derivatives.curvDerivNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0
                    ((X.term (L.subseq (B.subseq i))).S.metric t) y ≤ C := by
  obtain ⟨epsStar, hepsStar, hprop⟩ := exists_eventually_curvature_bound_of_scalar_le hmod
  obtain ⟨epsTransfer, hepsTransfer, htransfer⟩ :=
    terminal_slice_scalar_transfer (kappa := kappa) (sigma := sigma) (Phi := Phi)
  refine ⟨min epsStar epsTransfer, lt_min hepsStar hepsTransfer, ?_⟩
  intro eps heps hle A
  obtain ⟨radius, delta, C, hradius, hdelta, hC, hcurv⟩ :=
    hprop eps heps (hle.trans (min_le_left _ _)) sigma hsigma Phi hPhi (A + 1)
  refine ⟨radius, delta, C, hradius, hdelta, hC, ?_⟩
  intro X L J B s hs hscalar
  have hf := L.strictMono.comp B.strictMono
  have hwindow := eventually_mem_backwardWindow B hs
  have hs0 : s ≤ 0 := by
    obtain ⟨i, hi⟩ := hwindow.exists
    exact hi.2
  intro K hK
  have hcomp := B.convergence K hK s s le_rfl
    (by simpa only [Icc_self, singleton_subset_iff] using hs) 0 1 one_pos
  obtain ⟨eta, heta0, heta1, hscalarTransfer⟩ :=
    htransfer eps heps (hle.trans (min_le_right _ _))
  filter_upwards [hscalarTransfer X L J B s hs K hK,
    hf.tendsto_atTop.eventually (hcurv X), hwindow,
    (X.depth_tendsto.comp hf.tendsto_atTop).eventually_ge_atTop (delta - s + 1), hcomp]
    with i htr hci hwi hdi hco
  have hdi' : delta - s + 1 ≤ X.depth (L.subseq (B.subseq i)) := hdi
  refine ⟨hco.2.1, ?_, ?_, fun t ht x hx y hy => ?_⟩
  · intro t ht
    rw [X.carrier_eq]
    exact ⟨by linarith [ht.1, X.depth_pos (L.subseq (B.subseq i))], ht.2.trans hs0⟩
  · intro t ht
    rw [X.regular_eq]
    exact ⟨by linarith [ht.1, X.depth_pos (L.subseq (B.subseq i))], ht.2.trans_le hs0⟩
  · have hsource : (X.term (L.subseq (B.subseq i))).S.scalar s
        (L.maps.partialDiffeomorph (B.subseq i) x) ≤ A + 1 := by
      have he := (abs_le.mp (htr x hx)).1
      have hh := hscalar x
      linarith
    exact (hci s hwi (L.maps.partialDiffeomorph (B.subseq i) x) hsource).2 t ht y hy

theorem exists_source_curvature_bound_before_time_of_model_curvature_bound
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa)
    (hsigma : 0 < sigma) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
        ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
          (J : Analysis.TimeInterval.RealTimeInterval) (B : BackwardExtension L J) (s : ℝ), s ∈ J.carrier →
          ∃ radius delta C : ℝ, 0 < radius ∧ 0 < delta ∧ 0 < C ∧
            ∀ K : Set L.space.M, IsCompact K → ∀ᶠ i in atTop,
              K ⊆ (L.maps.partialDiffeomorph (B.subseq i)).source ∧
              Icc (s - delta) s ⊆ (X.interval (L.subseq (B.subseq i))).carrier ∧
              Ioo (s - delta) s ⊆ (X.interval (L.subseq (B.subseq i))).regular ∧
              ∀ t ∈ Icc (s - delta) s, ∀ x ∈ K,
                ∀ y ∈ riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
                  ((X.term (L.subseq (B.subseq i))).S.metric s)
                  (L.maps.partialDiffeomorph (B.subseq i) x) radius,
                  CurvatureOperator.Derivatives.curvDerivNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0
                    ((X.term (L.subseq (B.subseq i))).S.metric t) y ≤ C := by
  obtain ⟨epsStar, hepsStar, hflow⟩ :=
    exists_source_curvature_bound_before_time_of_scalar_le hmod hsigma hPhi
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle X L J B s hs
  obtain ⟨C, hC⟩ := B.compact_time_bound s s le_rfl
    (by simpa only [Icc_self, singleton_subset_iff] using hs)
  let A : ℝ := (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt C
  have hscalar : ∀ x : L.space.M, B.solution.scalar s x ≤ A := by
    intro x
    exact (le_abs_self _).trans ((scalar_abs_le_rm (B.solution.metric s) x).trans
      (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (hC s ⟨le_rfl, le_rfl⟩ x)) (by positivity)))
  obtain ⟨radius, depth, C₀, hradius, hdepth, hC₀, hbound⟩ := hflow eps heps hle A
  exact ⟨radius, depth, C₀, hradius, hdepth, hC₀, hbound X L J B s hs hscalar⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

set_option autoImplicit false
noncomputable section
open scoped Topology
namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff ENNReal
universe u
attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_local_pullback_solutions_before_time_of_scalar_le
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa)
    (hsigma : 0 < sigma) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ A : ℝ, ∃ delta : ℝ, ∃ hd : 0 < delta,
        ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
          (J : Analysis.TimeInterval.RealTimeInterval) (B : BackwardExtension L J) (s : ℝ), s ∈ J.carrier →
          (∀ x : L.space.M, B.solution.scalar s x ≤ A) →
          ∀ p : L.space.M, ∀ radius : ℝ, 0 ≤ radius →
            ∀ U : TopologicalSpace.Opens L.space.M,
              (U : Set L.space.M) ⊆
                riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (B.solution.metric s) p radius →
              ∃ N : ℕ, ∃ S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U),
                (∀ i, IsSolutionOn (S i) (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith))) ∧
                (∀ i, (U : Set L.space.M) ⊆
                  (L.maps.partialDiffeomorph (B.subseq (i + N))).source) ∧
                (∀ i t (x : U) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
                  ((S i).metric t).inner x v w =
                    ((X.term (L.subseq (B.subseq (i + N)))).S.metric (t + s)).inner
                      (L.maps.partialDiffeomorph (B.subseq (i + N)) x)
                      (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph (B.subseq (i + N))) x v)
                      (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph (B.subseq (i + N))) x w)) ∧
                DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts (fun i => (S i).metric 0)
                  ((B.solution.metric s).restrictOpen U)
                  ((B.solution.metric s).restrictOpen U) ∧
                ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧
                  ∀ i m t, t ∈ Icc (-delta) 0 → ∀ x : U,
                    CurvatureOperator.Derivatives.curvDerivNorm m ((S i).metric t) x ≤ C m := by
  obtain ⟨epsStar, hepsStar, hcurv⟩ :=
    exists_source_curvature_bound_before_time_of_scalar_le hmod hsigma hPhi
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle A
  obtain ⟨sourceRadius, depth, C₀, _hsourceRadius, hdepth, _hC₀, hboundA⟩ :=
    hcurv eps heps hle A
  refine ⟨depth / 2, half_pos hdepth, ?_⟩
  intro X L J B s hs hscalar
  have hbound := hboundA X L J B s hs hscalar
  obtain ⟨C, hcanonical⟩ := B.convergence.exists_canonical_metric_convergence
    (t := 0 + s) (by simpa only [zero_add] using hs)
  let P : Convergence.MetricCompactLimit ((X.toFlowSequence.timeShift s).atTime 0) := {
    subseq := L.subseq ∘ B.subseq
    strictMono := L.strictMono.comp B.strictMono
    limit := { L.space with metric := B.solution.metric (0 + s) }
    limit_complete := by simpa only [zero_add] using B.complete s hs
    maps := X.toFlowSequence.sliceMaps
      (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subsequenceMaps L.maps B.subseq B.strictMono) B.solution.metric (0 + s)
    convergence := { metrics := C } }
  intro p radius hradius U hU
  have hcomplete : RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (B.solution.metric s) :=
    ⟨MetricComplete.complete { L.space with metric := B.solution.metric s }
      (B.complete s hs)⟩
  have hslab : ∀ᶠ i in atTop,
      Icc (-depth) 0 ⊆ ((X.toFlowSequence.timeShift s).interval (P.subseq i)).carrier ∧
      Ioo (-depth) 0 ⊆ ((X.toFlowSequence.timeShift s).interval (P.subseq i)).regular ∧
      ∀ t ∈ Icc (-depth) 0,
        ∀ x ∈ riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric p (radius + 1),
          DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.rmNormSq ((X.toFlowSequence.timeShift s).term (P.subseq i)) t
            (P.maps.partialDiffeomorph i x) ≤ C₀ := by
    filter_upwards [hbound _ (hcomplete.closedEBall_isCompact p (radius + 1))] with i hi
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      exact hi.2.1 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · intro t ht
      exact hi.2.2.1 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · intro t ht x hx
      have hx' : x ∈ riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
          (B.solution.metric s) p (radius + 1) := by
        simpa only [P, zero_add] using hx
      have hc := hi.2.2.2 (t + s) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x hx'
        (L.maps.partialDiffeomorph (B.subseq i) x) (by
          change riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) _ _ _ ≤ _
          erw [riemannianEDistOf_self]
          exact bot_le)
      exact (rmNormSq_eq_curvDerivNormSq X (L.subseq (B.subseq i)) (t + s)
        (L.maps.partialDiffeomorph (B.subseq i) x)).le.trans hc
  have hpU : (U : Set P.limit.M) ⊆
      riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric p radius := by
    simpa only [P, zero_add] using hU
  obtain ⟨N, S, hS, hsource, hmetric, hterminal, C', hC', hjets⟩ :=
    exists_local_pullback_solutions_of_slab_curvature_bound P hcanonical
      (half_pos hdepth) (half_lt_self hdepth) p hradius hslab U hpU
  refine ⟨N, S, hS, hsource, hmetric, ?_, C', hC', hjets⟩
  simpa only [P, zero_add] using hterminal

theorem exists_local_pullback_solutions_before_time_of_model_curvature_bound
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa)
    (hsigma : 0 < sigma) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
        (J : Analysis.TimeInterval.RealTimeInterval) (B : BackwardExtension L J) (s : ℝ), s ∈ J.carrier →
        ∃ delta : ℝ, ∃ hd : 0 < delta,
          ∀ p : L.space.M, ∀ radius : ℝ, 0 ≤ radius →
            ∀ U : TopologicalSpace.Opens L.space.M,
              (U : Set L.space.M) ⊆
                riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (B.solution.metric s) p radius →
              ∃ N : ℕ, ∃ S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U),
                (∀ i, IsSolutionOn (S i) (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith))) ∧
                (∀ i, (U : Set L.space.M) ⊆
                  (L.maps.partialDiffeomorph (B.subseq (i + N))).source) ∧
                (∀ i t (x : U) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
                  ((S i).metric t).inner x v w =
                    ((X.term (L.subseq (B.subseq (i + N)))).S.metric (t + s)).inner
                      (L.maps.partialDiffeomorph (B.subseq (i + N)) x)
                      (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph (B.subseq (i + N))) x v)
                      (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph (B.subseq (i + N))) x w)) ∧
                DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts (fun i => (S i).metric 0)
                  ((B.solution.metric s).restrictOpen U)
                  ((B.solution.metric s).restrictOpen U) ∧
                ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧
                  ∀ i m t, t ∈ Icc (-delta) 0 → ∀ x : U,
                    CurvatureOperator.Derivatives.curvDerivNorm m ((S i).metric t) x ≤ C m := by
  obtain ⟨epsStar, hepsStar, hflow⟩ :=
    exists_local_pullback_solutions_before_time_of_scalar_le hmod hsigma hPhi
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle X L J B s hs
  obtain ⟨C, hC⟩ := B.compact_time_bound s s le_rfl
    (by simpa only [Icc_self, singleton_subset_iff] using hs)
  let A : ℝ := (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt C
  have hscalar : ∀ x : L.space.M, B.solution.scalar s x ≤ A := by
    intro x
    exact (le_abs_self _).trans ((scalar_abs_le_rm (B.solution.metric s) x).trans
      (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (hC s ⟨le_rfl, le_rfl⟩ x)) (by positivity)))
  obtain ⟨width, hw, hwidth⟩ := hflow eps heps hle A
  exact ⟨width, hw, hwidth X L J B s hs hscalar⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff _root_.Topology
universe u
attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem NormalizedSequence.secLower_zero_of_slice_convergence
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    {t : ℝ} (ht : t ≤ 0) {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel}
    {f : ℕ → ℕ} (hf : Tendsto f atTop atTop)
    {F : Convergence.PointedRiemannianConvergenceMaps (X.toFlowSequence.atTime t) P f}
    (C : Convergence.MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i) :
    SecLower P.metric 0 univ := by
  have htime : ∀ᶠ i in atTop, t ∈ (X.interval (f i)).carrier := by
    filter_upwards [(X.depth_tendsto.comp hf).eventually_ge_atTop (-t)] with i hi
    change -t ≤ X.depth (f i) at hi
    rw [X.carrier_eq]
    exact ⟨by linarith [X.depth_pos (f i)], ht⟩
  have hpinching : ∀ᶠ i in atTop, ∀ y : (X.term (f i)).M,
      curvatureOperatorLowerBoundAt ((X.term (f i)).S.metric t) y
        (metricAlgebraicCurvatureTensorAt ((X.term (f i)).S.metric t) y)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (X.scale (f i)) Phi
          (metricScalarAt ((X.term (f i)).S.metric t) y)) := by
    filter_upwards [htime] with i hi
    intro y
    have h := X.pinching (f i) t hi y
    have hval : ((X.term (f i)).S.rm04 t) y =
        metricRm04At ((X.term (f i)).S.metric t) y := by
      simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04]
      exact metricRm04_apply _ _
    have hK : (X.term (f i)).S.scalar t y =
        metricScalarAt ((X.term (f i)).S.metric t) y := by
      simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar]
    intro n c v w
    have hh := h n c v w
    simp only [algebraicCurvatureOperatorQuadraticEval, algebraicCurvatureIdentityQuadraticEval,
      hval, hK] at hh ⊢
    exact hh
  have hmain := DifferentialGeometry.Geometry.Compactness.CheegerGromov.sectional_nonnegative_of_pointed_admissible_pinching_eventually
    (X := X.toFlowSequence.atTime t) (L := P) (F := F) C hcanonical hPhi X.scale
    X.scale_pos (X.scale_tendsto.comp hf) hpinching
  intro x _ v w
  have hvec : (fun i => ![v, w, w, v] i) = vec4 (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) v w w v := by
    funext i
    fin_cases i <;> simp [vec4]
  simpa only [SecLower, zero_mul, metricRm04StandardAt_apply, hvec] using hmain x v w

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

set_option autoImplicit false
noncomputable section
open scoped Topology
namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff ENNReal
universe u
attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_complete_nonnegative_backward_metric_limit_before_time_of_scalar_le
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa)
    (hsigma : 0 < sigma) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ A : ℝ, ∃ delta : ℝ, ∃ hd : 0 < delta,
        ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
          (J : Analysis.TimeInterval.RealTimeInterval) (B : BackwardExtension L J) (s : ℝ), s ∈ J.carrier →
          (∀ x : L.space.M, B.solution.scalar s x ≤ A) →
          ∃ U : ℕ → TopologicalSpace.Opens L.space.M,
            (∀ n, (U n : Set L.space.M) = riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
              (B.solution.metric s) L.space.basepoint ((n : ℝ) + 1)) ∧
            DifferentialGeometry.Topology.ExhaustsByOpen (fun n => (U n : Set L.space.M)) ∧
            ∃ N : ℕ → ℕ, ∃ S : ∀ n, ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U n),
              (∀ n i, IsSolutionOn (S n i) (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith))) ∧
              (∀ n i, (U n : Set L.space.M) ⊆
                (L.maps.partialDiffeomorph (B.subseq (i + N n))).source) ∧
              (∀ n i t (x : U n) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
                ((S n i).metric t).inner x v w =
                  ((X.term (L.subseq (B.subseq (i + N n)))).S.metric (t + s)).inner
                    (L.maps.partialDiffeomorph (B.subseq (i + N n)) x)
                    (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph (B.subseq (i + N n))) x v)
                    (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph (B.subseq (i + N n))) x w)) ∧
              ∃ rho : ℕ → ℕ, StrictMono rho ∧
                ∃ G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M,
                  G 0 = B.solution.metric s ∧
                  IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.space.M)) (Analysis.TimeInterval.RealTimeInterval.closed (-delta / 2) 0 (by linarith)) ∧
                  (∀ t ∈ Icc (-delta / 2) 0, SecLower (G t) 0 univ) ∧
                  (∀ t ∈ Icc (-delta / 2) 0, RiemannianMetricComplete (G t)) ∧
                  (∀ n, ∀ K : Set (U n), IsCompact K → ∀ order : ℕ,
                    ∀ epsilon : ℝ, 0 < epsilon → ∃ j : ℕ,
                      ∀ i ≥ j, ∀ t ∈ Icc (-delta / 2) 0,
                        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K order ((S n (rho i - N n)).metric t)
                          ((G t).restrictOpen (U n))
                          ((B.solution.metric s).restrictOpen (U n)) < epsilon) ∧
                  ∀ t ∈ Icc (-delta / 2) 0, t + s ∈ J.carrier →
                    G t = B.solution.metric (t + s) := by
  obtain ⟨epsStar, hepsStar, hlocal⟩ :=
    exists_local_pullback_solutions_before_time_of_scalar_le hmod hsigma hPhi
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle A
  obtain ⟨delta, hd, hdeltaA⟩ := hlocal eps heps hle A
  refine ⟨delta, hd, ?_⟩
  intro X L J B s hs hscalar
  have hdelta := hdeltaA X L J B s hs hscalar
  let _ : ConnectedSpace L.space.M := L.connected
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let U : ℕ → TopologicalSpace.Opens L.space.M := fun n =>
    ⟨riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (B.solution.metric s) L.space.basepoint ((n : ℝ) + 1),
      Geometry.Metric.isOpen_riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (B.solution.metric s) L.space.basepoint _⟩
  have hbase (n : ℕ) : L.space.basepoint ∈ U n := by
    change riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (B.solution.metric s)
      L.space.basepoint L.space.basepoint < ENNReal.ofReal ((n : ℝ) + 1)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hbounded (n : ℕ) : (U n : Set L.space.M) ⊆
      riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (B.solution.metric s)
        L.space.basepoint ((n : ℝ) + 1) := by
    intro x hx
    exact (show riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (B.solution.metric s)
      L.space.basepoint x < ENNReal.ofReal ((n : ℝ) + 1) from hx).le
  have hmono : Monotone (fun n => (U n : Set L.space.M)) := by
    intro n m hnm
    exact riemannianBallOf_mono _ _ (by exact_mod_cast Nat.add_le_add_right hnm 1)
  have hcover : (⋃ n, (U n : Set L.space.M)) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt (riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      (B.solution.metric s) L.space.basepoint x).toReal
    refine mem_iUnion.mpr ⟨n, ?_⟩
    exact (ENNReal.lt_ofReal_iff_toReal_lt
      (riemannianEDistOf_ne_top (B.solution.metric s) _ _)).mpr (by linarith only [hn])
  have hexhausts : DifferentialGeometry.Topology.ExhaustsByOpen (fun n => (U n : Set L.space.M)) := by
    refine ⟨fun n => (U n).isOpen, fun n => hmono (Nat.le_succ n), ?_⟩
    intro K hK
    obtain ⟨n, hn⟩ := hK.elim_directed_cover (fun n => (U n : Set L.space.M))
      (fun n => (U n).isOpen) (by rw [hcover]; exact subset_univ K)
      (fun n m => ⟨max n m, hmono (le_max_left n m), hmono (le_max_right n m)⟩)
    exact ⟨n, fun m hnm => hn.trans (hmono hnm)⟩
  have hUcover : ∀ x : L.space.M, ∃ n, x ∈ U n := by
    intro x
    have hx : x ∈ ⋃ n, (U n : Set L.space.M) := by rw [hcover]; trivial
    exact mem_iUnion.mp hx
  let _ (n : ℕ) : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (U n).isOpen)
  have hlocalU (n : ℕ) :=
    hdelta L.space.basepoint ((n : ℝ) + 1) (by positivity) (U n) (hbounded n)
  choose N S hS hsource hmetric hterminal C hC hjet using hlocalU
  obtain ⟨conv, hcanonical⟩ := B.convergence.exists_canonical_metric_convergence
    (t := 0 + s) (by simpa only [zero_add] using hs)
  let P : Convergence.MetricCompactLimit ((X.toFlowSequence.timeShift s).atTime 0) := {
    subseq := L.subseq ∘ B.subseq
    strictMono := L.strictMono.comp B.strictMono
    limit := { L.space with metric := B.solution.metric (0 + s) }
    limit_complete := by simpa only [zero_add] using B.complete s hs
    maps := X.toFlowSequence.sliceMaps
      (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subsequenceMaps L.maps B.subseq B.strictMono) B.solution.metric (0 + s)
    convergence := { metrics := conv } }
  have hslab : Icc (-delta / 2) 0 ⊆
      (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith only [hd])).carrier := by
    intro t ht
    exact ⟨by linarith only [hd, ht.1], ht.2⟩
  have hreg : Ico (-delta / 2) 0 ⊆
      (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith only [hd])).regular := by
    intro t ht
    exact ⟨by linarith only [hd, ht.1], ht.2⟩
  obtain ⟨rho, hrho, g, hg0, hgsol, hconv, hoverlap⟩ :=
    exists_common_solution_subsequence_on_terminal_maps_of_terminal_convergence
      (X.toFlowSequence.timeShift s) P U hbase
      (fun _ => Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith only [hd]))
      S hS (fun n => (B.solution.metric s).restrictOpen (U n))
      (fun _ => -delta / 2) (fun _ => 0) (fun _ => by linarith only [hd])
      (fun _ => hslab) (fun _ => hreg) hterminal (by
        intro n K _hK q
        exact ⟨C n q, hC n q, Eventually.of_forall fun i t ht x _ =>
          hjet n i q t ⟨by linarith only [hd, ht.1], ht.2⟩ x⟩)
      N hsource (fun n i t x v w _ht _hx => hmetric n i t x v w)
  obtain ⟨G, hGsol, hG⟩ := exists_solution_of_compatible_open_cover U hUcover g hgsol
    (fun n m t ht => hoverlap n m (U n ⊓ U m) inf_le_left inf_le_right t ht ht)
  have hG0 : G 0 = B.solution.metric s := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    obtain ⟨n, hxn⟩ := hUcover x
    have heq := (hG n 0 ⟨by linarith only [hd], le_rfl⟩).trans (hg0 n)
    exact congrArg (fun k : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (U n) => k.inner ⟨x, hxn⟩ v w) heq
  have hs0 : s ≤ 0 := by
    obtain ⟨i, hi⟩ := (eventually_mem_backwardWindow B hs).exists
    exact hi.2
  have hsec : ∀ t ∈ Icc (-delta / 2) 0, SecLower (G t) 0 univ := by
    intro t ht x _hx v w
    obtain ⟨n, hxn⟩ := hUcover x
    let f : ℕ → ℕ := fun i => L.subseq (B.subseq (rho i - N n + N n))
    let F (i : ℕ) := L.maps.partialDiffeomorph (B.subseq (rho i - N n + N n))
    obtain ⟨Psi, _hPsi, Ct, hcanonicalt⟩ :=
      Convergence.exists_pointed_metric_convergence_of_pullback_on_open
        (X.toFlowSequence.atTime (t + s)) L.space f F (U n) (hbase n)
        (fun i => hsource n (rho i - N n))
        (fun i => L.maps.basepoint_map (B.subseq (rho i - N n + N n)))
        (fun i => (S n (rho i - N n)).metric t)
        ((G t).restrictOpen (U n)) ((B.solution.metric s).restrictOpen (U n))
        (fun i => hmetric n (rho i - N n) t) (by
          intro K hK order epsilon hepsilon
          obtain ⟨j, hj⟩ := hconv n K hK order epsilon hepsilon
          exact ⟨j, fun i hi => by rw [hG n t ht]; exact hj i hi t ht⟩)
    have hf : Tendsto f atTop atTop := by
      have heq : f =ᶠ[atTop] fun i => L.subseq (B.subseq (rho i)) := by
        filter_upwards [eventually_ge_atTop (N n)] with i hi
        dsimp only [f]
        rw [Nat.sub_add_cancel (hi.trans (hrho.id_le i))]
      exact (L.strictMono.tendsto_atTop.comp
        (B.strictMono.tendsto_atTop.comp hrho.tendsto_atTop)).congr' heq.symm
    have hn := X.secLower_zero_of_slice_convergence hPhi
      (show t + s ≤ 0 by linarith only [hs0, ht.2]) hf Ct hcanonicalt
    have hn' := hn (⟨x, hxn⟩ : U n) (mem_univ _) v w
    have hvec : (fun i => ![v, w, w, v] i) = vec4 (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) v w w v := by
      funext i
      exact Fin.cases rfl (fun i =>
        Fin.cases rfl (fun i =>
          Fin.cases rfl (fun i => Fin.cases rfl (fun i => Fin.elim0 i) i) i) i) i
    have hcurv : 0 ≤ metricRm04StandardAt ((G t).restrictOpen (U n))
        (⟨x, hxn⟩ : U n) v w w v := by
      simp only [zero_mul] at hn'
      change 0 ≤ metricRm04At ((G t).restrictOpen (U n)) (⟨x, hxn⟩ : U n)
        (fun i : Fin 4 => ![v, w, w, v] i) at hn'
      erw [metricRm04StandardAt_apply]
      rw [hvec] at hn'
      exact hn'
    rw [metricRm04StandardAt_restrictOpen (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (G t) (U n)
      (⟨x, hxn⟩ : U n) v w w v, mfderiv_subtype_val (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (U n) (⟨x, hxn⟩ : U n)]
      at hcurv
    change 0 ≤ metricRm04At (G t) x (vec4 (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) v w w v) at hcurv
    simpa only [zero_mul, hvec] using hcurv
  have hcomplete : ∀ t ∈ Icc (-delta / 2) 0, RiemannianMetricComplete (G t) := by
    intro t ht
    apply complete_at_earlier_time_of_ricci_nonnegative
      ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.space.M)) hGsol
      (a := -delta / 2) (b := 0) (fun _ h => h) (fun _ h => h)
    · intro r hr y v
      change 0 ≤ metricRicciAt (G r) y (vec2 v v)
      rw [metricRicciAt_apply_eq_ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (G r) y v v]
      apply DifferentialGeometry.Geometry.Comparison.BonnetMyers.ricci_nonneg_of_sec
        (G r) y
      apply (metricRm04At_mem_tensor04SectionalNonnegativeCone_iff (G r) y).mpr
      intro a b
      have hh := hsec r ⟨hr.1.le, hr.2.le⟩ y (mem_univ _) a b
      have hvec : (fun i => ![a, b, b, a] i) = vec4 (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a b b a := by
        funext i
        exact Fin.cases rfl (fun i =>
          Fin.cases rfl (fun i =>
            Fin.cases rfl (fun i => Fin.cases rfl (fun i => Fin.elim0 i) i) i) i) i
      simpa only [zero_mul, metricRm04StandardAt_apply, hvec] using hh
    · change RiemannianMetricComplete (G 0)
      rw [hG0]
      exact ⟨MetricComplete.complete { L.space with metric := B.solution.metric s }
        (B.complete s hs)⟩
    · exact ht
  refine ⟨U, fun _ => rfl, hexhausts, N, S, hS, hsource, hmetric,
    rho, hrho, G, hG0, hGsol, hsec, hcomplete, ?_, ?_⟩
  · intro n K hK order epsilon hepsilon
    obtain ⟨j, hj⟩ := hconv n K hK order epsilon hepsilon
    refine ⟨j, fun i hi t ht => ?_⟩
    rw [hG n t ht]
    exact hj i hi t ht
  · intro t ht hts
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    obtain ⟨n, hxn⟩ := hUcover x
    have hconvT : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts
        (fun i => (S n (rho i - N n)).metric t) (g n t)
        ((B.solution.metric s).restrictOpen (U n)) := by
      intro K hK order epsilon hepsilon
      obtain ⟨j, hj⟩ := hconv n K hK order epsilon hepsilon
      exact ⟨j, fun i hi => hj i hi t ht⟩
    have hnew := DifferentialGeometry.Geometry.Metric.Convergence.metricCInf_inner (fun i => (S n (rho i - N n)).metric t) (g n t)
      ((B.solution.metric s).restrictOpen (U n)) hconvT (⟨x, hxn⟩ : U n) v w
    have hold := (B.convergence.tendsto_metric_inner hts x v w).comp hrho.tendsto_atTop
    have heq := (eventually_ge_atTop (N n)).mono (fun i hi => by
      have hh := hmetric n (rho i - N n) t (⟨x, hxn⟩ : U n) v w
      rw [Nat.sub_add_cancel (hi.trans (hrho.id_le i))] at hh
      exact hh)
    have hinner := tendsto_nhds_unique (hnew.congr' heq) hold
    have hrestrict := congrArg
      (fun k : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (U n) => k.inner (⟨x, hxn⟩ : U n) v w)
      (hG n t ht)
    exact hrestrict.trans hinner

theorem exists_complete_nonnegative_backward_metric_limit_before_time_of_model_curvature_bound
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa)
    (hsigma : 0 < sigma) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
        (J : Analysis.TimeInterval.RealTimeInterval) (B : BackwardExtension L J) (s : ℝ), s ∈ J.carrier →
        ∃ delta : ℝ, ∃ hd : 0 < delta,
          ∃ U : ℕ → TopologicalSpace.Opens L.space.M,
            (∀ n, (U n : Set L.space.M) = riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
              (B.solution.metric s) L.space.basepoint ((n : ℝ) + 1)) ∧
            DifferentialGeometry.Topology.ExhaustsByOpen (fun n => (U n : Set L.space.M)) ∧
            ∃ N : ℕ → ℕ, ∃ S : ∀ n, ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U n),
              (∀ n i, IsSolutionOn (S n i) (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith))) ∧
              (∀ n i, (U n : Set L.space.M) ⊆
                (L.maps.partialDiffeomorph (B.subseq (i + N n))).source) ∧
              (∀ n i t (x : U n) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
                ((S n i).metric t).inner x v w =
                  ((X.term (L.subseq (B.subseq (i + N n)))).S.metric (t + s)).inner
                    (L.maps.partialDiffeomorph (B.subseq (i + N n)) x)
                    (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph (B.subseq (i + N n))) x v)
                    (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph (B.subseq (i + N n))) x w)) ∧
              ∃ rho : ℕ → ℕ, StrictMono rho ∧
                ∃ G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M,
                  G 0 = B.solution.metric s ∧
                  IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.space.M)) (Analysis.TimeInterval.RealTimeInterval.closed (-delta / 2) 0 (by linarith)) ∧
                  (∀ t ∈ Icc (-delta / 2) 0, SecLower (G t) 0 univ) ∧
                  (∀ t ∈ Icc (-delta / 2) 0, RiemannianMetricComplete (G t)) ∧
                  (∀ n, ∀ K : Set (U n), IsCompact K → ∀ order : ℕ,
                    ∀ epsilon : ℝ, 0 < epsilon → ∃ j : ℕ,
                      ∀ i ≥ j, ∀ t ∈ Icc (-delta / 2) 0,
                        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K order ((S n (rho i - N n)).metric t)
                          ((G t).restrictOpen (U n))
                          ((B.solution.metric s).restrictOpen (U n)) < epsilon) ∧
                  ∀ t ∈ Icc (-delta / 2) 0, t + s ∈ J.carrier →
                    G t = B.solution.metric (t + s) := by
  obtain ⟨epsStar, hepsStar, hflow⟩ :=
    exists_complete_nonnegative_backward_metric_limit_before_time_of_scalar_le hmod hsigma hPhi
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle X L J B s hs
  obtain ⟨C, hC⟩ := B.compact_time_bound s s le_rfl
    (by simpa only [Icc_self, singleton_subset_iff] using hs)
  let A : ℝ := (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt C
  have hscalar : ∀ x : L.space.M, B.solution.scalar s x ≤ A := by
    intro x
    exact (le_abs_self _).trans ((scalar_abs_le_rm (B.solution.metric s) x).trans
      (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (hC s ⟨le_rfl, le_rfl⟩ x)) (by positivity)))
  obtain ⟨width, hw, hwidth⟩ := hflow eps heps hle A
  exact ⟨width, hw, hwidth X L J B s hs hscalar⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_convergent_backward_flow_before_time_of_scalar_le
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa)
    (hsigma : 0 < sigma) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ A : ℝ, ∃ width : ℝ, ∃ hw : 0 < width,
        ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
          (J : Analysis.TimeInterval.RealTimeInterval) (B : BackwardExtension L J) (s : ℝ), s ∈ J.carrier →
          (∀ x : L.space.M, B.solution.scalar s x ≤ A) →
          ∃ rho : ℕ → ℕ, ∃ hrho : StrictMono rho,
          ∃ T : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.space.M),
            IsSolutionOn T (Analysis.TimeInterval.RealTimeInterval.closed (s - width) s (by linarith)) ∧ T.metric s = B.solution.metric s ∧
            (∀ t ∈ Icc (s - width) s, SecLower (T.metric t) 0 univ) ∧
            (∀ t ∈ Icc (s - width) s, RiemannianMetricComplete (T.metric t)) ∧
            Compactness.Limits.ConvergesOn (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subsequenceMaps L.maps (B.subseq ∘ rho)
              (B.strictMono.comp hrho)) T (Analysis.TimeInterval.RealTimeInterval.closed (s - width) s (by linarith)) ∧
            (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (s - width) s, ∀ x : L.space.M,
              Noncollapsing.FlowMetricBall.rmNormSq T t x ≤ C) ∧
            ∀ t ∈ Icc (s - width) s, t ∈ J.carrier →
              T.metric t = B.solution.metric t := by
  obtain ⟨epsFlow, hepsFlow, hflow⟩ :=
    exists_complete_nonnegative_backward_metric_limit_before_time_of_scalar_le
      hmod hsigma hPhi
  obtain ⟨epsBound, hepsBound, hbound⟩ :=
    exists_source_curvature_bound_before_time_of_scalar_le hmod hsigma hPhi
  refine ⟨min epsFlow epsBound, lt_min hepsFlow hepsBound, ?_⟩
  intro eps heps hle A
  obtain ⟨delta, hd, hflowA⟩ := hflow eps heps (hle.trans (min_le_left _ _)) A
  obtain ⟨radius, depth, C₀, _hradius, hdepth, hC₀, hsourceBoundA⟩ :=
    hbound eps heps (hle.trans (min_le_right _ _)) A
  let width := min (delta / 4) depth
  have hw : 0 < width := lt_min (by positivity) hdepth
  have hwd : width ≤ delta / 4 := min_le_left _ _
  have hwb : width ≤ depth := min_le_right _ _
  have hwidthHalf : width < delta / 2 := by
    linarith only [hd, hwd]
  refine ⟨width, hw, ?_⟩
  intro X L J B s hs hscalarA
  obtain ⟨U, _hUeq, hexhausts, N, S, hS, hsource, hmetric,
    rho, hrho, G, hG0, hG, hsec, hcomplete, hconv, hoverlap⟩ :=
      hflowA X L J B s hs hscalarA
  have hsourceBound := hsourceBoundA X L J B s hs hscalarA
  let D := Analysis.TimeInterval.RealTimeInterval.closed (s - delta / 2) s
    (by linarith only [hd] : s - delta / 2 ≤ s)
  let V : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.space.M) :=
    { metric := fun t => G (t - s) }
  have hV : IsSolutionOn V D := by
    have ht := isSolutionOn_timeShift hG (-s)
    apply isSolutionOn_timeRestrict ht
    · intro t ht
      change t + -s ∈ Icc (-delta / 2) 0
      exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    · intro t ht
      change t + -s ∈ Ioo (-delta / 2) 0
      exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  let T := V
  have htimes : Icc (s - width) s ⊆ Icc (s - delta / 2) s := by
    intro t ht
    exact ⟨by linarith only [ht.1, hwidthHalf], ht.2⟩
  have hT : IsSolutionOn T (Analysis.TimeInterval.RealTimeInterval.closed (s - width) s (sub_le_self s hw.le)) := isSolutionOn_timeRestrict hV htimes
    (Ioo_subset_Ioo (sub_lt_sub_left hwidthHalf s).le le_rfl)
  have hshift (t : ℝ) (ht : t ∈ Icc (s - width) s) : t - s ∈ Icc (-delta / 2) 0 := by
    exact ⟨by linarith only [ht.1, hwidthHalf], sub_nonpos.mpr ht.2⟩
  have hcompare : ∀ K : Set L.space.M, IsCompact K → ∀ a b : ℝ, a ≤ b →
      Icc a b ⊆ Icc (s - width) s → ∀ order : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
        ∀ᶠ i in atTop, K ⊆ (L.maps.partialDiffeomorph (B.subseq (rho i))).source ∧
          Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn T.metric
            ((X.term (L.subseq (B.subseq (rho i)))).S.metric)
            (L.maps.partialDiffeomorph (B.subseq (rho i))) K (Icc a b) order epsilon) := by
    intro K hK a b hab hsub order epsilon hepsilon
    obtain ⟨n, hn⟩ := hexhausts.subset K hK
    have hKn : K ⊆ U n := hn n le_rfl
    let S' (i : ℕ) := (S n (rho i - N n)).timeShift (-s)
    have hS' (i : ℕ) : IsSolutionOn (S' i) D := by
      apply isSolutionOn_timeRestrict (isSolutionOn_timeShift (hS n (rho i - N n)) (-s))
      · intro t ht
        change t + -s ∈ Icc (-delta) 0
        exact ⟨by linarith only [ht.1, hd], by linarith only [ht.2]⟩
      · intro t ht
        change t + -s ∈ Ioo (-delta) 0
        exact ⟨by linarith only [ht.1, hd], by linarith only [ht.2]⟩
    have hconv' : ∀ K : Set (U n), IsCompact K → ∀ p : ℕ,
        ∀ eta : ℝ, 0 < eta → ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc (s - width) s,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p ((S' i).metric t)
            ((V.metric t).restrictOpen (U n))
            ((B.solution.metric s).restrictOpen (U n)) < eta := by
      intro K hK p eta heta
      obtain ⟨j, hj⟩ := hconv n K hK p eta heta
      refine ⟨j, fun i hi t ht => ?_⟩
      exact hj i hi (t - s) (hshift t ht)
    have hpair : ∀ i t (x : U n) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
        ((S' i).metric t).inner x v w =
          ((X.term (L.subseq (B.subseq (rho i - N n + N n)))).S.metric t).inner
            (L.maps.partialDiffeomorph (B.subseq (rho i - N n + N n)) x)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph
              (B.subseq (rho i - N n + N n))) x v)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph
              (B.subseq (rho i - N n + N n))) x w) := by
      intro i t x v w
      change (((S n (rho i - N n)).metric (t + -s)).inner x v) w = _
      simpa only [neg_add_cancel_right] using
        hmetric n (rho i - N n) (t + -s) x v w
    have hcomp (Q : Set ℝ) (hQ : UniqueDiffOn ℝ Q) (hQsub : Q ⊆ Icc (s - width) s) :=
      eventually_metricComparisonOn_of_local_flow_convergence (U n) S' hS' V hV
        (sub_lt_sub_left hwidthHalf s)
        (sub_lt_self s hw) rfl Subset.rfl
        ((B.solution.metric s).restrictOpen (U n)) hconv'
        (fun i => (X.term (L.subseq (B.subseq (rho i - N n + N n)))).S.metric)
        (fun i => L.maps.partialDiffeomorph (B.subseq (rho i - N n + N n)))
        hpair hQ hQsub hK hKn order hepsilon
    have hcomp' : ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn V.metric
          ((X.term (L.subseq (B.subseq (rho i - N n + N n)))).S.metric)
          (L.maps.partialDiffeomorph (B.subseq (rho i - N n + N n)))
          K (Icc a b) order epsilon) := by
      rcases lt_or_eq_of_le hab with hab' | rfl
      · exact hcomp _ (uniqueDiffOn_Icc hab') hsub
      · filter_upwards [hcomp (Icc (s - width) s)
          (uniqueDiffOn_Icc (sub_lt_self s hw)) Subset.rfl] with i hi
        obtain ⟨Ci⟩ := hi
        rw [Icc_self]
        exact ⟨Ci.restrictTimeSingleton (hsub (by simp)) hepsilon.le⟩
    filter_upwards [hcomp', eventually_ge_atTop (N n)] with i hi hiN
    have heq : rho i - N n + N n = rho i := Nat.sub_add_cancel (hiN.trans (hrho.id_le i))
    have hsrc := hsource n (rho i - N n)
    rw [heq] at hi hsrc
    exact ⟨hKn.trans hsrc, hi⟩
  have hconvergence : Compactness.Limits.ConvergesOn (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subsequenceMaps L.maps (B.subseq ∘ rho)
      (B.strictMono.comp hrho)) T (Analysis.TimeInterval.RealTimeInterval.closed (s - width) s (sub_le_self s hw.le)) := by
    intro K hK a b hab hsub order epsilon hepsilon
    have hf := L.strictMono.comp (B.strictMono.comp hrho)
    have hdepth := (X.depth_tendsto.comp hf.tendsto_atTop).eventually_ge_atTop (width - s)
    have hs0 : s ≤ 0 := by
      obtain ⟨i, hi⟩ := (eventually_mem_backwardWindow B hs).exists
      exact hi.2
    filter_upwards [hcompare K hK a b hab hsub order epsilon hepsilon, hdepth]
      with i hi hdi
    refine ⟨?_, hi.1, hi.2⟩
    intro t ht
    rw [X.carrier_eq]
    have htt := hsub ht
    change width - s ≤ X.depth (L.subseq (B.subseq (rho i))) at hdi
    change t ∈ Icc (-(2 * X.depth (L.subseq (B.subseq (rho i))))) 0
    exact ⟨by linarith only [htt.1, hdi, X.depth_pos (L.subseq (B.subseq (rho i)))],
      htt.2.trans hs0⟩
  let C : ℝ := (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt C₀
  have hC : 0 ≤ C := by positivity
  have hscalar : ∀ t ∈ Icc (s - width) s, ∀ x : L.space.M,
      |metricScalarAt (T.metric t) x| ≤ C := by
    intro t ht x
    obtain ⟨Ct, hcanonical⟩ := hconvergence.exists_canonical_metric_convergence ht
    have hlimit := (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.pointedScalar_tendsto_of_metricCG_canonical_domains
      Ct hcanonical x).abs
    apply le_of_tendsto hlimit
    filter_upwards [hrho.tendsto_atTop.eventually
      (hsourceBound {x} isCompact_singleton)] with i hi
    have hrm := hi.2.2.2 t ⟨by linarith only [ht.1, hwb], ht.2⟩ x (mem_singleton x)
      (L.maps.partialDiffeomorph (B.subseq (rho i)) x) (by
        change riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) _ _ _ ≤ _
        erw [riemannianEDistOf_self]
        exact bot_le)
    have hrm' : Noncollapsing.FlowMetricBall.rmNormSq (X.term (L.subseq (B.subseq (rho i)))).S t
        (L.maps.partialDiffeomorph (B.subseq (rho i)) x) ≤ C₀ :=
      (rmNormSq_eq_curvDerivNormSq X (L.subseq (B.subseq (rho i))) t
        (L.maps.partialDiffeomorph (B.subseq (rho i)) x)).le.trans hrm
    exact (scalar_abs_le_rm ((X.term (L.subseq (B.subseq (rho i)))).S.metric t)
      (L.maps.partialDiffeomorph (B.subseq (rho i)) x)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrm') (by positivity))
  have hrm : ∀ t ∈ Icc (s - width) s, ∀ x : L.space.M,
      Noncollapsing.FlowMetricBall.rmNormSq T t x ≤ 100 ^ 2 * C ^ 2 := by
    intro t ht x
    have hnonneg : metricAlgebraicCurvatureTensorAt (T.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone := by
      apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff_sectional
        (T.metric t) x (by simp [ThreeSpace])).mpr
      intro v w
      have hvec : (fun i => ![v, w, w, v] i) = vec4 (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) v w w v := by
        funext i
        fin_cases i <;> simp [vec4]
      change 0 ≤ metricRm04StandardAt (G (t - s)) x v w w v
      simpa only [zero_mul, metricRm04StandardAt_apply, hvec] using
        hsec (t - s) (hshift t ht) x (mem_univ x) v w
    have hnorm := normSq_metricRm04_le_scalar_sq_of_curvatureOperator_nonnegative
      (T.metric t) x (by simp [ThreeSpace]) hnonneg
    have hsquare : (metricScalarAt (T.metric t) x) ^ 2 ≤ C ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hC).mpr (hscalar t ht x)
    exact hnorm.trans (mul_le_mul_of_nonneg_left hsquare (by positivity))
  refine ⟨rho, hrho, T, hT, ?_, ?_, ?_, hconvergence,
    ⟨100 ^ 2 * C ^ 2, by positivity, hrm⟩, ?_⟩
  · change G (s - s) = _
    simpa only [sub_self] using hG0
  · intro t ht
    exact hsec (t - s) (hshift t ht)
  · intro t ht
    exact hcomplete (t - s) (hshift t ht)
  · intro t ht htJ
    have h := hoverlap (t - s) (hshift t ht)
      (by simpa only [sub_add_cancel] using htJ)
    change G (t - s) = B.solution.metric t
    simpa only [sub_add_cancel] using h

theorem exists_convergent_backward_flow_before_time_of_model_curvature_bound
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa)
    (hsigma : 0 < sigma) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
        (J : Analysis.TimeInterval.RealTimeInterval) (B : BackwardExtension L J) (s : ℝ), s ∈ J.carrier →
        ∃ width : ℝ, ∃ hw : 0 < width, ∃ rho : ℕ → ℕ, ∃ hrho : StrictMono rho,
          ∃ T : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.space.M),
            IsSolutionOn T (Analysis.TimeInterval.RealTimeInterval.closed (s - width) s (by linarith)) ∧ T.metric s = B.solution.metric s ∧
            (∀ t ∈ Icc (s - width) s, SecLower (T.metric t) 0 univ) ∧
            (∀ t ∈ Icc (s - width) s, RiemannianMetricComplete (T.metric t)) ∧
            Compactness.Limits.ConvergesOn (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subsequenceMaps L.maps (B.subseq ∘ rho)
              (B.strictMono.comp hrho)) T (Analysis.TimeInterval.RealTimeInterval.closed (s - width) s (by linarith)) ∧
            (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (s - width) s, ∀ x : L.space.M,
              Noncollapsing.FlowMetricBall.rmNormSq T t x ≤ C) ∧
            ∀ t ∈ Icc (s - width) s, t ∈ J.carrier →
              T.metric t = B.solution.metric t := by
  obtain ⟨epsStar, hepsStar, hflow⟩ :=
    exists_convergent_backward_flow_before_time_of_scalar_le hmod hsigma hPhi
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle X L J B s hs
  obtain ⟨C, hC⟩ := B.compact_time_bound s s le_rfl
    (by simpa only [Icc_self, singleton_subset_iff] using hs)
  let A : ℝ := (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt C
  have hscalar : ∀ x : L.space.M, B.solution.scalar s x ≤ A := by
    intro x
    exact (le_abs_self _).trans ((scalar_abs_le_rm (B.solution.metric s) x).trans
      (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (hC s ⟨le_rfl, le_rfl⟩ x)) (by positivity)))
  obtain ⟨width, hw, hwidth⟩ := hflow eps heps hle A
  exact ⟨width, hw, hwidth X L J B s hs hscalar⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {N M : Type*} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space N] [SigmaCompactSpace N]
  [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]

omit [SigmaCompactSpace N] in
private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.nonempty_metricComparisonOn_glue
    {h₁ h₂ : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N}
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {F : N → M} {K : Set N}
    {l a c s b : ℝ} (hla : l ≤ a) (hac : a < c) (hcs : c < s) (hsb : s ≤ b)
    {order : ℕ} {eps : ℝ}
    (C₁ : DifferentialGeometry.Geometry.Neck.MetricComparisonOn h₁ g F K (Icc l s) order eps)
    (C₂ : DifferentialGeometry.Geometry.Neck.MetricComparisonOn h₂ g F K (Icc a b) order eps)
    (heq : EqOn h₁ h₂ (Icc a s)) :
    Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun t => if t ≤ c then h₁ t else h₂ t)
      g F K (Icc l b) order eps) := by
  exact DifferentialGeometry.Geometry.Neck.MetricComparisonOn.glue
    hla hac hcs hsb C₁ C₂ heq

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

open DifferentialGeometry.Geometry.Metric.Comparison

private theorem backwardExtension_of_overlapping_flow
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {l a s : ℝ} (hla : l < a) (has : a < s) (hs : s < 0)
    (B : BackwardExtension L (Analysis.TimeInterval.RealTimeInterval.closed a 0 (has.trans hs).le))
    (rho : ℕ → ℕ) (hrho : StrictMono rho)
    (T : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.space.M))
    (hT : IsSolutionOn T (Analysis.TimeInterval.RealTimeInterval.closed l s (hla.trans has).le))
    (hTnonneg : ∀ t ∈ Icc l s, SecLower (T.metric t) 0 univ)
    (hTcomplete : ∀ t ∈ Icc l s, RiemannianMetricComplete (T.metric t))
    (hTconv : Compactness.Limits.ConvergesOn (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subsequenceMaps L.maps (B.subseq ∘ rho)
      (B.strictMono.comp hrho)) T (Analysis.TimeInterval.RealTimeInterval.closed l s (hla.trans has).le))
    (hTbound : ∃ C : ℝ, ∀ t ∈ Icc l s, ∀ x : L.space.M,
      Noncollapsing.FlowMetricBall.rmNormSq T t x ≤ C)
    (heq : EqOn T.metric B.solution.metric (Icc a s)) :
    ∃ E : BackwardExtension L (Analysis.TimeInterval.RealTimeInterval.closed l 0 (hla.trans (has.trans hs)).le),
      E.subseq = B.subseq ∘ rho ∧
      EqOn E.solution.metric B.solution.metric (Icc a 0) ∧
      EqOn E.solution.metric T.metric (Icc l s) := by
  classical
  let c := (a + s) / 2
  have hac : a < c := by dsimp [c]; linarith
  have hcs : c < s := by dsimp [c]; linarith
  let g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M :=
    fun t => if t ≤ c then T.metric t else B.solution.metric t
  have hgT : EqOn g T.metric (Icc l s) := by
    intro t ht
    dsimp [g]
    split_ifs with htc
    · rfl
    · exact (heq ⟨(hac.trans (lt_of_not_ge htc)).le, ht.2⟩).symm
  have hgB : EqOn g B.solution.metric (Icc a 0) := by
    intro t ht
    dsimp [g]
    split_ifs with htc
    · exact heq ⟨ht.1, htc.trans hcs.le⟩
    · rfl
  let D := Analysis.TimeInterval.RealTimeInterval.closed l 0 (hla.trans (has.trans hs)).le
  let V : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.space.M) := { metric := g }
  have hVT : IsSolutionOn (V) (Analysis.TimeInterval.RealTimeInterval.closed l s (hla.trans has).le) := by
    exact hT.congr_metric (fun t ht => (hgT ht).symm)
  have hVB : IsSolutionOn (V) (Analysis.TimeInterval.RealTimeInterval.closed a 0 (has.trans hs).le) := by
    exact B.isSolution.congr_metric (fun t ht => (hgB ht).symm)
  have hV : IsSolutionOn V D := by
    apply isSolutionOn_of_local_time_restrictions V
    intro t ht
    by_cases htc : t ≤ c
    · refine ⟨Iio s, isOpen_Iio, htc.trans_lt hcs,
        Analysis.TimeInterval.RealTimeInterval.closed l s (hla.trans has).le, ?_, ?_, hVT⟩
      · intro r hr
        exact ⟨hr.1.1, hr.2.le⟩
      · intro r hr
        exact ⟨hr.1.1, hr.2⟩
    · refine ⟨Ioi a, isOpen_Ioi, hac.trans (lt_of_not_ge htc),
        Analysis.TimeInterval.RealTimeInterval.closed a 0 (has.trans hs).le, ?_, ?_, hVB⟩
      · intro r hr
        exact ⟨hr.2.le, hr.1.2⟩
      · intro r hr
        exact ⟨hr.2, hr.1.2⟩
  have hconv : Compactness.Limits.ConvergesOn (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subsequenceMaps L.maps (B.subseq ∘ rho)
      (B.strictMono.comp hrho)) V D := by
    intro K hK u v huv hsub order eta heta
    by_cases hvs : v ≤ c
    · have hsubT : Icc u v ⊆ Icc l s := fun t ht =>
        ⟨(hsub ht).1, ht.2.trans (hvs.trans hcs.le)⟩
      filter_upwards [hTconv K hK u v huv hsubT order eta heta] with i hi
      obtain ⟨Ci⟩ := hi.2.2
      exact ⟨hi.1, hi.2.1,
        DifferentialGeometry.Geometry.Neck.MetricComparisonOn.congr_reference Ci (fun t ht => hgT (hsubT ht))⟩
    · by_cases hcu : c ≤ u
      · have hsubB : Icc u v ⊆ Icc a 0 := fun t ht =>
          ⟨hac.le.trans (hcu.trans ht.1), (hsub ht).2⟩
        filter_upwards [hrho.tendsto_atTop.eventually
          (B.convergence K hK u v huv hsubB order eta heta)] with i hi
        obtain ⟨Ci⟩ := hi.2.2
        exact ⟨hi.1, hi.2.1,
          DifferentialGeometry.Geometry.Neck.MetricComparisonOn.congr_reference Ci (fun t ht => hgB (hsubB ht))⟩
      · have huc : u < c := lt_of_not_ge hcu
        have hcv : c < v := lt_of_not_ge hvs
        let a' := max a u
        let s' := min s v
        have hac' : a' < c := max_lt hac huc
        have hcs' : c < s' := lt_min hcs hcv
        have hus' : u ≤ s' := huc.le.trans hcs'.le
        have ha'v : a' ≤ v := hac'.le.trans hcv.le
        have hleft : Icc u s' ⊆ Icc l s := fun t ht =>
          ⟨(hsub (left_mem_Icc.mpr huv)).1.trans ht.1, ht.2.trans (min_le_left _ _)⟩
        have hright : Icc a' v ⊆ Icc a 0 := fun t ht =>
          ⟨(le_max_left _ _).trans ht.1, ht.2.trans (hsub (right_mem_Icc.mpr huv)).2⟩
        filter_upwards [hTconv K hK u s' hus' hleft order eta heta,
          hrho.tendsto_atTop.eventually
            (B.convergence K hK a' v ha'v hright order eta heta)] with i hi hj
        obtain ⟨Ci⟩ := hi.2.2
        obtain ⟨Cj⟩ := hj.2.2
        refine ⟨?_, hi.2.1, ?_⟩
        · intro t ht
          by_cases htc : t ≤ c
          · exact hi.1 ⟨ht.1, htc.trans hcs'.le⟩
          · exact hj.1 ⟨hac'.le.trans (lt_of_not_ge htc).le, ht.2⟩
        · exact DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.nonempty_metricComparisonOn_glue (le_max_right a u) hac' hcs'
            (min_le_right s v) Ci Cj (fun t ht =>
              heq ⟨(le_max_left a u).trans ht.1, ht.2.trans (min_le_left s v)⟩)
  obtain ⟨CT, hCT⟩ := hTbound
  obtain ⟨CB, hCB⟩ := B.compact_time_bound a 0 (has.trans hs).le Subset.rfl
  have hbound : ∀ t ∈ Icc l 0, ∀ x : L.space.M,
      Noncollapsing.FlowMetricBall.rmNormSq V t x ≤ max CT CB := by
    intro t ht x
    by_cases htc : t ≤ c
    · change Noncollapsing.FlowMetricBall.rmNormSq (flowOn g) t x ≤ _
      change DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (g t) x 4
        (metricRm04At (g t) x) ≤ _
      rw [hgT ⟨ht.1, htc.trans hcs.le⟩]
      exact (hCT t ⟨ht.1, htc.trans hcs.le⟩ x).trans (le_max_left _ _)
    · change DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (g t) x 4
        (metricRm04At (g t) x) ≤ _
      rw [hgB ⟨(hac.trans (lt_of_not_ge htc)).le, ht.2⟩]
      exact (hCB t ⟨(hac.trans (lt_of_not_ge htc)).le, ht.2⟩ x).trans (le_max_right _ _)
  refine ⟨{ solution := V
            isSolution := hV
            terminal := ?_
            subseq := B.subseq ∘ rho
            strictMono := B.strictMono.comp hrho
            convergence := hconv
            complete := ?_
            nonnegative := ?_
            compact_time_bound := fun u v _huv hsub =>
              ⟨max CT CB, fun t ht x => hbound t (hsub ht) x⟩ }, rfl, hgB, hgT⟩
  · exact (hgB ⟨(has.trans hs).le, le_rfl⟩).trans B.terminal
  · intro t ht
    change MetricComplete { L.space with metric := g t }
    by_cases htc : t ≤ c
    · rw [hgT ⟨ht.1, htc.trans hcs.le⟩]
      exact (hTcomplete t ⟨ht.1, htc.trans hcs.le⟩).complete
    · rw [hgB ⟨(hac.trans (lt_of_not_ge htc)).le, ht.2⟩]
      exact B.complete t ⟨(hac.trans (lt_of_not_ge htc)).le, ht.2⟩
  · intro t ht
    change SecLower (g t) 0 univ
    by_cases htc : t ≤ c
    · rw [hgT ⟨ht.1, htc.trans hcs.le⟩]
      exact hTnonneg t ⟨ht.1, htc.trans hcs.le⟩
    · rw [hgB ⟨(hac.trans (lt_of_not_ge htc)).le, ht.2⟩]
      exact B.nonnegative t ⟨(hac.trans (lt_of_not_ge htc)).le, ht.2⟩

theorem exists_backwardExtension_before_left_endpoint_of_model_curvature_bound
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa)
    (hsigma : 0 < sigma) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
        (a : ℝ) (ha : a < 0)
        (B : BackwardExtension L (Analysis.TimeInterval.RealTimeInterval.closed a 0 ha.le)),
        ∃ b : ℝ, ∃ hb : b < a, ∃ rho : ℕ → ℕ, StrictMono rho ∧
          ∃ E : BackwardExtension L (Analysis.TimeInterval.RealTimeInterval.closed b 0 (hb.trans ha).le),
            E.subseq = B.subseq ∘ rho ∧
            ∀ t ∈ Icc a 0, E.solution.metric t = B.solution.metric t := by
  obtain ⟨epsStar, hepsStar, hflow⟩ :=
    exists_convergent_backward_flow_before_time_of_scalar_le hmod hsigma hPhi
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle X L a ha B
  obtain ⟨C, hC⟩ := B.compact_time_bound a 0 ha.le Subset.rfl
  let A : ℝ := (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt C
  have hscalar : ∀ t ∈ Icc a 0, ∀ x : L.space.M, B.solution.scalar t x ≤ A := by
    intro t ht x
    exact (le_abs_self _).trans ((scalar_abs_le_rm (B.solution.metric t) x).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC t ht x)) (by positivity)))
  obtain ⟨width, hw, hwidth⟩ := hflow eps heps hle A
  let s := a + min (width / 2) (-a / 2)
  have has : a < s := by
    dsimp [s]
    have : 0 < min (width / 2) (-a / 2) := lt_min (by positivity) (by linarith)
    linarith
  have hs : s < 0 := by
    dsimp [s]
    linarith [min_le_right (width / 2) (-a / 2)]
  have hleft : s - width < a := by
    dsimp [s]
    linarith [min_le_left (width / 2) (-a / 2)]
  obtain ⟨rho, hrho, T, hT, _hterminal, hnonneg, hcomplete, hconv,
    ⟨C', _hC', hbound⟩, hoverlap⟩ :=
      hwidth X L _ B s ⟨has.le, hs.le⟩ (hscalar s ⟨has.le, hs.le⟩)
  obtain ⟨E, hsubseq, hagree, _hTmetric⟩ := backwardExtension_of_overlapping_flow
    hleft has hs B rho hrho T hT hnonneg hcomplete hconv ⟨C', hbound⟩
    (fun t ht => hoverlap t ⟨hleft.le.trans ht.1, ht.2⟩ ⟨ht.1, ht.2.trans hs.le⟩)
  exact ⟨s - width, hleft, rho, hrho, E, hsubseq, hagree⟩

theorem exists_backwardExtension_before_limit_of_scalar_le
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa)
    (hsigma : 0 < sigma) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ A : ℝ, ∃ width : ℝ, 0 < width ∧
        ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
          (a : ℕ → ℝ) (ha : ∀ n, a n < 0)
          (B : ∀ n, BackwardExtension L (Analysis.TimeInterval.RealTimeInterval.closed (a n) 0 (ha n).le))
          (s : ℕ → ℝ) (aStar : ℝ) (hleft : ∀ n, aStar < a n),
          (∀ n, s n ∈ Ioo (a n) 0) → Tendsto s atTop (𝓝 aStar) →
          (∀ n x, (B n).solution.scalar (s n) x ≤ A) →
          ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
            ∃ b : ℝ, ∃ hb : b < aStar, b ≤ aStar - width / 2 ∧
              ∃ rho : ℕ → ℕ, StrictMono rho ∧
                ∃ E : BackwardExtension L (Analysis.TimeInterval.RealTimeInterval.closed b 0
                  (hb.trans ((hleft n).trans (ha n))).le),
                  E.subseq = (B n).subseq ∘ rho ∧
                  ∀ t ∈ Icc (a n) 0,
                    E.solution.metric t = (B n).solution.metric t := by
  obtain ⟨epsStar, hepsStar, hflow⟩ :=
    exists_convergent_backward_flow_before_time_of_scalar_le hmod hsigma hPhi
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle A
  obtain ⟨width, hw, hwidth⟩ := hflow eps heps hle A
  refine ⟨width, hw, ?_⟩
  intro X L a ha B s aStar hleft hs hlimit hscalar N
  have hnear : ∀ᶠ n in atTop, s n < aStar + width / 2 :=
    hlimit.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨n, hN, hn⟩ := ((eventually_ge_atTop N).and hnear).exists
  let b := s n - width
  have hb : b < aStar := by dsimp [b]; linarith
  have hbwidth : b ≤ aStar - width / 2 := by dsimp [b]; linarith
  have hba : b < a n := hb.trans (hleft n)
  obtain ⟨rho, hrho, T, hT, _hterminal, hnonneg, hcomplete, hconv,
      ⟨C, _hC, hbound⟩, hoverlap⟩ :=
    hwidth X L _ (B n) (s n) ⟨(hs n).1.le, (hs n).2.le⟩ (hscalar n)
  obtain ⟨E, hsubseq, hagree, _hearlier⟩ := backwardExtension_of_overlapping_flow
    hba (hs n).1 (hs n).2 (B n) rho hrho T hT hnonneg hcomplete hconv ⟨C, hbound⟩
    (fun t ht => hoverlap t ⟨hba.le.trans ht.1, ht.2⟩ ⟨ht.1, ht.2.trans (hs n).2.le⟩)
  exact ⟨n, hN, b, hb, hbwidth, rho, hrho, E, hsubseq, hagree⟩

theorem exists_backwardExtension_before_left_endpoint_of_uniform_scalar_bound
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa)
    (hsigma : 0 < sigma) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
        ∀ A : ℝ, ∃ width : ℝ, 0 < width ∧
          ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
            (a : ℝ) (ha : a < 0)
            (B : BackwardExtension L (Analysis.TimeInterval.RealTimeInterval.closed a 0 ha.le)),
            (∀ t ∈ Icc a 0, ∀ x : L.space.M, B.solution.scalar t x ≤ A) →
            ∃ b : ℝ, ∃ hb : b < a, b ≤ a - width / 2 ∧
              ∃ rho : ℕ → ℕ, StrictMono rho ∧
                ∃ E : BackwardExtension L
                    (Analysis.TimeInterval.RealTimeInterval.closed b 0 (hb.trans ha).le),
                  E.subseq = B.subseq ∘ rho ∧
                  ∀ t ∈ Icc a 0,
                    E.solution.metric t = B.solution.metric t := by
  obtain ⟨epsStar, hepsStar, hflow⟩ :=
    exists_convergent_backward_flow_before_time_of_scalar_le hmod hsigma hPhi
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle A
  obtain ⟨width, hw, hwidth⟩ := hflow eps heps hle A
  refine ⟨width, hw, ?_⟩
  intro X L a ha B hscalar
  let s := a + min (width / 2) (-a / 2)
  have has : a < s := by
    dsimp [s]
    have hmin : 0 < min (width / 2) (-a / 2) :=
      lt_min (by positivity) (by linarith)
    linarith
  have hs : s < 0 := by
    dsimp [s]
    linarith [min_le_right (width / 2) (-a / 2)]
  have hleft : s - width < a := by
    dsimp [s]
    linarith [min_le_left (width / 2) (-a / 2)]
  have hdecrease : s - width ≤ a - width / 2 := by
    dsimp [s]
    linarith [min_le_left (width / 2) (-a / 2)]
  obtain ⟨rho, hrho, T, hT, _hterminal, hnonneg, hcomplete, hconv,
      ⟨C, _hC, hbound⟩, hoverlap⟩ :=
    hwidth X L _ B s ⟨has.le, hs.le⟩ (hscalar s ⟨has.le, hs.le⟩)
  obtain ⟨E, hsubseq, hagree, _hTmetric⟩ := backwardExtension_of_overlapping_flow
    hleft has hs B rho hrho T hT hnonneg hcomplete hconv ⟨C, hbound⟩
    (fun t ht => hoverlap t ⟨hleft.le.trans ht.1, ht.2⟩
      ⟨ht.1, ht.2.trans hs.le⟩)
  exact ⟨s - width, hleft, hdecrease, rho, hrho, E, hsubseq, hagree⟩

theorem exists_backwardExtension_before_time_of_uniform_scalar_bound
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa)
    (hsigma : 0 < sigma) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
        ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
          (a₀ : ℝ) (ha₀ : a₀ < 0)
          (B₀ : BackwardExtension L (Analysis.TimeInterval.RealTimeInterval.closed a₀ 0 ha₀.le)) (T A : ℝ),
          (∀ (a : ℝ) (ha : a < 0)
            (B : BackwardExtension L (Analysis.TimeInterval.RealTimeInterval.closed a 0 ha.le)),
            T ≤ a → a ≤ a₀ →
            (∃ q : ℕ → ℕ, StrictMono q ∧ B.subseq = B₀.subseq ∘ q) →
            (∀ t ∈ Icc a₀ 0, B.solution.metric t = B₀.solution.metric t) →
            ∀ t ∈ Icc a 0, ∀ x : L.space.M, B.solution.scalar t x ≤ A) →
          ∃ b : ℝ, ∃ hb : b < 0, b < T ∧ b ≤ a₀ ∧
            ∃ q : ℕ → ℕ, StrictMono q ∧
              ∃ E : BackwardExtension L (Analysis.TimeInterval.RealTimeInterval.closed b 0 hb.le),
                E.subseq = B₀.subseq ∘ q ∧
                ∀ t ∈ Icc a₀ 0,
                  E.solution.metric t = B₀.solution.metric t := by
  obtain ⟨epsStar, hepsStar, hstep⟩ :=
    exists_backwardExtension_before_left_endpoint_of_uniform_scalar_bound hmod hsigma hPhi
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle X L a₀ ha₀ B₀ T A hscalar
  classical
  obtain ⟨width, hw, hstep⟩ := hstep eps heps hle A
  let State := (a : {a : ℝ // a < 0}) ×
    BackwardExtension L (Analysis.TimeInterval.RealTimeInterval.closed a.1 0 a.2.le)
  let Good : State → Prop := fun d => d.1.1 ≤ a₀ ∧
    ∃ q : ℕ → ℕ, StrictMono q ∧ d.2.subseq = B₀.subseq ∘ q ∧
      ∀ t ∈ Icc a₀ 0, d.2.solution.metric t = B₀.solution.metric t
  by_contra hnot
  have hlower (d : State) (hd : Good d) : T ≤ d.1.1 := by
    by_contra hn
    obtain ⟨hda, q, hq, hsubseq, hagree⟩ := hd
    exact hnot ⟨d.1.1, d.1.2, lt_of_not_ge hn, hda, q, hq, d.2, hsubseq, hagree⟩
  have hiter : ∀ n : ℕ, ∃ d : State, Good d ∧
      d.1.1 ≤ a₀ - (n : ℝ) * (width / 2) := by
    intro n
    induction n with
    | zero =>
        refine ⟨⟨⟨a₀, ha₀⟩, B₀⟩, ?_, ?_⟩
        · exact ⟨le_rfl, id, strictMono_id, rfl, fun _ _ => rfl⟩
        · simp
    | succ n ih =>
        obtain ⟨d, hd, hdn⟩ := ih
        have hlow := hlower d hd
        obtain ⟨hda, q, hq, hsubseq, hagree⟩ := hd
        obtain ⟨b, hb, hdec, rho, hrho, E, hEsubseq, hEagree⟩ :=
          hstep X L d.1.1 d.1.2 d.2
            (hscalar d.1.1 d.1.2 d.2 hlow hda ⟨q, hq, hsubseq⟩ hagree)
        refine ⟨⟨⟨b, hb.trans d.1.2⟩, E⟩, ?_, ?_⟩
        · refine ⟨hb.le.trans hda, q ∘ rho, hq.comp hrho, ?_, ?_⟩
          · rw [hEsubseq, hsubseq]
            rfl
          · intro t ht
            exact (hEagree t ⟨hda.trans ht.1, ht.2⟩).trans (hagree t ht)
        · change b ≤ a₀ - ((n + 1 : ℕ) : ℝ) * (width / 2)
          push_cast
          linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((a₀ - T) / (width / 2))
  have hn' : a₀ - T < (n : ℝ) * (width / 2) :=
    (div_lt_iff₀ (half_pos hw)).mp hn
  obtain ⟨d, hd, hdn⟩ := hiter n
  have hlow := hlower d hd
  linarith

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_cofinal_backwardExtensions_of_scalar_bounds
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa)
    (hsigma : 0 < sigma) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
        ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
          (a₀ : ℝ) (ha₀ : a₀ < 0)
          (B₀ : BackwardExtension L (Analysis.TimeInterval.RealTimeInterval.closed a₀ 0 ha₀.le)),
          (∀ T : ℝ, ∃ A : ℝ,
            ∀ (a : ℝ) (ha : a < 0)
              (B : BackwardExtension L (Analysis.TimeInterval.RealTimeInterval.closed a 0 ha.le)),
              T ≤ a → a ≤ a₀ →
              (∃ q : ℕ → ℕ, StrictMono q ∧ B.subseq = B₀.subseq ∘ q) →
              (∀ t ∈ Icc a₀ 0, B.solution.metric t = B₀.solution.metric t) →
              ∀ t ∈ Icc a 0, ∀ x : L.space.M, B.solution.scalar t x ≤ A) →
          ∃ a : ℕ → ℝ, ∃ ha : ∀ n, a n < 0,
            ∃ B : ∀ n, BackwardExtension L (Analysis.TimeInterval.RealTimeInterval.closed (a n) 0 (ha n).le),
              a 0 = a₀ ∧ StrictAnti a ∧ Tendsto a atTop atBot ∧
              (B 0).subseq = B₀.subseq ∧
              (∀ n t, t ∈ Icc a₀ 0 →
                (B n).solution.metric t = B₀.solution.metric t) ∧
              ∃ rho : ℕ → ℕ → ℕ, (∀ n, StrictMono (rho n)) ∧
                (∀ n, (B (n + 1)).subseq = (B n).subseq ∘ rho n) ∧
                (∀ n t, t ∈ Icc (a n) 0 →
                  (B (n + 1)).solution.metric t = (B n).solution.metric t) ∧
                (∀ n m t, t ∈ Icc (a n) 0 → t ∈ Icc (a m) 0 →
                  (B n).solution.metric t = (B m).solution.metric t) ∧
                ∃ q : ℕ → ℕ → ℕ, (∀ n, StrictMono (q n)) ∧
                  (∀ n, (B n).subseq = B₀.subseq ∘ q n) ∧
                  ∀ n, range (q (n + 1)) ⊆ range (q n) := by
  obtain ⟨epsStar, hepsStar, hreach⟩ :=
    exists_backwardExtension_before_time_of_uniform_scalar_bound hmod hsigma hPhi
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle X L a₀ ha₀ B₀ hscalar
  classical
  let State := (a : {a : ℝ // a < 0}) ×
    BackwardExtension L (Analysis.TimeInterval.RealTimeInterval.closed a.1 0 a.2.le)
  let Good : State → Prop := fun d => d.1.1 ≤ a₀ ∧
    ∃ q : ℕ → ℕ, StrictMono q ∧ d.2.subseq = B₀.subseq ∘ q ∧
      ∀ t ∈ Icc a₀ 0, d.2.solution.metric t = B₀.solution.metric t
  let d₀ : {d : State // Good d} :=
    ⟨⟨⟨a₀, ha₀⟩, B₀⟩, le_rfl, id, strictMono_id, rfl, fun _ _ => rfl⟩
  have hnext : ∀ n : ℕ, ∀ d : {d : State // Good d},
      ∃ e : {d : State // Good d}, e.1.1.1 < min d.1.1.1 (-((n + 1 : ℕ) : ℝ)) ∧
        ∃ rho : ℕ → ℕ, StrictMono rho ∧ e.1.2.subseq = d.1.2.subseq ∘ rho ∧
          ∀ t ∈ Icc d.1.1.1 0, e.1.2.solution.metric t = d.1.2.solution.metric t := by
    intro n d
    let T := min d.1.1.1 (-((n + 1 : ℕ) : ℝ))
    obtain ⟨A, hA⟩ := hscalar T
    obtain ⟨hda, q, hq, hsubseq, hagree⟩ := d.2
    have hbound : ∀ (a : ℝ) (ha : a < 0)
        (B : BackwardExtension L (Analysis.TimeInterval.RealTimeInterval.closed a 0 ha.le)),
        T ≤ a → a ≤ d.1.1.1 →
        (∃ r : ℕ → ℕ, StrictMono r ∧ B.subseq = d.1.2.subseq ∘ r) →
        (∀ t ∈ Icc d.1.1.1 0, B.solution.metric t = d.1.2.solution.metric t) →
        ∀ t ∈ Icc a 0, ∀ x : L.space.M, B.solution.scalar t x ≤ A := by
      intro a ha B hTa had ⟨r, hr, hBr⟩ hBg
      apply hA a ha B hTa (had.trans hda)
      · refine ⟨q ∘ r, hq.comp hr, ?_⟩
        rw [hBr, hsubseq]
        rfl
      · intro t ht
        exact (hBg t ⟨hda.trans ht.1, ht.2⟩).trans (hagree t ht)
    obtain ⟨b, hb, hbT, hbd, rho, hrho, E, hEsub, hEg⟩ :=
      hreach eps heps hle X L d.1.1.1 d.1.1.2 d.1.2 T A hbound
    have hgood : Good (⟨⟨b, hb⟩, E⟩ : State) := by
      refine ⟨hbd.trans hda, q ∘ rho, hq.comp hrho, ?_, ?_⟩
      · rw [hEsub, hsubseq]
        rfl
      · intro t ht
        exact (hEg t ⟨hda.trans ht.1, ht.2⟩).trans (hagree t ht)
    exact ⟨⟨⟨⟨b, hb⟩, E⟩, hgood⟩, hbT, rho, hrho, hEsub, hEg⟩
  choose next hnext using hnext
  let seq : ℕ → {d : State // Good d} :=
    fun n => Nat.rec d₀ (fun n d => next n d) n
  let a : ℕ → ℝ := fun n => (seq n).1.1.1
  have ha : ∀ n, a n < 0 := fun n => (seq n).1.1.2
  let B : ∀ n, BackwardExtension L (Analysis.TimeInterval.RealTimeInterval.closed (a n) 0 (ha n).le) :=
    fun n => (seq n).1.2
  have hstep : ∀ n, a (n + 1) < min (a n) (-((n + 1 : ℕ) : ℝ)) :=
    fun n => (hnext n (seq n)).1
  have hmaps : ∀ n, ∃ rho : ℕ → ℕ, StrictMono rho ∧
      (B (n + 1)).subseq = (B n).subseq ∘ rho ∧
        ∀ t ∈ Icc (a n) 0,
          (B (n + 1)).solution.metric t = (B n).solution.metric t :=
    fun n => (hnext n (seq n)).2
  choose rho hrho hsubseq hagree using hmaps
  have hanti : StrictAnti a := strictAnti_nat_of_succ_lt (fun n =>
    (hstep n).trans_le (min_le_left _ _))
  have hlimit : Tendsto a atTop atBot := by
    apply tendsto_atBot.2
    intro T
    obtain ⟨N, hN⟩ := exists_nat_gt (-T)
    filter_upwards [eventually_ge_atTop (N + 1)] with n hn
    have hn0 : n ≠ 0 := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hsmall := (hstep k).trans_le (min_le_right _ _)
    have hNk : (N : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast (by omega : N ≤ k + 1)
    linarith
  have hagree_le : ∀ n m, n ≤ m → ∀ t, t ∈ Icc (a n) 0 →
      (B m).solution.metric t = (B n).solution.metric t := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hnm ih =>
        intro t ht
        exact (hagree m t ⟨(hanti.antitone hnm).trans ht.1, ht.2⟩).trans (ih t ht)
  have hcompatible : ∀ n m t, t ∈ Icc (a n) 0 → t ∈ Icc (a m) 0 →
      (B n).solution.metric t = (B m).solution.metric t := by
    intro n m t hn hm
    rcases le_total n m with hnm | hmn
    · exact (hagree_le n m hnm t hn).symm
    · exact hagree_le m n hmn t hm
  let q : ℕ → ℕ → ℕ := fun n => Nat.rec id (fun n q => q ∘ rho n) n
  have hq : ∀ n, StrictMono (q n) := by
    intro n
    induction n with
    | zero => exact strictMono_id
    | succ n ih => exact ih.comp (hrho n)
  have hqsubseq : ∀ n, (B n).subseq = B₀.subseq ∘ q n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [hsubseq n, ih]
        rfl
  have hnest : ∀ n, range (q (n + 1)) ⊆ range (q n) := by
    intro n x hx
    obtain ⟨i, rfl⟩ := hx
    exact ⟨rho n i, rfl⟩
  refine ⟨a, ha, B, rfl, hanti, hlimit, rfl, ?_, rho, hrho, hsubseq, hagree,
    hcompatible, q, hq, hqsubseq, hnest⟩
  intro n t ht
  exact (seq n).2.2.choose_spec.2.2 t ht

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

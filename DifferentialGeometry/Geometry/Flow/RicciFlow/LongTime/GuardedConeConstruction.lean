module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TerminalPuncturedConeExclusion
public import DifferentialGeometry.Analysis.Asymptotics.Thresholds
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false

section

noncomputable section
open Set Filter Manifold Bundle TopologicalSpace
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.Geometry.Metric
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

end DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
      PointedRiemannianManifold.sigmaCompact

local instance opensTopology {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    (U : TopologicalSpace.Opens P.Carrier) : TopologicalSpace ↥U := inferInstance

local instance opensCharted {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    (U : TopologicalSpace.Opens P.Carrier) : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ↥U := inferInstance

local instance opensIsManifold {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    (U : TopologicalSpace.Opens P.Carrier) : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ ↥U := inferInstance

private local instance opensLocallyCompactSpace {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    (U : TopologicalSpace.Opens P.Carrier) : LocallyCompactSpace ↥U :=
  ChartedSpace.locallyCompactSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace U

local instance GuardedConeConstruction.instSigmaCompactSpaceSubtypeCarrierStageMemOpensTerminalRegularOpen {H : ObservedHistory.{u}} {last : Fin (H.eventCount + 1)} {s : ℝ}
    (G : (H.stage last).IncomingSlab (H.time last) s) : SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen.isOpen)

theorem
    exists_eventually_historical_solution_guarded
    (H : ℕ → ObservedHistory.{u}) (last : ∀ i, Fin ((H i).eventCount + 1))
    {s : ℕ → ℝ} (G : ∀ i, ((H i).stage (last i)).IncomingSlab ((H i).time (last i)) (s i))
    (x : ∀ i, (G i).terminalRegularOpen)
    (L : ∀ i, (G i).TerminalLimitMetric)
    (hinit : ∀ i, (G i).flow.metric ((H i).time (last i)) = (H i).initialMetric (last i))
    (q Q : ℕ → ℝ) (hq : ∀ i, 0 < q i) (hqQ : ∀ i, q i ≤ Q i)
    (hQ : ∀ i, 1 ≤ Q i)
    (Rtop : ∀ i, ((H i).stage (last i)).Carrier → ℝ)
    (hRtop : ∀ i (y : (G i).terminalRegularOpen), metricScalarAt (L i).metric y = Rtop i y.val)
    {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel} {phi : ℕ → ℕ}
    (F : Convergence.PointedRiemannianConvergenceMaps
      { obj := fun i =>
          { M := (G i).terminalRegularOpen
            basepoint := x i
            metric := scaleMetric (Q i) (zero_lt_one.trans_le (hQ i)) (L i).metric } } P phi)
    {rho : ℝ} (hrho : 0 < rho)
    (hradial : ∀ z : P.M, riemannianEDistOf P.metric P.basepoint z < ENNReal.ofReal rho)
    (hcompact : ∀ R : ℝ, 0 ≤ R → R < rho →
      IsCompact (riemannianClosedBallOf P.metric P.basepoint R))
    (hupper : ∀ K : Set P.M, IsCompact K → ∀ C : ℝ, 1 < C → ∀ᶠ i in atTop,
      ∀ z ∈ K, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
        (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric).inner
            (F.map i z)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.map i) z v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.map i) z v) ≤ C ^ 2 * P.metric.inner z v v)
    (Phi : ℝ → ℝ) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) {C : ℝ≥0}
    (U : ∀ n, Set ((H n).stage (last n)).Carrier) (c : ℕ → ℝ)
    (hQc : Tendsto (fun i => Q (phi i) * (s (phi i) - c (phi i))) atTop atTop)
    (hU : ∀ n, ∀ y ∈ riemannianBallOf
      (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) rho, y.val ∈ U n)
    (hderiv : ∀ n, ∀ j : Fin (H n).eventCount,
      ∀ (first : Fin ((H n).eventCount + 1)) (hle : first ≤ last n),
      ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last n,
      ∀ z ∈ U n, ∀ A : Surgery.Topology.BackwardPointTrace (H n) first (last n) hle z,
      ∀ t ∈ Ioo ((H n).time j.castSucc) ((H n).time j.succ), c n ≤ t →
      q n < ((H n).event j).incoming.flow.scalar t
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) →
      DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard (Rtop n) (q n) C (s n) t z →
      |derivWithin (fun v => ((H n).event j).incoming.flow.scalar v
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * ((H n).event j).incoming.flow.scalar t
          (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) ^ 2)
    (hfinal : ∀ n, ∀ y ∈ U n,
      ∀ t ∈ Ioo ((H n).time (last n)) (s n), c n ≤ t → q n < (G n).flow.scalar t y →
      DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard (Rtop n) (q n) C (s n) t y →
      |derivWithin (fun v => (G n).flow.scalar v y) (Iic t) t| ≤ C * (G n).flow.scalar t y ^ 2)
    (hpinch : ∀ n, ∀ j : Fin (H n).eventCount, j.succ ≤ last n →
      Perelman.PhiAlmostNonnegative ((H n).event j).incoming.flow
        (Ico ((H n).time j.castSucc) ((H n).time j.succ) ∩ Ici (c n)) Phi)
    (hpinchFinal : ∀ n, Perelman.PhiAlmostNonnegative (G n).flow
      (Ico ((H n).time (last n)) (s n) ∩ Ici (c n)) Phi)
    (hbuffer : ∀ R : ℝ, 0 < R → R < rho → ∃ r A θ : ℝ,
      0 < r ∧ R + r < rho ∧ 1 ≤ A ∧ 0 < θ ∧ 6 * C * (A * θ) ≤ 1 ∧ ∀ᶠ i in atTop,
        IsCompact (riemannianClosedBallOf
          (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric)
          (x (phi i)) (R + r)) ∧
        (∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric)
          (x (phi i)) (R + r), metricScalarAt (L (phi i)).metric y ≤ 2 * (A * Q (phi i))) ∧
        ∃ first : Fin ((H (phi i)).eventCount + 1), ∃ hle : first ≤ last (phi i),
          (∀ y ∈ riemannianClosedBallOf
            (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric)
            (x (phi i)) (R + r),
            Nonempty (Surgery.Topology.BackwardPointTrace (H (phi i)) first (last (phi i)) hle y.val)) ∧
          (H (phi i)).time first ≤ s (phi i) - θ / Q (phi i))
    (V : TopologicalSpace.Opens P.M) (hV : IsCompact (closure (V : Set P.M))) :
    ∃ R r A θ : ℝ, ∃ hθ : 0 < θ, ∃ B : ℕ → ℝ,
      0 < R ∧ 0 < r ∧ R + r < rho ∧ 1 ≤ A ∧ 6 * C * (A * θ) ≤ 1 ∧
      (∀ m, 0 ≤ B m) ∧ ∀ᶠ i in atTop,
      ∃ first : Fin ((H (phi i)).eventCount + 1), ∃ hle : first ≤ last (phi i),
      ∃ (Ψ : V → (H (phi i)).backwardSurvivorIncomingFootprint first (last (phi i)) hle
        (G (phi i)) (riemannianClosedBallOf
          (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric) (x (phi
              i)) (R + r)))
        (hΨ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ψ)
        (hFv : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun z : V => F.map i z.val))
        (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          ((H (phi i)).backwardSurvivorIncomingFootprint first (last (phi i)) hle
            (G (phi i)) (riemannianClosedBallOf
              (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric) (x
                  (phi i)) (R + r))))
        (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := V)),
        (V : Set P.M) ⊆ F.source i ∧
        IsCompact (riemannianClosedBallOf
          (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric)
          (x (phi i)) (R + r)) ∧
        (∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric)
          (x (phi i)) (R + r), metricScalarAt (L (phi i)).metric y ≤ 2 * (A * Q (phi i))) ∧
        (∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric) (x (phi
              i)) (R + r),
          Nonempty (Surgery.Topology.BackwardPointTrace (H (phi i)) first (last (phi i)) hle y.val)) ∧
        (H (phi i)).time first ≤ s (phi i) - θ / Q (phi i) ∧
        Function.Injective Ψ ∧
        (H (phi i)).backwardSurvivorIncomingFootprintMap first (last (phi i)) hle
          (G (phi i)) (riemannianClosedBallOf
            (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric) (x
                (phi i)) (R + r)) ∘ Ψ =
              (fun z : V => F.map i z.val) ∧
        IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ.le)) ∧
        S.metric 0 = localPullMetric
          (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric)
          (fun z : V => F.map i z.val) hFv ∧
        (∀ t, S.metric t = localPullMetric
          (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (gflow (s (phi i) + t / Q
              (phi i)))) Ψ hΨ) ∧
        (∀ (j : Fin (H (phi i)).eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last (phi i)),
          ∀ t ∈ Icc ((H (phi i)).time j.castSucc) ((H (phi i)).time j.succ),
            gflow t = (((H (phi i)).backwardSurvivorSlabMetric first (last (phi i)) hle j hf hl
                t).restrictOpen ((H (phi i)).backwardSurvivorIncomingDomain first (last (phi i)) hle
                (G (phi i)))).restrictOpen
                  ((H (phi i)).backwardSurvivorIncomingFootprint first (last (phi i)) hle
                    (G (phi i)) (riemannianClosedBallOf
                      (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi
                          i)).metric) (x (phi i)) (R + r)))) ∧
        (∀ t ∈ Icc ((H (phi i)).time (last (phi i))) (s (phi i)),
          gflow t = ((H (phi i)).backwardSurvivorIncomingMetric first (last (phi i)) hle
            (G (phi i)) (L (phi i)) t).restrictOpen
              ((H (phi i)).backwardSurvivorIncomingFootprint first (last (phi i)) hle
                (G (phi i)) (riemannianClosedBallOf
                  (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric)
                      (x (phi i)) (R + r)))) ∧
        gflow (s (phi i)) = localPullMetric (L (phi i)).metric
          ((H (phi i)).backwardSurvivorIncomingFootprintMap first (last (phi i)) hle
            (G (phi i)) (riemannianClosedBallOf
              (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric) (x
                  (phi i)) (R + r)))
          ((H (phi i)).backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first (last (phi
              i)) hle
            (G (phi i)) (riemannianClosedBallOf
              (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric) (x
                  (phi i)) (R + r))) ∧
        ∀ m : ℕ, ∀ t ∈ Icc (-(θ / 2)) 0, ∀ z : V,
          CurvatureOperator.Derivatives.curvDerivNorm m (S.metric t) z ≤ B m := by
  obtain ⟨R, hR, hRrho, hmaps⟩ :=
    F.exists_eventually_image_compact_subset_inner_ball hrho hradial hcompact hupper hV
  obtain ⟨r, A, θ, hr, hRr, hA, hθ, htime, hbuffer⟩ := hbuffer R hR hRrho
  let b := 4 * Real.sqrt 3 * A * (1 + Phi 4 + Phi 0)
  let B : ℕ → ℝ := fun m => shiLocalUniformBound 3 m (b * (θ / 4))
    (((r / 2) / (4 * Real.exp (9 * b * θ))) * Real.sqrt b /
      (4 * Real.exp (9 * b * (θ / 4)))) * b / Real.sqrt (θ / 4) ^ m
  have hb : 0 < b := by dsimp only [b]; positivity [hPhi.pos 4, hPhi.pos 0]
  refine ⟨R, r, A, θ, hθ, B, hR, hr, hRr, hA, htime, fun m => ?_, ?_⟩
  · exact div_nonneg (mul_nonneg (shiLocalUniformBound_nonneg _ _ _ _) hb.le) (by positivity)
  filter_upwards [hmaps, hbuffer, hQc.eventually_ge_atTop θ] with i hi hbi hθi
  obtain ⟨hK, hscalar, first, hle, htrace, hstart⟩ := hbi
  have hQp : 0 < Q (phi i) := zero_lt_one.trans_le (hQ (phi i))
  have hwi : c (phi i) ≤ s (phi i) - θ / Q (phi i) := by
    have h1 : θ / Q (phi i) ≤ s (phi i) - c (phi i) :=
      (div_le_iff₀ hQp).mpr (by simpa only [mul_comm] using hθi)
    linarith only [h1]
  have hIci : Ici (s (phi i) - θ / Q (phi i)) ⊆ Ici (c (phi i)) := Ici_subset_Ici.mpr hwi
  let K := riemannianClosedBallOf
    (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric)
    (x (phi i)) (R + r)
  have hKU : ∀ y ∈ K, y.val ∈ U (phi i) := fun y hy =>
    hU (phi i) y (DifferentialGeometry.riemannianClosedBallOf_subset_riemannianBallOf_of_lt _ _ hRr hrho hy)
  let Fv : V → (G (phi i)).terminalRegularOpen := fun z => F.map i z.val
  have hFv : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Fv := by
    apply DifferentialGeometry.isLocalDiffeomorph_restrict_open V
    intro z
    exact (F.partialDiffeomorph i).isLocalDiffeomorphAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (hi.1 (subset_closure z.property))
  have hinjF : Function.Injective Fv := by
    intro z w heq
    apply Subtype.ext
    exact (F.partialDiffeomorph i).toPartialEquiv.injOn
      (hi.1 (subset_closure z.property)) (hi.1 (subset_closure w.property)) heq
  have hnear (z : V) : riemannianEDistOf
      (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric)
      (x (phi i)) (Fv z) < ENNReal.ofReal R := hi.2 ⟨z.val, subset_closure z.property, rfl⟩
  have himage (z : V) : Fv z ∈ interior K := by
    apply Geometry.Metric.riemannianBallOf_subset_interior_riemannianClosedBallOf _ _ _
    exact (hnear z).trans_le (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hr.le))
  obtain ⟨Ψ, hΨ, gflow, S, hPsi, hmap, hS, hzero, hmetric, hslabs, hlast, hterminal⟩ :=
    (H (phi i)).exists_historical_localPullback_solution_from_incoming_slab first (last (phi i)) hle
      (G (phi i)) (L (phi i)) (hinit (phi i)) K htrace Fv hFv himage
      (zero_lt_one.trans_le (hQ (phi i))) hθ.le hstart
  have hinj : Function.Injective Ψ := by
    rw [hPsi]
    exact (H (phi i)).backwardSurvivorIncomingFootprintLift_injective first (last (phi i)) hle
      (G (phi i)) K htrace Fv himage hinjF
  refine ⟨first, hle, Ψ, hΨ, hFv, gflow, S, (fun z hz => hi.1 (subset_closure hz)), hK, hscalar,
      htrace, hstart, hinj, hmap, hS, hzero,
    hmetric, hslabs, hlast, hterminal, ?_⟩
  intro m t ht z
  obtain ⟨hcompactZ, hballZ⟩ :=
    Geometry.Metric.isCompact_riemannianClosedBallOf_and_subset_interior_scaledClosedBall_of_mem_scaledBall (L (phi i)).metric
    (zero_lt_one.trans_le (hQ (phi i))) hR hr hK (hnear z)
  have hpoint : (H (phi i)).backwardSurvivorIncomingFootprintMap first (last (phi i)) hle
      (G (phi i)) K (Ψ z) = Fv z := congrFun hmap z
  have hqAQ : q (phi i) ≤ A * Q (phi i) :=
    (hqQ (phi i)).trans (le_mul_of_one_le_left hQp.le hA)
  have hAQp : 0 < A * Q (phi i) := mul_pos (zero_lt_one.trans_le hA) hQp
  have hMc : (C : ℝ) * (2 * (A * Q (phi i))) * (θ / Q (phi i)) ≤ 1 / 2 := by
    have h1 : (C : ℝ) * (2 * (A * Q (phi i))) * (θ / Q (phi i)) =
        2 * ((C : ℝ) * (A * θ)) * (Q (phi i) / Q (phi i)) := by ring
    rw [h1, div_self hQp.ne', mul_one]
    nlinarith only [htime]
  have hqM : q (phi i) ≤ 2 * (A * Q (phi i)) :=
    hqAQ.trans (le_mul_of_one_le_left hAQp.le (by norm_num : (1 : ℝ) ≤ 2))
  let U' : Set ((H (phi i)).stage (last (phi i))).Carrier :=
    {z | z ∈ U (phi i) ∧ Rtop (phi i) z ≤ 2 * (A * Q (phi i))}
  have hgd : ∀ z ∈ U', ∀ t, t ≤ s (phi i) → s (phi i) - θ / Q (phi i) ≤ t →
      DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBackwardTimeGuard (Rtop (phi i)) (q (phi i)) C (s (phi i)) t z :=
    fun z hz t hts hst => DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.scalarBackwardTimeGuard_of_scalar_ceiling C.coe_nonneg hz.2 hqM hts hst hMc
  have hjs : ∀ j : Fin (H (phi i)).eventCount, j.succ ≤ last (phi i) →
      (H (phi i)).time j.succ ≤ s (phi i) :=
    fun j hl => ((H (phi i)).time_strictMono.monotone hl).trans (G (phi i)).lt.le
  have hKU' : ∀ y ∈ K, y.val ∈ U' := by
    intro y hy
    refine ⟨hKU y hy, ?_⟩
    rw [← hRtop (phi i) y]
    exact hscalar y hy
  have h := (H (phi i)).curvDerivNorm_historical_localPullback_le_of_backwardPointTrace_window
    first (last (phi i)) hle (G (phi i)) (L (phi i)) (hinit (phi i)) K gflow hslabs hlast Ψ hΨ S
    (C := C)
    hr (hq (phi i)) hqAQ (hQ (phi i)) hA hθ (fun t _ => hmetric t) z
    (by simpa only [hpoint] using hcompactZ) (by simpa only [hpoint] using hballZ) hPhi
    U' hKU'
    (fun j hf hl z hz Bt t ht hct hqt => hderiv (phi i) j first hle hf hl z hz.1 Bt t ht
      (hwi.trans hct) hqt (hgd z hz t (ht.2.le.trans (hjs j hl)) hct))
    (fun y hy t ht hct hqt => hfinal (phi i) y.val (hKU y hy) t ht (hwi.trans hct) hqt
      (hgd y.val (hKU' y hy) t ht.2.le hct))
    (fun j _ hl => Surgery.Topology.RetainedCoreHistory.phiAlmostNonnegative_mono (hpinch (phi i) j hl)
      (inter_subset_inter_right _ hIci))
    (Surgery.Topology.RetainedCoreHistory.phiAlmostNonnegative_mono (hpinchFinal (phi i))
      (inter_subset_inter_right _ hIci)) hscalar htrace hstart
    (by nlinarith only [htime])
  exact h m t ht

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end
end

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood


universe u v

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

local instance opensTopology {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    (U : TopologicalSpace.Opens P.Carrier) : TopologicalSpace ↥U := inferInstance

local instance opensCharted {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    (U : TopologicalSpace.Opens P.Carrier) : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ↥U := inferInstance

local instance opensIsManifold {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    (U : TopologicalSpace.Opens P.Carrier) : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ ↥U := inferInstance

private local instance opensLocallyCompactSpace {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    (U : TopologicalSpace.Opens P.Carrier) : LocallyCompactSpace ↥U :=
  ChartedSpace.locallyCompactSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace U

private local instance pointedOpensTopology {L : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel}
    (U : TopologicalSpace.Opens L.M) : TopologicalSpace ↥U := inferInstance

private local instance pointedOpensCharted {L : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel}
    (U : TopologicalSpace.Opens L.M) : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ↥U := inferInstance

private local instance pointedOpensManifold {L : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel}
    (U : TopologicalSpace.Opens L.M) : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ ↥U := inferInstance

theorem
    _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.exists_normalized_terminal_pointed_convergence_guarded
    (Phi : ℝ → ℝ) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) {C : ℝ≥0}
    (H : ℕ → RicciFlow.Surgery.Topology.RetainedCoreHistory.{u})
    (s : ℕ → ℝ)
    (G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (hinit : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    (hs : ∀ n, (H n).horizon < s n)
    (x : ∀ n, (G n).terminalRegularOpen) (q Q : ℕ → ℝ)
    (Rtop : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).Carrier → ℝ)
    (hRtop : ∀ n (y : (G n).terminalRegularOpen), metricScalarAt (L n).metric y = Rtop n y.val)
    (hscale : ∀ n, Q n = metricScalarAt (L n).metric (x n))
    (hq : ∀ n, 0 < q n) (hqQ : ∀ n, q n ≤ Q n) (hQ : ∀ n, 1 ≤ Q n)
    (U : ∀ n, Set ((H n).stage (Fin.last (H n).eventCount)).Carrier) (c : ℕ → ℝ)
    (hQc : Tendsto (fun n => Q n * (s n - c n)) atTop atTop)
    (hderiv : ∀ n, ∀ j : Fin (H n).eventCount,
      ∀ (first : Fin ((H n).eventCount + 1)) (hf : first ≤ j.castSucc),
      ∀ z ∈ U n, ∀ A : RicciFlow.Surgery.Topology.BackwardPointTrace (H n).toHistory first (Fin.last (H n).eventCount)
        (Fin.le_last first) z,
      ∀ t ∈ Ioo ((H n).time j.castSucc) ((H n).time j.succ), c n ≤ t →
      q n < ((H n).toHistory.event j).incoming.flow.scalar t
        (A.point j.castSucc hf (Fin.le_last _)) →
      ScalarBackwardTimeGuard (Rtop n) (q n) C (s n) t z →
      |derivWithin (fun v => ((H n).toHistory.event j).incoming.flow.scalar v
        (A.point j.castSucc hf (Fin.le_last _))) (Iic t) t| ≤
        C * ((H n).toHistory.event j).incoming.flow.scalar t
          (A.point j.castSucc hf (Fin.le_last _)) ^ 2)
    (hfinal : ∀ n, ∀ y ∈ U n,
      ∀ t ∈ Ioo ((H n).time (Fin.last (H n).eventCount)) (s n), c n ≤ t →
      q n < (G n).flow.scalar t y → ScalarBackwardTimeGuard (Rtop n) (q n) C (s n) t y →
      |derivWithin (fun v => (G n).flow.scalar v y) (Iic t) t| ≤ C * (G n).flow.scalar t y ^ 2)
    (hpinch : ∀ n, ∀ j : Fin (H n).eventCount,
      RicciFlow.Perelman.PhiAlmostNonnegative ((H n).toHistory.event j).incoming.flow
        (Ico ((H n).time j.castSucc) ((H n).time j.succ) ∩ Ici (c n)) Phi)
    (hpinchFinal : ∀ n, RicciFlow.Perelman.PhiAlmostNonnegative (G n).flow
      (Ico ((H n).time (Fin.last (H n).eventCount)) (s n) ∩ Ici (c n)) Phi)
    {rho : ℝ} (hrho : 0 < rho)
    (hU : ∀ n, ∀ y ∈ riemannianBallOf
      (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) rho, y.val ∈ U n)
    (hbuffer : ∀ R : ℝ, 0 < R → R < rho → ∃ r A θ : ℝ,
      0 < r ∧ R + r < rho ∧ 1 ≤ A ∧ 0 < θ ∧ 6 * C * (A * θ) ≤ 1 ∧
      ∀ᶠ n in atTop,
        IsCompact (riemannianClosedBallOf
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r)) ∧
        (∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r),
          metricScalarAt (L n).metric y ≤ 2 * (A * Q n)) ∧
        ∃ first : Fin ((H n).eventCount + 1),
          (∀ y ∈ riemannianClosedBallOf
            (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r),
            Nonempty (RicciFlow.Surgery.Topology.BackwardPointTrace (H n).toHistory first (Fin.last (H n).eventCount)
              (Fin.le_last first) y.val)) ∧
          (H n).time first ≤ s n - θ / Q n)
    {κ σ₀ : ℝ} (σ : ℕ → ℝ) (hκ : 0 < κ) (hσ₀ : 0 < σ₀)
    (hσQ : ∀ n, σ₀ ≤ σ n * Real.sqrt (Q n))
    (htested : ∀ n (t : ℝ) (ht : (H n).horizon < t) (hts : t < s n), c n ≤ t →
      let A := (H n).extendHorizon t ht.le
        ((G n).closedPrefix t ((H n).time_le_horizon.trans_lt ht) hts) (hinit n)
      let time : Icc (0 : ℝ) A.horizon := ⟨t, (H n).horizon_nonneg.trans ht.le, le_rfl⟩
      ∀ z ∈ U n, ScalarBackwardTimeGuard (Rtop n) (q n) C (s n) t z →
      ∀ (y : (A.toHistory.stageAt time).Carrier), HEq y z →
      ∀ (b : ℝ), 0 < b → b ≤ σ n →
        A.toHistory.isParabolicallyRmControlledBall time y b →
          ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (A.toHistory.stageAt time).Carrier
              (A.toHistory.stageMetric (A.toHistory.activeStage time) time)
              (riemannianBallOf (A.toHistory.stageMetric (A.toHistory.activeStage time) time)
                y b)) :
    let X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
      { obj := fun n =>
          { M := (G n).terminalRegularOpen
            basepoint := x n
            metric := scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric } }
    ∃ (f : ℕ → ℕ), StrictMono f ∧
      ∃ (r : ℕ → ℝ), (∀ n, 0 < r n ∧ r n < rho) ∧ Tendsto r atTop (𝓝 rho) ∧
      ∃ (P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        (F : Convergence.PointedRiemannianConvergenceMaps X.connectedComponent P f),
        let U := fun i => connectedComponentOpen (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (X.obj i).basepoint
        let hp := fun i => (mem_connectedComponent : (X.obj i).basepoint ∈ U i)
        let F' := F.liftTargetOpen U hp
        ∃ M : Convergence.MetricConvergenceData F',
        metricScalarAt P.metric P.basepoint = 1 ∧
        (∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData F' n) ∧
        (∀ z : P.M, riemannianEDistOf P.metric P.basepoint z < ENNReal.ofReal rho) ∧
        (∀ R : ℝ, 0 ≤ R → R < rho →
          IsCompact (riemannianClosedBallOf P.metric P.basepoint R)) ∧
        (∀ n, riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint (r n) ⊆
          F'.target n) ∧
        ∀ eps : ℝ, 0 < eps → ∀ᶠ n in atTop, ∀ z ∈ F'.source n, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
          (1 - eps) * P.metric.inner z v v ≤
            (X.obj (f n)).metric.inner (F'.map n z)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) z v)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) z v) ∧
          (X.obj (f n)).metric.inner (F'.map n z)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) z v)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) z v) ≤
            (1 + eps) * P.metric.inner z v v := by
  have hvol :=
    guardedConeLeaf
    Phi hPhi H s G L hinit hs x q Q Rtop hRtop hq hqQ hQ U c (DifferentialGeometry.Analysis.exists_pos_eventually_le_of_tendsto_atTop hQc) hderiv
      hfinal hpinch hpinchFinal
      hU hbuffer σ hκ hσ₀ hσQ htested
  obtain ⟨f, hf, r, hr, hrlim, P, F, M, hM, hradial, hcompactP, hcapture, hbounds⟩ :=
    RicciFlow.EventData.ObservedHistory.terminalTraceCompactness
      Phi hPhi (fun n => (H n).toHistory) (fun n => Fin.last (H n).eventCount) s G L hinit
      x q Q Rtop hRtop hq hqQ hQ U c (DifferentialGeometry.Analysis.exists_pos_eventually_le_of_tendsto_atTop hQc) (fun n j first _ hf _ => hderiv n
          j first hf) hfinal
      (fun n j _ => hpinch n j) hpinchFinal hrho hU (by
        intro R hR hRrho
        obtain ⟨r, A, θ, hr, hrrho, hA, hθ, hbudget, hb⟩ := hbuffer R hR hRrho
        refine ⟨r, A, θ, hr, hrrho, hA, hθ, hbudget, ?_⟩
        filter_upwards [hb] with n hn
        obtain ⟨first, htrace, hstart⟩ := hn.2.2
        exact ⟨hn.1, hn.2.1, first, Fin.le_last first, htrace, hstart⟩) hvol
  have hbase : metricScalarAt P.metric P.basepoint = 1 :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.pointedScalar_base_eq_of_metricCG_canonical_domains M hM (by
      intro n
      change metricScalarAt (scaleMetric (Q (f n)) (zero_lt_one.trans_le (hQ (f n)))
        (L (f n)).metric) (x (f n)) = 1
      rw [metricScalarAt_scaleMetric, ← hscale (f n), inv_mul_cancel₀]
      exact ne_of_gt (zero_lt_one.trans_le (hQ (f n))))
  exact ⟨f, hf, r, hr, hrlim, P, F, M, hbase, hM, hradial, hcompactP, hcapture, hbounds⟩

open RicciFlow.EventData.ObservedHistory in
theorem guardedCone3Leaf : RicciFlow.LongTime.GuardedCone3Leaf.{u, v} := by
  intro H s A hinit Ctime q hq U c hderiv hfinal x Q hQ hqQ hQlim hQc hU Phi hPhi hpinch hpinchFinal
    hbuffer hs hscale κ σ₀ σ hκ hσ₀ hσQ htested N _ _ _ _ Hn xN B R hR hBsource hBbase hcapture
    hBconv
  let G := fun n => (A n).restrictIncoming le_rfl (A n).lt le_rfl
  let L := fun n => (A n).endpointTerminalLimitMetric ((H n).stage (Fin.last (H n).eventCount))
  have hconv :=
    RicciFlow.Surgery.Topology.RetainedCoreHistory.exists_normalized_terminal_pointed_convergence_guarded
    Phi hPhi H s G L hinit hs x q Q (fun n => (A n).flow.scalar (s n))
    (fun n y => RicciRestriction.metricScalarAt_restrictOpen _ _ _) hscale hq hqQ hQ U c hQc hderiv hfinal hpinch
        hpinchFinal
    one_pos hU hbuffer σ hκ hσ₀ hσQ htested
  obtain ⟨f₂, hf₂, _, _, _, P₂, F₂, M, hbase₂, hcanonical, hradial, hcompact, _, _⟩ := hconv
  let F := Convergence.PointedRiemannianConvergenceMaps.liftTargetOpen
    (S := { obj := fun n =>
          { M := (G n).terminalRegularOpen
            basepoint := x n
            metric := scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric } })
    (fun i => connectedComponentOpen (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (x i))
    (fun i => (mem_connectedComponent : x i ∈ connectedComponentOpen (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (x i))) F₂
  let V : TopologicalSpace.Opens P₂.M := ⟨riemannianBallOf P₂.metric P₂.basepoint (1 / 2),
    isOpen_lt (Comparison.Distance.continuous_riemannianEDist _ _) continuous_const⟩
  have hp : P₂.basepoint ∈ V := by
    change riemannianEDistOf P₂.metric P₂.basepoint P₂.basepoint < ENNReal.ofReal (1 / 2)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hpath : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_riemannianBallOf P₂.metric P₂.basepoint (by norm_num))
  have hVc : IsCompact (closure (V : Set P₂.M)) := by
    apply (hcompact (1 / 2) (by norm_num) (by norm_num)).of_isClosed_subset isClosed_closure
    refine closure_minimal (fun z (hz : riemannianEDistOf P₂.metric P₂.basepoint z <
      ENNReal.ofReal (1 / 2)) => (le_of_lt hz : riemannianEDistOf P₂.metric P₂.basepoint z ≤
        ENNReal.ofReal (1 / 2))) ?_
    exact isClosed_le (Comparison.Distance.continuous_riemannianEDist _ _) continuous_const
  have hupper : ∀ K : Set P₂.M, IsCompact K → ∀ C : ℝ, 1 < C → ∀ᶠ i in atTop,
      ∀ z ∈ K, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
        (scaleMetric (Q (f₂ i)) (zero_lt_one.trans_le (hQ (f₂ i)))
          (L (f₂ i)).metric).inner (F.map i z)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.map i) z v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.map i) z v) ≤ C ^ 2 * P₂.metric.inner z v v := by
    intro K hK C hC
    have hconv : Convergence.metricSourceConvergesOn F
        (CanonicalMetricCompactness.canonicalSourceData F) K 0 := by
      have heq : M.domain = CanonicalMetricCompactness.canonicalSourceData F := funext hcanonical
      rw [← heq]
      exact M.converges K hK 0
    filter_upwards [Convergence.pointed_metric_eventually_quadratic_bounds hK hconv
      (by nlinarith : 0 < C ^ 2 - 1)] with i hi
    intro z hz v
    simpa only [add_sub_cancel] using (hi.2 z hz v).2
  have hbuffer' : ∀ R : ℝ, 0 < R → R < 1 → ∃ r Amax θ : ℝ,
      0 < r ∧ R + r < 1 ∧ 1 ≤ Amax ∧ 0 < θ ∧ 6 * Ctime * (Amax * θ) ≤ 1 ∧ ∀ᶠ i in atTop,
        IsCompact (riemannianClosedBallOf
          (scaleMetric (Q (f₂ i)) (zero_lt_one.trans_le (hQ (f₂ i))) (L (f₂ i)).metric)
          (x (f₂ i)) (R + r)) ∧
        (∀ z ∈ riemannianClosedBallOf
          (scaleMetric (Q (f₂ i)) (zero_lt_one.trans_le (hQ (f₂ i))) (L (f₂ i)).metric)
          (x (f₂ i)) (R + r), metricScalarAt (L (f₂ i)).metric z ≤ 2 * (Amax * Q (f₂ i))) ∧
        ∃ first : Fin ((H (f₂ i)).eventCount + 1),
          ∃ hle : first ≤ Fin.last (H (f₂ i)).eventCount,
          (∀ z ∈ riemannianClosedBallOf
            (scaleMetric (Q (f₂ i)) (zero_lt_one.trans_le (hQ (f₂ i))) (L (f₂ i)).metric)
            (x (f₂ i)) (R + r),
            Nonempty (RicciFlow.Surgery.Topology.BackwardPointTrace (H (f₂ i)).toHistory first
              (Fin.last (H (f₂ i)).eventCount) hle z.val)) ∧
          (H (f₂ i)).time first ≤ s (f₂ i) - θ / Q (f₂ i) := by
    intro R hR hR1
    obtain ⟨r, Amax, θ, hr, hRr, hA, hθ, hbud, hev⟩ := hbuffer R hR hR1
    refine ⟨r, Amax, θ, hr, hRr, hA, hθ, hbud, ?_⟩
    filter_upwards [hf₂.tendsto_atTop.eventually hev] with i hi
    obtain ⟨first, htr, hst⟩ := hi.2.2
    exact ⟨hi.1, hi.2.1, first, Fin.le_last first, htr, hst⟩
  open RicciFlow.EventData.ObservedHistory in
  obtain ⟨Rr, rr, Amax, θ, hθ, Bd, _, _, _, _, _, hBd, hev⟩ :=
    exists_eventually_historical_solution_guarded
      (fun n => (H n).toHistory) (fun n => Fin.last (H n).eventCount) G x L hinit q Q hq hqQ hQ
      (fun n => (A n).flow.scalar (s n)) (fun n y => RicciRestriction.metricScalarAt_restrictOpen _ _ _) F
      one_pos hradial hcompact hupper Phi hPhi U c (hQc.comp hf₂.tendsto_atTop) hU
      (fun n j first _ hf _ => hderiv n j first hf) hfinal
      (fun n j _ => hpinch n j) hpinchFinal hbuffer' V hVc
  have hwin : ∀ᶠ i in atTop, c (f₂ i) ≤ s (f₂ i) - θ / Q (f₂ i) := by
    filter_upwards [(hQc.comp hf₂.tendsto_atTop).eventually_ge_atTop θ] with i hi
    have hQp : 0 < Q (f₂ i) := zero_lt_one.trans_le (hQ (f₂ i))
    change θ ≤ Q (f₂ i) * (s (f₂ i) - c (f₂ i)) at hi
    have h1 : θ / Q (f₂ i) ≤ s (f₂ i) - c (f₂ i) := (div_le_iff₀ hQp).mpr (by linarith)
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and hwin)
  have hwin' : ∀ j : ℕ, c (f₂ (j + N)) ≤ s (f₂ (j + N)) - θ / Q (f₂ (j + N)) :=
    fun j => (hN (j + N) (Nat.le_add_left N j)).2
  choose first hle Ψ hΨ hFv gflow S hsource _ _ _ hstart _ _ hS hzero hmetric hslabs hlast _
    hcurv using fun j : ℕ => (hN (j + N) (Nat.le_add_left N j)).1
  have hsh : StrictMono (fun j : ℕ => j + N) := fun a b h => Nat.add_lt_add_right h N
  let F₃ := F.compSubseq (fun j => j + N) hsh
  let M₃ := M.compSubseq (fun j => j + N) hsh
  have hcan₃ (j : ℕ) : M₃.domain j = CanonicalMetricCompactness.canonicalSourceData F₃ j := by
    change (M.domain (j + N)).compSubseq _ hsh j = _
    rw [hcanonical (j + N)]
    rfl
  have hterm : ∀ j (z : V) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z),
      ((S j).metric 0).inner z v w =
        (scaleMetric (Q (f₂ (j + N))) (zero_lt_one.trans_le (hQ (f₂ (j + N))))
          (L (f₂ (j + N))).metric).inner (F₃.partialDiffeomorph j z)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F₃.partialDiffeomorph j) z v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F₃.partialDiffeomorph j) z w) := by
    intro j z v w
    refine (congrArg (fun g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V => g.inner z v w)
      (hzero j)).trans ?_
    exact localPullMetric_restrict_inner _ (F.partialDiffeomorph (j + N)) V (hFv j) z v w
  have hcurv' : ∀ K : Set V, IsCompact K → ∀ m : ℕ, ∃ B' : ℝ, 0 ≤ B' ∧ ∀ᶠ j in atTop,
      ∀ t ∈ Icc (-(θ / 2)) 0, ∀ z ∈ K, CurvatureOperator.Derivatives.curvDerivNorm m ((S j).metric t) z ≤ B' :=
    fun _ _ m => ⟨Bd m, hBd m, Eventually.of_forall fun j t ht z _ => hcurv j m t ht z⟩
  have hpa (j : ℕ) : RicciFlow.Perelman.PhiAlmostNonnegative (S j) (Icc (-θ) 0)
      (DifferentialGeometry.Analysis.rescalePinchingFunction (Q (f₂ (j + N))) Phi) :=
    phiAlmostNonnegative_parabolic_backwardSurvivorIncomingFootprint_localPullback_window
      (H (f₂ (j + N))).toHistory (first j) (Fin.last (H (f₂ (j + N))).eventCount)
      (hle j) (G (f₂ (j + N))) (L (f₂ (j + N)))
      (riemannianClosedBallOf (scaleMetric (Q (f₂ (j + N))) (zero_lt_one.trans_le (hQ _))
        (L (f₂ (j + N))).metric) (x (f₂ (j + N))) (Rr + rr))
      (gflow j) (hslabs j) (hlast j) hPhi.contDiff.continuous (hstart j)
      (sub_lt_self _ (div_pos hθ (zero_lt_one.trans_le (hQ (f₂ (j + N))))))
      (fun jj _ _ => RicciFlow.Surgery.Topology.RetainedCoreHistory.phiAlmostNonnegative_mono (hpinch (f₂ (j + N)) jj)
        (inter_subset_inter_right _ (Ici_subset_Ici.mpr (hwin' j))))
      (RicciFlow.Surgery.Topology.RetainedCoreHistory.phiAlmostNonnegative_mono (hpinchFinal (f₂ (j + N)))
        (inter_subset_inter_right _ (Ici_subset_Ici.mpr (hwin' j))))
      (zero_lt_one.trans_le (hQ (f₂ (j + N)))) le_rfl (Ψ j) (hΨ j) (S j)
      (fun v _ => hmetric j v)
  have hpinching : ∀ t ∈ Icc (-(θ / 2)) 0, ∀ᶠ j in atTop, ∀ z : V,
      curvatureOperatorLowerBoundAt ((S j).metric t) z
        (metricAlgebraicCurvatureTensorAt ((S j).metric t) z)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (Q (f₂ (j + N))) Phi
          (metricScalarAt ((S j).metric t) z)) := by
    intro t ht
    exact Eventually.of_forall fun j z => hpa j t ⟨by linarith [ht.1], ht.2⟩ z
  have hBconv' : ∀ eta : ℝ, 0 < eta → ∀ᶠ j in atTop,
      ∀ y ∈ riemannianClosedBallOf (Hn (f₂ (j + N))) (xN (f₂ (j + N))) R,
      ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        (1 - eta) * (Hn (f₂ (j + N))).inner y v v ≤
          (scaleMetric (Q (f₂ (j + N))) (zero_lt_one.trans_le (hQ (f₂ (j + N))))
            (L (f₂ (j + N))).metric).inner (B (f₂ (j + N)) y)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (B (f₂ (j + N))) y v)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (B (f₂ (j + N))) y v) ∧
        (scaleMetric (Q (f₂ (j + N))) (zero_lt_one.trans_le (hQ (f₂ (j + N))))
          (L (f₂ (j + N))).metric).inner (B (f₂ (j + N)) y)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (B (f₂ (j + N))) y v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (B (f₂ (j + N))) y v) ≤
            (1 + eta) * (Hn (f₂ (j + N))).inner y v v :=
    fun eta heta => (hf₂.comp hsh).tendsto_atTop.eventually (hBconv eta heta)
  obtain ⟨_, _, g, hgb, hsol, hnonneg, _, r, hr, hcpt, hcenter, hcap, hdist⟩ :=
    DifferentialGeometry.RicciFlow.exists_nonnegative_local_flow_with_end_comparison
      F₃ M₃ hcan₃ V hp (fun j => hsource j) S hS (a := -(θ / 2)) (b := 0) (by linarith)
      (fun t ht => ⟨by linarith [ht.1], ht.2⟩) (fun t ht => ⟨by linarith [ht.1], ht.2⟩)
      hterm hcurv' hPhi (fun j => Q (f₂ (j + N)))
      (hQlim.comp (hf₂.comp hsh).tendsto_atTop) hpinching
      (fun j => Hn (f₂ (j + N))) (fun j => xN (f₂ (j + N))) (fun j => B (f₂ (j + N))) hR
      (fun j => hBsource _) (fun j => hBbase _) (fun j => hcapture _) hBconv'
  exact ⟨fun j => f₂ (j + N), hf₂.comp hsh, P₂, V, hp, hpath, θ / 2, half_pos hθ, g, hgb,
    hbase₂, hsol, hnonneg, _, hcenter, r, hr, hcpt, hcap, hdist⟩

theorem guardedShortTimeScalarBound_of_pos {θ : ℝ} (hθ : 0 < θ) : GuardedShortTimeScalarBound.{u} θ :=
  RicciFlow.LongTime.guarded_short_window_scalar_lower_of_puncturedConeEndExclusion guardedCone3Leaf hθ

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime

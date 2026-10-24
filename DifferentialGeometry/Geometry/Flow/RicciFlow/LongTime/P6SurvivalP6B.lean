import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CrossingTracedRegion
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionDepthInduction
import DifferentialGeometry.Geometry.Neck.PinchingDatum
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false
noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open private RetainedCoreHistory.scalar_le_on_ball_extendHorizon_of_final_slab from
  DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionDepthInduction

namespace RetainedCoreHistory

theorem exists_eventually_isTracedRegion_extendAt_of_anchor
    {P₀ : OrientedThreeStage.{u}} {g₀ : P₀.Metric} {Ctime : ℝ≥0} {phi : ℝ → ℝ}
    (hphi : Perelman.AdmissiblePinchingFunction phi)
    {D θcap qcan s t : ℕ → ℝ} {p₀ p : ℕ → CutoffParameters} {δb ρb : ℕ → ℝ}
    {H : ℕ → RetainedCoreHistory.{u}}
    {records : ∀ n i, GeometricCutoffRecord (H n).toHistory i (p n)}
    {G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n)}
    {y : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).Carrier}
    (hinit : ∀ n, Nonempty (InitialIdentification P₀ g₀ (H n).toHistory))
    (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon)
    (hGi : ∀ n, (G n).flow.base.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    (hrec : ∀ n, (H n).IsCanonicalCutoffRecordFamily (p₀ n) (δb n) (ρb n) (records n))
    (hqcan : ∀ n : ℕ, (n : ℝ) + 1 ≤ qcan n)
    (hpar : ∀ n : ℕ, (p₀ n).modelAccuracy ≤ 1 / ((n : ℝ) + 1) ∧ (n : ℝ) + 1 ≤ D n ∧
      D n ≤ (p₀ n).modelRadius ∧ n + 2 ≤ (p₀ n).modelOrder ∧ δb n ≤ 1 / ((n : ℝ) + 1))
    (hscale : ∀ (n : ℕ) i b, ((n : ℝ) + 1) * qcan n ≤ ((records n i).static b).neck.scale)
    (hθcap : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ≤ θcap n)
    (hpinch : ∀ n, (H n).EventSlabsPinched phi ∧
      Perelman.PhiAlmostNonnegative (G n).flow
        (Ico ((H n).time (Fin.last (H n).eventCount)) (s n)) phi)
    (hslab : ∀ n, (H n).EventSlabsDerivative Ctime (qcan n) (Fin.last (H n).eventCount))
    (hat : ∀ n, (H n).time (Fin.last (H n).eventCount) < t n) (hts : ∀ n, t n < s n)
    (hderG : ∀ n, (G n).DerivativeBoundBefore (2 * Ctime) (2 * qcan n) (t n))
    (hqR : ∀ n, qcan n < (G n).flow.scalar (t n) (y n))
    (hnot : ∀ n, ¬ (H n).CapWindowPoint (records n) (Fin.last (H n).eventCount) (y n) (t n)
      (D n) (θcap n))
    {A T Q : ℝ} (hA : 0 < A) (hT : 0 < T) (hQ2 : 2 ≤ Q)
    (hstep : 4 * (Ctime : ℝ) * Q * T ≤ 1)
    (hdepth : ∀ n, T ≤ (G n).flow.scalar (t n) (y n) * t n)
    (hanchor : ∀ᶠ n in atTop,
      ∀ z ∈ riemannianBallOf ((G n).flow.base.metric (t n)) (y n)
          (A / Real.sqrt ((G n).flow.scalar (t n) (y n))),
        (G n).flow.scalar (t n) z ≤ Q * (G n).flow.scalar (t n) (y n)) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ᶠ n in atTop,
      ∀ ŷ : (((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory.stageAt
          ((H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n))).Carrier,
      HEq ŷ (y n) →
      ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory.isTracedRegion
        ((H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n)) ŷ
        (A / Real.sqrt ((G n).flow.scalar (t n) (y n)))
        (T / (G n).flow.scalar (t n) (y n)) (K₀ * (G n).flow.scalar (t n) (y n)) := by
  obtain ⟨K₀, hK₀, hev⟩ := exists_eventually_isTracedRegion_extendAt_of_scalar_le_along_traces
    hphi hinit hend hGi hrec hqcan hpar hscale hθcap hpinch hslab hat hts hderG hqR hnot hA hT
    (one_le_two.trans hQ2)
  refine ⟨K₀, hK₀, ?_⟩
  filter_upwards [hev, hanchor] with n hn han
  intro ŷ hŷ
  have hq0 : 0 < qcan n := lt_of_lt_of_le (Nat.cast_add_one_pos n) (hqcan n)
  have hR0 : 0 < (G n).flow.scalar (t n) (y n) := hq0.trans (hqR n)
  have hTR : T / (G n).flow.scalar (t n) (y n) ≤ t n :=
    (div_le_iff₀ hR0).mpr (by simpa only [mul_comm] using hdepth n)
  let uu : Icc (0 : ℝ) ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory.horizon :=
    ⟨t n - T / (G n).flow.scalar (t n) (y n), sub_nonneg.mpr hTR,
      (sub_le_self _ (div_pos hT hR0).le).trans
        ((H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n)).2.2⟩
  have hut : uu ≤ (H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n) := by
    change t n - T / (G n).flow.scalar (t n) (y n) ≤ t n
    exact sub_le_self _ (div_pos hT hR0).le
  have hlast : ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory.activeStage
      ((H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n)) = Fin.last (H n).eventCount :=
    (H n).activeStage_extendHorizon_eq_last ((hend n) ▸ (hat n).le)
      ((G n).closedPrefix (t n) (hat n) (hts n)) (hGi n)
      ((H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n)) (hat n).le
  have hdin := (H n).derivativeBound_inputs_extendAt (hend n) (G n) (hGi n) (hat n) (hts n)
    hq0.le (hslab n) (hderG n)
  have hball := RetainedCoreHistory.scalar_le_on_ball_extendHorizon_of_final_slab (H n)
    ((hend n) ▸ (hat n).le) ((G n).closedPrefix (t n) (hat n) (hts n)) (hGi n) (y n) han
    ((H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n)) rfl _ hlast ŷ hŷ
  refine hn ŷ hŷ uu rfl ?_
  refine RetainedCoreHistory.scalar_le_two_mul_along_backward_traces_of_scalar_le_on_ball
    ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)) (Ctime := 2 * Ctime)
    (qcan := 2 * qcan n)
    (T := T) hR0 (lt_of_lt_of_le (zero_lt_two : (0 : ℝ) < 2) hQ2) ?_ rfl hut hdin.1 hdin.2.1
    hdin.2.2 ?_ ŷ hball
  · push_cast
    linarith only [hstep]
  · exact (mul_le_mul_of_nonneg_left (hqR n).le zero_le_two).trans
      (mul_le_mul_of_nonneg_right hQ2 hR0.le)

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

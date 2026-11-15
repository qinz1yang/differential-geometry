module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroGlueLateRecords
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroGlueSliceTransfer
public import DifferentialGeometry.Geometry.Comparison.MicroGlueVolumeTest
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventuallyLinkedCanonicalWindows

@[expose] public section

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Comparison

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

theorem micro_slice_scalar_bound_thetaL (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (hP4 : hasExplicitConeToleranceBound Hp) (Ctime : ℝ≥0) (hP2 : hasUniformScalarTimeDerivativeBound Hp Ctime) (hP5 : hasEventuallyLinkedCanonicalWindows Hp)
    (w : ℝ) (hw : 0 < w) (A : ℝ) (hA : 0 < A) (Cq θ : ℝ) (hθ : 0 < θ) :
    ∃ Q Λ Dcap T : ℝ, 1 ≤ Q ∧ 1 ≤ Λ ∧ StandardCap.transitionEnd < Dcap ∧
    ∀ s : RegularSlice F.observation, T ≤ s.time →
    ∃ (p : CutoffParameters)
      (records : ∀ i : Fin (sliceHistory F s).eventCount,
        T - θ ≤ (sliceHistory F s).time i.succ →
        GeometricCutoffRecord (sliceHistory F s).toHistory i p),
      p.delta = Hp.parameters.delta ∧ p.neckRadius = Hp.parameters.neckRadius ∧
      p.fixed = Hp.parameters.fixed ∧ p.recenterConstant = Hp.parameters.recenterConstant ∧
      32 * (Dcap + 1) + 2 ≤ p.modelRadius ∧
      (∀ i hi b, LongTime.linkedCanonicalWindow ((records i hi).static b)) ∧
      ∀ (p₀ y : s.stage.Carrier) (r : ℝ), 0 < r →
        (∀ x ∈ riemannianBallOf s.metric p₀ r, SectionalBoundedBelowAt s.metric x (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤
          riemannianVolumeMeasure ThreeModel s.stage.Carrier s.metric
            (riemannianBallOf s.metric p₀ r) →
        y ∈ riemannianBallOf s.metric p₀ (r / 8) →
        (Hp.parameters.neckRadius s.time ^ 2)⁻¹ ≤ Cq * metricScalarAt s.metric y →
        Λ ≤ metricScalarAt s.metric y → Λ ≤ metricScalarAt s.metric y * s.time →
        Λ ≤ r / 8 * Real.sqrt (metricScalarAt s.metric y) →
        (¬ ∃ (j : Fin (sliceHistory F s).eventCount)
          (hj : T - θ ≤ (sliceHistory F s).time j.succ)
          (hl : j.succ ≤ Fin.last (sliceHistory F s).eventCount)
          (B : BackwardPointTrace (sliceHistory F s).toHistory j.succ
            (Fin.last (sliceHistory F s).eventCount) hl y)
          (b : ((sliceHistory F s).toHistory.event j).RetainedBoundaryIndex)
          (x : standardCapWindow p.modelRadius),
          B.point j.succ le_rfl hl = ((records j hj).static b).window x ∧ ‖x.val‖ < Dcap + 1 ∧
            s.time - (sliceHistory F s).time j.succ ≤
              θ * (((records j hj).static b).neck.scale)⁻¹) →
        ∀ z ∈ riemannianBallOf s.metric y (A / Real.sqrt (metricScalarAt s.metric y)),
          metricScalarAt s.metric z ≤ Q * metricScalarAt s.metric y := by
  obtain ⟨κ, hκ, hvolκ⟩ := exists_local_ball_volume_lower_bound_of_volume_test.{u} w hw
  obtain ⟨phi, hphi, hpin⟩ := slice_pinching Hp
  obtain ⟨Q, Λ, Dcap, Rrad, ζ₀, hQ, hΛ, hD, hDR, hζ, hker⟩ :=
    exists_scalar_bound_at_distance_of_not_capWindowPoint_closed_late.{u} (ε := Hp.epsilon)
      hP4 κ Hp.C1 Hp.C2 hκ Ctime ⟨Hp.C2, by linarith [Hp.C2_ge_one]⟩ hphi A hA Cq θ hθ
  obtain ⟨T₅, hT₅⟩ := hP5 (max Rrad (32 * (Dcap + 1) + 2)) ζ₀ 2 hζ
  refine ⟨Q, Λ, Dcap, T₅ + θ, hQ, hΛ, hD, fun s hs => ?_⟩
  obtain ⟨p, hpd, hpn, hpf, hpc, hRp', hζp, hmp, recs, hlink⟩ := hT₅ (sliceIndex F s)
  have hRp : Rrad ≤ p.modelRadius := (le_max_left _ _).trans hRp'
  have hcan : ∀ i hi b, ((recs i hi).static b).hasCanonicalWindow := fun i hi b =>
    linkedCanonicalWindow_hasCanonicalWindow_O2 _ (hlink i hi b)
  let H₀ := F.tower.history (sliceIndex F s)
  let k := sliceStage F s
  let records : ∀ i : Fin (sliceHistory F s).eventCount,
      T₅ + θ - θ ≤ (sliceHistory F s).time i.succ →
      GeometricCutoffRecord (sliceHistory F s).toHistory i p := fun i hi =>
    H₀.geometricCutoffRecordOfPrefix k
      (recs (Fin.castLE (Nat.le_of_lt_succ k.isLt) i) (by
        have : T₅ + θ - θ = T₅ := by ring
        rw [this] at hi; exact hi))
  refine ⟨p, records, hpd, hpn, hpf, hpc, (le_max_right _ _).trans hRp', fun i hi b => hlink _ _ b, ?_⟩
  intro p₀ y r hr hsec hvol hy hqy hΛy hΛt hρ hnot z hz
  have hm := sliceSlab_metric_time F s
  have hrad := Hp.parameters.neckRadius_pos s.time s.positive.le
  have hq : 0 < (Hp.parameters.neckRadius s.time ^ 2)⁻¹ := by positivity
  have hloc := hvolκ s.stage.Carrier s.metric p₀ r hr hsec hvol y hy
  rw [← hm] at hloc hqy hΛy hΛt hρ hz ⊢
  obtain ⟨hpin1, hpin2, -⟩ := hpin s
  exact hker (sliceHistory F s) rfl (sliceSlab F s) (sliceSlab_initial F s)
    (T₅ + θ - θ) records (fun i hi b => hcan _ _ b) hRp (le_trans (by norm_num) hmp) hζp
    (by linarith) y _ (r / 8) hq hqy hΛy hΛt (sliceSlab_canonical Hp s)
    (sliceHistory_eventSlabsDerivative Hp s Ctime _ hP2 le_rfl)
    (sliceSlab_derivative Hp s Ctime _ hP2 le_rfl) (sliceSlab_gradient Hp s _ le_rfl)
    hpin1 hpin2 hloc hρ hnot z hz

end DifferentialGeometry.RicciFlow.LongTime

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SpatialCanonicalSelection

public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)

namespace RetainedCoreHistory

theorem hnotK_of_capWindowScalar {K : ℕ → RetainedCoreHistory.{u}}
    {j : ∀ n, Fin (K n).eventCount} {t : ℕ → ℝ} {T₀ : ℕ → ℝ} {p : ℕ → CutoffParameters}
    (recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      GeometricCutoffRecord (K n).toHistory i (p n))
    {yG : ∀ n, ((K n).stage (j n).castSucc).Carrier} {R : ℕ → ℝ}
    (hRn : ∀ n, R n = ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n)) {η : ℝ}
    (hcws : ∀ n (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
      (hl : i.succ ≤ (j n).castSucc) (z : ((K n).stage (j n).castSucc).Carrier)
      (A : BackwardPointTrace (K n).toHistory i.succ (j n).castSucc hl z)
      (b : ((K n).toHistory.event i).RetainedBoundaryIndex)
      (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (p n).modelRadius),
      A.point i.succ le_rfl hl = ((recordsK n i hi).static b).window x →
      ‖x.val‖ < ((n : ℝ) + 1) + 1 →
      t n - (K n).time i.succ ≤
        (1 - 1 / ((n : ℝ) + 2)) * (((recordsK n i hi).static b).neck.scale)⁻¹ →
      η * ((recordsK n i hi).static b).neck.scale ≤
        ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) z)
    (hsep : ∀ n (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
      (b : ((K n).toHistory.event i).RetainedBoundaryIndex),
      i.succ ≤ (j n).castSucc →
      t n - (K n).time i.succ ≤ (((recordsK n i hi).static b).neck.scale)⁻¹ →
      R n < η * ((recordsK n i hi).static b).neck.scale) :
    ∀ n, ¬ ∃ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
        (hl : i.succ ≤ (j n).castSucc)
        (A : BackwardPointTrace (K n).toHistory i.succ (j n).castSucc hl (yG n))
        (b : ((K n).toHistory.event i).RetainedBoundaryIndex)
        (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (p n).modelRadius),
        A.point i.succ le_rfl hl = ((recordsK n i hi).static b).window x ∧
          ‖x.val‖ < ((n : ℝ) + 1) + 1 ∧
          t n - (K n).time i.succ ≤
            (1 - 1 / ((n : ℝ) + 2)) * (((recordsK n i hi).static b).neck.scale)⁻¹ := by
  rintro n ⟨i, hi, hl, A, b, x, hx, hxn, hage⟩
  have h1 := hcws n i hi hl (yG n) A b x hx hxn hage
  have hs : 0 < ((recordsK n i hi).static b).neck.scale :=
    ((recordsK n i hi).static b).neck.scale_pos
  have hsinv : 0 < (((recordsK n i hi).static b).neck.scale)⁻¹ := inv_pos.mpr hs
  have hn2 : 0 ≤ 1 / ((n : ℝ) + 2) := by positivity
  have hage' : t n - (K n).time i.succ ≤ (((recordsK n i hi).static b).neck.scale)⁻¹ := by
    refine hage.trans ?_
    nlinarith
  have h2 := hsep n i hi b hl hage'
  rw [hRn n] at h2
  linarith

theorem stageDerivative_of_incoming (K : RetainedCoreHistory.{u}) {q : ℝ}
    {Ctime : ℝ≥0} (j : Fin K.eventCount)
    (h1 : ∀ (y : (K.stage j.castSucc).Carrier) (t : ℝ),
      t ∈ Ioo (K.time j.castSucc) (K.time j.succ) →
      q < (K.toHistory.event j).incoming.flow.scalar t y →
      |derivWithin (fun v => (K.toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
        Ctime * (K.toHistory.event j).incoming.flow.scalar t y ^ 2)
    {m : Fin (K.eventCount + 1)} (hm : j.castSucc = m) (v : ℝ)
    (hlo : K.time j.castSucc < v) (hv2 : v < K.time j.succ) (z : (K.stage m).Carrier)
    (hR : q < metricScalarAt (K.toHistory.stageMetric m v) z) :
    |derivWithin (fun t => metricScalarAt (K.toHistory.stageMetric m t) z) (Iic v) v| ≤
      Ctime * metricScalarAt (K.toHistory.stageMetric m v) z ^ 2 := by
  subst hm
  have hfun : ∀ t, metricScalarAt (K.toHistory.stageMetric j.castSucc t) z =
      (K.toHistory.event j).incoming.flow.scalar t z := fun t => by
    rw [EventData.ObservedHistory.stageMetric_castSucc_apply]
    rfl
  simp only [hfun] at hR ⊢
  exact h1 z v ⟨hlo, hv2⟩ hR

theorem hnotK_of_capWindowWitness {ε C1' C2' : ℝ} {Ctime Ctime' : ℝ≥0}
    (hCt : Ctime ≤ Ctime') {K : ℕ → RetainedCoreHistory.{u}} {j : ∀ n, Fin (K n).eventCount}
    {t : ℕ → ℝ} (hjt : ∀ n, (K n).time (j n).castSucc < t n)
    (htj : ∀ n, t n < (K n).time (j n).succ) {Q T₀ : ℕ → ℝ} {p : ℕ → CutoffParameters}
    (recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      GeometricCutoffRecord (K n).toHistory i (p n))
    {yG : ∀ n, ((K n).stage (j n).castSucc).Carrier}
    (hslabK : ∀ n, (K n).EventSlabsDerivative Ctime (Q n) (Fin.last (K n).eventCount))
    (hqR : ∀ n : ℕ, max ((n : ℝ) + 1) (Q n) <
      ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))
    {Kh : ℕ → EventData.ObservedHistory.{u}} (hKh : Kh = fun n => (K n).toHistory)
    (σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier)
    (hσ : ∀ n, (σ n : ℝ) = t n) (hyG : ∀ n, HEq (y n) (yG n))
    (hsel : ∀ n, ¬ (Kh n).HasSpatialCanonicalTimeControl ε C1' C2' Ctime' (σ n) (y n))
    (hcww : ∀ n, (∃ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
        (hl : i.succ ≤ (j n).castSucc)
        (A : BackwardPointTrace (K n).toHistory i.succ (j n).castSucc hl (yG n))
        (b : ((K n).toHistory.event i).RetainedBoundaryIndex)
        (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (p n).modelRadius),
        A.point i.succ le_rfl hl = ((recordsK n i hi).static b).window x ∧
          ‖x.val‖ < ((n : ℝ) + 1) + 1 ∧
          t n - (K n).time i.succ ≤
            (1 - 1 / ((n : ℝ) + 2)) * (((recordsK n i hi).static b).neck.scale)⁻¹) →
      ∃ W : SpatialCanonicalWitness ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
        ε C1' C2' (y n), W.capTubeHasNeckChart ε) :
    ∀ n, ¬ ∃ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
        (hl : i.succ ≤ (j n).castSucc)
        (A : BackwardPointTrace (K n).toHistory i.succ (j n).castSucc hl (yG n))
        (b : ((K n).toHistory.event i).RetainedBoundaryIndex)
        (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (p n).modelRadius),
        A.point i.succ le_rfl hl = ((recordsK n i hi).static b).window x ∧
          ‖x.val‖ < ((n : ℝ) + 1) + 1 ∧
          t n - (K n).time i.succ ≤
            (1 - 1 / ((n : ℝ) + 2)) * (((recordsK n i hi).static b).neck.scale)⁻¹ := by
  subst hKh
  intro n hC
  apply hsel n
  have hjt' : (K n).time (j n).castSucc < (σ n : ℝ) := by
    rw [hσ n]
    exact hjt n
  have htj' : (σ n : ℝ) < (K n).time (j n).succ := by
    rw [hσ n]
    exact htj n
  have hact : (K n).toHistory.activeStage (σ n) = (j n).castSucc :=
    (K n).activeStage_eq_of_mem_slab (j n) (σ n) hjt'.le htj'
  have hQ : Q n < metricScalarAt ((K n).toHistory.stageMetric
      ((K n).toHistory.activeStage (σ n)) (σ n)) (y n) := by
    rw [(K n).scalar_of_incoming (j n) hact.symm (σ n) (yG n) (y n) (hyG n), hσ n]
    exact lt_of_le_of_lt (le_max_right _ _) (hqR n)
  have h1 : ∀ (z : ((K n).stage (j n).castSucc).Carrier) (s : ℝ),
      s ∈ Ioo ((K n).time (j n).castSucc) ((K n).time (j n).succ) →
      Q n < ((K n).toHistory.event (j n)).incoming.flow.scalar s z →
      |derivWithin (fun v => ((K n).toHistory.event (j n)).incoming.flow.scalar v z) (Iic s) s| ≤
        (Ctime' : ℝ) * ((K n).toHistory.event (j n)).incoming.flow.scalar s z ^ 2 :=
    fun z s hs hR => (hslabK n (j n) (Fin.castSucc_lt_last (j n)) z s hs hR).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hCt) (sq_nonneg _))
  refine ⟨hcww n hC, fun _ _ => ?_⟩
  exact (K n).stageDerivative_of_incoming (j n) h1 hact.symm (σ n) hjt' htj' (y n) hQ

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SlicePinchingLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialSurgeryDecayPort
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

private theorem exists_actual_cutoff_records_of_chain_CXSP
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {pBase : CutoffParameters} {Γ : ClosedBirthConstants}
    (S : PreparedSpatialChain pBase Γ P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (hTower : F.tower = S.tower) :
    ∃ params : CutoffParameters, Nonempty (CutoffRecords F params) := by
  obtain ⟨F₀, params, _κ, records, hTower₀, -⟩ :=
    S.exists_surgery_with_spatial_control_and_decay
  have hF : F₀ = F := by
    have hT := hTower₀.trans hTower.symm
    cases F₀
    cases F
    congr 1
  subst F₀
  exact ⟨params, ⟨records⟩⟩

private theorem tendsto_seed_scaled_age_CXSP
    {Hbase : ℝ} (hHbase : 0 < Hbase) {t r Q : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) (hr : ∀ i, 0 < r i)
    (hscale : ∀ i, Q i = Hbase / r i ^ 2)
    (hratio : Tendsto (fun i => r i / Real.sqrt (t i)) atTop (𝓝 0)) :
    Tendsto (fun i => t i * Q i) atTop atTop := by
  have hsq : Tendsto (fun i => (r i / Real.sqrt (t i)) ^ 2) atTop (𝓝 0) := by
    simpa using hratio.pow 2
  have hwithin : Tendsto (fun i => (r i / Real.sqrt (t i)) ^ 2)
      atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hsq, Eventually.of_forall fun i =>
      sq_pos_of_pos (div_pos (hr i) (Real.sqrt_pos.mpr (ht i)))⟩
  have hinv := tendsto_inv_nhdsGT_zero.comp hwithin
  have hprod := hinv.const_mul_atTop hHbase
  have heq (i : ℕ) : t i * Q i = Hbase * ((r i / Real.sqrt (t i)) ^ 2)⁻¹ := by
    rw [hscale i, div_pow, inv_div, Real.sq_sqrt (ht i).le]
    ring
  exact hprod.congr (fun i => (heq i).symm)

theorem curvatureOperator_nonnegative_of_prepared_stage_limit
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {pBase : CutoffParameters} {Γ : ClosedBirthConstants}
    (S : PreparedSpatialChain pBase Γ P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (hTower : F.tower = S.tower) (Hbase : ℝ) (hHbase : 0 < Hbase)
    (idx : ℕ → ℕ)
    (t : ∀ i, Icc (0 : ℝ) (F.tower.history (idx i)).toHistory.horizon)
    (x : ∀ i, ((F.tower.history (idx i)).toHistory.stageAt (t i)).Carrier)
    (r Q : ℕ → ℝ) (ht : ∀ i, 0 < (t i : ℝ)) (hr : ∀ i, 0 < r i)
    (hQ : ∀ i, 0 < Q i) (hscale : ∀ i, Q i = Hbase / r i ^ 2)
    (hratio : Tendsto (fun i => r i / Real.sqrt (t i : ℝ)) atTop (𝓝 0))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (L : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
    (maps : PointedRiemannianConvergenceMaps (historySliceSeq F idx t x Q hQ) L σ)
    (Mconv : MetricConvergenceData maps)
    (hcanonical : ∀ i, Mconv.domain i = CanonicalMetricCompactness.canonicalSourceData maps i) :
    ∀ z : L.M, metricAlgebraicCurvatureTensorAt L.metric z ∈
      algebraicCurvatureOperatorNonnegativeCone := by
  obtain ⟨params, ⟨records⟩⟩ := exists_actual_cutoff_records_of_chain_CXSP S F hTower
  exact curvatureOperator_nonnegative_of_history_slice_limit_of_age
    F records idx t x Q hQ σ hσ L maps Mconv hcanonical
    (tendsto_seed_scaled_age_CXSP hHbase ht hr hscale hratio)

end DifferentialGeometry.RicciFlow.LongTime

end

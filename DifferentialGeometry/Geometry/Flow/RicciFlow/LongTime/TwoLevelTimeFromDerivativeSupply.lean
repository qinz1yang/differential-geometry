module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalBirthConstant
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TwoLevelTimeFromBadSequenceDichotomy
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarBlowupSequenceExclusionWithUniformConstants
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PuncturedConeFlowRayExclusionWithUniformConstants
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NeckCurvatureDerivativeBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NoScalarCurvatureBlowupSequenceWithModelBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NeckRayLimitWithModelBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BackwardTraceWindow

@[expose] public section

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem twoLevelTime_of_derivativeSupply_and_coreExclusion (P : OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ Cbirth : ℝ, 0 < Cbirth ∧ ∀ C : ℝ≥0, ∃ (Rmod : ℝ) (mmod : ℕ) (εX : ℝ), 0 < εX ∧
    ((
      ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
        (S : PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
        F.tower = S.tower → ∀ q : CutoffParameters,
        (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
          q.neckRadius t = (chainDiagonal S).neckRadius t) →
        pBase.modelAccuracy ≤ εX → capWindowRadius + 1 ≤ pBase.modelRadius →
        2 ≤ pBase.modelOrder →
        Rmod ≤ pBase.modelRadius → mmod ≤ pBase.modelOrder →
      ∀ (params : CutoffParameters)
        (records : ∀ n, ∀ e : Fin (F.tower.history n).eventCount,
          GeometricCutoffRecord (F.tower.history n).toHistory e params),
        params.modelRadius = pBase.modelRadius → params.modelOrder = pBase.modelOrder →
        params.modelAccuracy = pBase.modelAccuracy →
        (∀ t : ℝ, 0 ≤ t → params.delta t = q.delta t ∧
          params.neckRadius t = q.neckRadius t) →
        (∀ n e b, ((records n e).static b).hasCanonicalWindow) →
        (∀ n e, ((F.tower.history n).toHistory.event e).old =
          ((F.tower.history n).toHistory.event e).transition.trace.retainedCore) →
        Tendsto params.delta atTop (𝓝 0) →
        (∀ η : ℝ, 0 < η → ∃ T : ℝ, 0 < T ∧
          ∀ t : ℝ, T ≤ t → ∀ n : ℕ, ∀ e : Fin (F.tower.history n).eventCount,
            (F.tower.history n).time e.succ ∈ Icc (t / 2) t →
            ∀ h, (records n e).nominalRadius h ≤ η * params.neckRadius t) →
      ∀ B : ℝ, 0 < B → ∃ T₀ : ℝ, 0 < T₀ ∧
      ∀ (n : ℕ) (θ : ℝ), 0 < θ → θ * B ≤ 1 / 16 →
      let H := (F.tower.history n).toHistory
      ∀ (t : Icc (0 : ℝ) H.horizon), T₀ ≤ (t : ℝ) →
      ∀ Q : ℝ, (q.neckRadius t ^ 2)⁻¹ < Q →
      ∀ (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t),
        (t : ℝ) - a ≤ θ / Q →
      ∀ (y : (H.stageAt t).Carrier)
        (A : BackwardPointTrace H
          (H.activeStage a) (H.activeStage t)
          (H.activeStage_mono hat) y),
        (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
          metricScalarAt (H.stageMetric (H.activeStage v) v)
            (A.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono hvt)) ≤ 2 * B * Q) →
      ∀ (e₁ e₂ : Fin H.eventCount) (hf₁ : H.activeStage a ≤ e₁.castSucc)
        (hl₁ : e₁.succ ≤ H.activeStage t) (_hf₂ : H.activeStage a ≤ e₂.castSucc)
        (_hl₂ : e₂.succ ≤ H.activeStage t), e₁ < e₂ →
      ∀ (b : (H.event e₁).RetainedBoundaryIndex) (z : standardCapWindow params.modelRadius),
        StandardCap.transitionEnd < ‖z.val‖ → ‖z.val‖ ≤ StandardCap.transitionEnd + 10 →
        ((records n e₁).static b).window z =
          A.point e₁.succ (hf₁.trans e₁.castSucc_lt_succ.le) hl₁ →
        ((records n e₁).static b).neck.scale ≤ 4 * (B * Q) →
      ∃ W : ∀ i : Fin (H.eventCount + 1), Set (H.stage i).Carrier, (∀ i, IsOpen (W i)) ∧
        (∀ (i : Fin (H.eventCount + 1)) (hf : e₁.succ ≤ i), i ≤ e₂.castSucc →
          ∀ (x' : (H.stage i).Carrier) (A' : BackwardPointTrace H e₁.succ i hf x'),
            A'.point e₁.succ le_rfl hf ∈
              ((records n e₁).static b).window '' {z | ‖z.val‖ < Rmod + 1} →
              x' ∈ W i) ∧
        (∀ i : Fin H.eventCount, e₁.succ ≤ i.castSucc → i.succ ≤ e₂.castSucc →
          ∀ x' : (H.stage i.castSucc).Carrier, x' ∈ W i.castSucc →
          ∀ τ ∈ Ioo (H.time i.castSucc) (H.time i.succ),
            Cbirth * ((records n e₁).static b).neck.scale < (H.event i).incoming.flow.scalar τ x' →
            |derivWithin (fun v => (H.event i).incoming.flow.scalar v x') (Iic τ) τ| ≤
              C * (H.event i).incoming.flow.scalar τ x' ^ 2) ∧
        (∀ x' : (H.stage e₂.castSucc).Carrier, x' ∈ W e₂.castSucc →
          ∀ τ ∈ Ioo (H.time e₂.castSucc) (H.time e₂.succ),
          Cbirth * ((records n e₁).static b).neck.scale < (H.event e₂).incoming.flow.scalar τ x' →
          |derivWithin (fun v => (H.event e₂).incoming.flow.scalar v x') (Iic τ) τ| ≤
            C * (H.event e₂).incoming.flow.scalar τ x' ^ 2)) →
    (∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
        (S : PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
        F.tower = S.tower → ∀ (params : CutoffParameters)
        (records : ∀ n, ∀ e : Fin (F.tower.history n).eventCount,
          GeometricCutoffRecord (F.tower.history n).toHistory e params),
        (∀ n e b, ((records n e).static b).hasCanonicalWindow) →
        ∀ (n : ℕ) (e : Fin (F.tower.history n).eventCount)
          (pm : ((F.tower.history n).toHistory.stage e.castSucc).Carrier)
          (pp : ((F.tower.history n).toHistory.stage e.succ).Carrier),
          ((F.tower.history n).toHistory.event e).RegularCrossing pm pp →
          ∀ (b : ((F.tower.history n).toHistory.event e).RetainedBoundaryIndex)
            (z : standardCapWindow params.modelRadius),
            ‖z.val‖ ≤ StandardCap.transitionEnd → ((records n e).static b).window z ≠ pp) →
    ∃ εsp : ClosedBirthConstants → ClosedBirthConstants → ℝ,
      (∀ Γ Γf, 0 < εsp Γ Γf) ∧
      ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ → ∀
      (S : PreparedSpatialChain pB Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters),
      F.tower = S.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
        q.neckRadius t = (chainDiagonal S).neckRadius t) →
      pB.modelAccuracy ≤ εsp Γ Γf → capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder → (Rmod ≤ pB.modelRadius ∧ mmod ≤ pB.modelOrder) →
      ∀ A : ℝ, 1 < A →
      (∃ κ'' : ℝ, 0 < κ'' ∧ ∃ T : ℝ, 0 < T ∧
        ∀ n, let H := (F.tower.history n).toHistory;
        ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
          T ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
          ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t) t) p r →
          q.neckRadius t ≤ r →
          ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t),
            (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
          ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
            (H.activeStage_mono haT) p,
          ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvt : v ≤ t),
            (t : ℝ) - r ^ 2 / 2 ≤ (v : ℝ) →
          ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
            (A * r),
          ∀ ρ' : ℝ, 0 ≤ ρ' → ρ' < r / 100 → H.isParabolicallyRmControlledBall v x ρ' →
            ENNReal.ofReal (κ'' * ρ' ^ 3) ≤
              ballVolume (H.stageMetric (H.activeStage v) v) x ρ') →
        CanonicalLateTimeCore F Γ.epsilon (firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ)
          (secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ) (p6Ctime.{u} Γ) →
        LargerBallScalarAt F q.delta (diagonalAccuracy q.delta) A) := by
  obtain ⟨Cbirth, hCbirth, h⟩ := CCprime_of_X.{u} P g
  refine ⟨Cbirth, hCbirth, fun C => ?_⟩
  obtain ⟨Rmod, mmod, εX, hεX, hXC⟩ := h C
  refine ⟨Rmod, mmod, εX, hεX, fun hX hCE => ?_⟩
  exact two_level_time_estimate_of_bad_sequence_dichotomy_with_model_bounds P g Rmod mmod
    (fun S F q hTower hdiag A hA hnot => regime_glue S F q hTower hdiag A hA hnot)
    (no_bad_sequence_of_neck_radius_le_radius P g)
    (not_exists_scalar_blowup_sequence P g Rmod mmod (no_bad_sequence_of_neck_radius_le_radius P g)
      (no_scalar_curvature_blowup_sequence_of_neck_ratio_zero_exclusion P g Rmod mmod
        (not_exists_punctured_cone_flow_ray P g Rmod mmod
          (neck_ray_of_local_curvature_derivative_bound_with_model_bounds P g Rmod mmod
            (uniform_local_curvature_derivative_bound_of_neck_trace_bound P g Rmod mmod
              (bounded_canonical_window_crossings_of_canonical_windows_and_crossing_exclusion P g Rmod mmod (hXC hX) hCE))))))

end DifferentialGeometry.RicciFlow.LongTime

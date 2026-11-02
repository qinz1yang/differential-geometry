import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainCaps
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSlots
import DifferentialGeometry.Geometry.Fibration.StageChain
import DifferentialGeometry.Geometry.Fibration.EdgePlaneApproximation
import DifferentialGeometry.Geometry.Fibration.StageFirstScale
import DifferentialGeometry.Geometry.Fibration.StageNearApplications
import DifferentialGeometry.Geometry.Collapse.StaticRegisterComplete
import DifferentialGeometry.Geometry.Fibration.EdgeScaleBounds
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainInstance
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainPbr
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ClosedChainRealization

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem static (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      PartialClosedStaticThresholdValidityRows K A Wseq gseq (earlyDataShared K) T ∧
      Nonempty (ClosedStaticRegister (earlyDataShared K) T) ∧
      ∀ R : ClosedStaticRegister (earlyDataShared K) T, ∃ εr δ Λz : ℝ, ∀ m, R.later.tail ≤ m →
        ∃ M : ClosedModel (Wseq m) (gseq m),
          M.gX = Diffeomorph.pullbackMetricCross (gseq m) M.ψ ∧
          ∃ F : ClosedFamilyInstanceDensity K R M δ εr Λz,
            ∃ sel : Fin 3 → BlockSpace (fun _ : GlobalBlockIndex F.family.toLocalChartFamily F.family.zero =>
                ℝ²) → M.X,
              (∀ st, ∀ x ∈ gafCloudEnlarged F.family.toLocalChartFamily F.family.zero st,
                cgpProjMap F.family.toLocalChartFamily F.family.zero
                  (gafStageTags F.family.toLocalChartFamily F.family.zero st) (sel st x) = x) ∧
              ∃ C : StageChain F.family.toLocalChartAtlas K
                  (fun j => (earlyDataShared K).Ξ j (R.stage.Γ j)) R.stage.Γ R.stage.Sig
                  R.stage.e R.stage.c (stageCwAt R.stage),
                C.sel = sel ∧ ∀ p : M.X,
                  |C.scale p - F.ρ p| ≤
                    closedStaticScaleConstant (earlyDataShared K) T R.stage * R.later.scale.Λ *
                      F.ρ p ∧
                  (∀ v : TangentSpace 𝓘(ℝ, E3) p, |mvfderiv 𝓘(ℝ, E3) C.scale p v| ≤
                    closedStaticScaleConstant (earlyDataShared K) T R.stage * R.later.scale.Λ *
                      Real.sqrt (M.gX.inner p v v)) ∧
                  0 < C.scale p := by
  obtain ⟨T, hT⟩ := register_yields_chain K hK A hA Wseq gseq hf hg
  refine ⟨T, hT.1, exists_closedStaticRegister (earlyDataShared K) T, fun R => ?_⟩
  obtain ⟨εr, δ', Λz, δc, hδ⟩ := (hT.2.2.2.2.2 R).2
  refine ⟨εr, δc, Λz, fun m hm => ?_⟩
  obtain ⟨M, F, hF⟩ := hδ.2.2 m hm
  have : ConnectedSpace (Wseq m).Carrier := (hf m).connected
  have : Nonempty M.X := ⟨M.ψ.symm (Classical.arbitrary (Wseq m).Carrier)⟩
  obtain ⟨sel, hsel⟩ := exists_gafSelection F.family.toLocalChartAtlas
  obtain ⟨C, hC⟩ := hF.2.2.2.2.2.2 sel hsel
  exact ⟨M, M.metric_eq, F, sel, hsel, C, hC.1, fun p => (hC.2 p).2⟩

theorem reduction (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ) (hA : ∀ x, 0 < x → 0 < A x)
    (Good : CompactCarrier.{u} → Prop) :
    (∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, curvatureRadius g p ≠ ⊤) → closedCollapseHypotheses W g K A w₀ → Good W) ∨
    ∃ (Wseq : ℕ → CompactCarrier.{u})
      (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier),
      (∀ m, ClosedMemberFacts (Wseq m) ∧ (∀ p, curvatureRadius (gseq m) p ≠ ⊤) ∧
        closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2)) ∧
        ¬ Good (Wseq m)) ∧
      ∃ T : ClosedStaticThresholds (earlyDataShared K),
        PartialClosedStaticThresholdValidityRows K A Wseq gseq (earlyDataShared K) T ∧
        Nonempty (ClosedStaticRegister (earlyDataShared K) T) ∧
        ∀ R : ClosedStaticRegister (earlyDataShared K) T, ∃ εr δ Λz : ℝ, ∀ m, R.later.tail ≤ m →
          ∃ M : ClosedModel (Wseq m) (gseq m),
            ∃ F : ClosedFamilyInstanceDensity K R M δ εr Λz,
              ∃ sel : Fin 3 → BlockSpace (fun _ : GlobalBlockIndex F.family.toLocalChartFamily
                  F.family.zero => ℝ²) → M.X,
                (∀ st, ∀ x ∈ gafCloudEnlarged F.family.toLocalChartFamily F.family.zero st,
                  cgpProjMap F.family.toLocalChartFamily F.family.zero
                    (gafStageTags F.family.toLocalChartFamily F.family.zero st) (sel st x) = x) ∧
                Nonempty (StageChain F.family.toLocalChartAtlas K
                  (fun j => (earlyDataShared K).Ξ j (R.stage.Γ j)) R.stage.Γ R.stage.Sig
                  R.stage.e R.stage.c (stageCwAt R.stage)) := by
  by_cases h : ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, curvatureRadius g p ≠ ⊤) → closedCollapseHypotheses W g K A w₀ → Good W
  · exact Or.inl h
  right
  obtain ⟨W, hW, g, hseq⟩ := exists_closed_standing_sequence_of_no_threshold K A Good h
  have hf : ∀ m, ClosedMemberFacts (W m) := fun m => ⟨(hseq m).2.1.1, hW m⟩
  obtain ⟨T, hv, hreg, hR⟩ := static K hK A hA W g hf (fun m => (hseq m).2.1)
  refine ⟨W, g, fun m => ⟨hf m, (hseq m).1, (hseq m).2.1, (hseq m).2.2.1⟩, T, hv, hreg,
    fun R => ?_⟩
  obtain ⟨εr, δ, Λz, ht⟩ := hR R
  refine ⟨εr, δ, Λz, fun m hm => ?_⟩
  obtain ⟨M, -, F, sel, hsel, C, -, -⟩ := ht m hm
  exact ⟨M, F, sel, hsel, ⟨C⟩⟩

end DifferentialGeometry.Geometry.Collapse

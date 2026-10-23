import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainCaps
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSlots
import DifferentialGeometry.Geometry.Fibration.StageChain
import DifferentialGeometry.Geometry.Fibration.StageEdgeTestPP
import DifferentialGeometry.Geometry.Fibration.StageFirstScale
import DifferentialGeometry.Geometry.Fibration.StageNearApplications
import DifferentialGeometry.Geometry.Collapse.StaticRegisterComplete
import DifferentialGeometry.Geometry.Fibration.StageChainEdp01
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainComplete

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

theorem exists_gafSelection_RGC {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] [Nonempty X]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
    (P : LocalChartPackets X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V) :
    ∃ sel : Fin 3 → BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) → X,
      ∀ st, ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
        cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st)
          (sel st x) = x := by
  classical
  refine ⟨fun st x => if h : x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st then
    Classical.choose h else Classical.arbitrary X, fun st x hx => ?_⟩
  simp only [hx, ↓reduceDIte]
  exact (Classical.choose_spec hx).2

theorem pbr02_static_RGC (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedThresholdsV4 (earlyDataSharedV4 K),
      PartialClosedThresholdValidityV4Rows K A Wseq gseq (earlyDataSharedV4 K) T ∧
      Nonempty (ClosedRegisterV4 (earlyDataSharedV4 K) T) ∧
      ∀ R : ClosedRegisterV4 (earlyDataSharedV4 K) T, ∃ εr δ Λz : ℝ, ∀ m, R.later.tail ≤ m →
        ∃ M : ClosedModel (Wseq m) (gseq m),
          M.gX = Diffeomorph.pullbackMetricCross (gseq m) M.ψ ∧
          ∃ F : ClosedFamilyInstanceC14DV4 K R M δ εr Λz,
            ∃ sel : Fin 3 → BlockSpace (fun _ : CGPTag F.family.toLocalChartFamily F.family.zero =>
                ℝ²) → M.X,
              (∀ st, ∀ x ∈ gafCloudEnlarged F.family.toLocalChartFamily F.family.zero st,
                cgpProjMap F.family.toLocalChartFamily F.family.zero
                  (gafStageTags F.family.toLocalChartFamily F.family.zero st) (sel st x) = x) ∧
              ∃ C : Gaf02Chain F.family.toLocalChartPackets K
                  (fun j => (earlyDataSharedV4 K).Ξ j (R.stage.Γ j)) R.stage.Γ R.stage.Sig
                  R.stage.e R.stage.c (stageCwAt_V4C R.stage),
                C.sel = sel ∧ ∀ p : M.X,
                  |C.scale p - F.ρ p| ≤
                    closedScaleConstantV4 (earlyDataSharedV4 K) T R.stage * R.later.scale.Λ *
                      F.ρ p ∧
                  (∀ v : TangentSpace 𝓘(ℝ, E3) p, |mvfderiv 𝓘(ℝ, E3) C.scale p v| ≤
                    closedScaleConstantV4 (earlyDataSharedV4 K) T R.stage * R.later.scale.Λ *
                      Real.sqrt (M.gX.inner p v v)) ∧
                  0 < C.scale p := by
  obtain ⟨T, hT⟩ := register_yields_chain_RGC K hK A hA Wseq gseq hf hg
  refine ⟨T, hT.1, exists_closedRegisterV4 (earlyDataSharedV4 K) T, fun R => ?_⟩
  obtain ⟨εr, δ', Λz, δc, hδ⟩ := (hT.2.2.2.2.2 R).2
  refine ⟨εr, δc, Λz, fun m hm => ?_⟩
  obtain ⟨M, F, hF⟩ := hδ.2.2 m hm
  have : ConnectedSpace (Wseq m).Carrier := (hf m).connected
  have : Nonempty M.X := ⟨M.ψ.symm (Classical.arbitrary (Wseq m).Carrier)⟩
  obtain ⟨sel, hsel⟩ := exists_gafSelection_RGC F.family.toLocalChartPackets
  obtain ⟨C, hC⟩ := hF.2.2.2.2.2.2 sel hsel
  exact ⟨M, M.metric_eq, F, sel, hsel, C, hC.1, fun p => (hC.2 p).2⟩

theorem pbr03_reduction_RGC (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ) (hA : ∀ x, 0 < x → 0 < A x)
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
      ∃ T : ClosedThresholdsV4 (earlyDataSharedV4 K),
        PartialClosedThresholdValidityV4Rows K A Wseq gseq (earlyDataSharedV4 K) T ∧
        Nonempty (ClosedRegisterV4 (earlyDataSharedV4 K) T) ∧
        ∀ R : ClosedRegisterV4 (earlyDataSharedV4 K) T, ∃ εr δ Λz : ℝ, ∀ m, R.later.tail ≤ m →
          ∃ M : ClosedModel (Wseq m) (gseq m),
            ∃ F : ClosedFamilyInstanceC14DV4 K R M δ εr Λz,
              ∃ sel : Fin 3 → BlockSpace (fun _ : CGPTag F.family.toLocalChartFamily
                  F.family.zero => ℝ²) → M.X,
                (∀ st, ∀ x ∈ gafCloudEnlarged F.family.toLocalChartFamily F.family.zero st,
                  cgpProjMap F.family.toLocalChartFamily F.family.zero
                    (gafStageTags F.family.toLocalChartFamily F.family.zero st) (sel st x) = x) ∧
                Nonempty (Gaf02Chain F.family.toLocalChartPackets K
                  (fun j => (earlyDataSharedV4 K).Ξ j (R.stage.Γ j)) R.stage.Γ R.stage.Sig
                  R.stage.e R.stage.c (stageCwAt_V4C R.stage)) := by
  by_cases h : ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, curvatureRadius g p ≠ ⊤) → closedCollapseHypotheses W g K A w₀ → Good W
  · exact Or.inl h
  right
  obtain ⟨W, hW, g, hseq⟩ := exists_closed_standing_sequence_of_no_threshold K A Good h
  have hf : ∀ m, ClosedMemberFacts (W m) := fun m => ⟨(hseq m).2.1.1, hW m⟩
  obtain ⟨T, hv, hreg, hR⟩ := pbr02_static_RGC K hK A hA W g hf (fun m => (hseq m).2.1)
  refine ⟨W, g, fun m => ⟨hf m, (hseq m).1, (hseq m).2.1, (hseq m).2.2.1⟩, T, hv, hreg,
    fun R => ?_⟩
  obtain ⟨εr, δ, Λz, ht⟩ := hR R
  refine ⟨εr, δ, Λz, fun m hm => ?_⟩
  obtain ⟨M, -, F, sel, hsel, C, -, -⟩ := ht m hm
  exact ⟨M, F, sel, hsel, ⟨C⟩⟩

end DifferentialGeometry.Geometry.Collapse

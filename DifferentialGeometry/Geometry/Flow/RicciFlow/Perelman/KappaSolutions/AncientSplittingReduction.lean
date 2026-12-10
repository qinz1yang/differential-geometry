module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSplittingFrontier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSplittingNullPlane
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSplittingNegativeTime

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance ancientSplittingReductionTopology : TopologicalSpace F.M := F.topology
local instance ancientSplittingReductionCharted : ChartedSpace H F.M := F.charted
local instance ancientSplittingReductionSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientSplittingReductionC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance ancientSplittingReductionT2 : T2Space F.M := F.t2
local instance ancientSplittingReductionSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance ancientSplittingReductionInhabited : Inhabited F.M := ⟨F.basepoint⟩
local instance ancientSplittingReductionLocallyPathConnected :
    LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M
local instance ancientSplittingReductionSemilocallySimplyConnected :
    SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

theorem negativeTimeUniversalCoverSplitting_iff_ancient_fixed_universal_cover_product
    (hconnected : ConnectedSpace F.M)
    (hcomplete : ∀ t : ℝ, t ≤ 0 → MetricComplete (I := I) (F.atTime t)) :
    NegativeTimeUniversalCoverSplitting (I := I) F ↔
      (let _ : ConnectedSpace F.M := hconnected
       ∃ G : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} (I := 𝓡 2) DifferentialGeometry.Geometry.Neck.ancientTimeInterval,
        let _ : TopologicalSpace G.M := G.topology
        let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.M := G.charted
        let _ : IsManifold (𝓡 2) ∞ G.M := G.smooth
        let _ : IsManifold (𝓡 2) 1 G.M :=
          IsManifold.of_le (I := 𝓡 2) (M := G.M) (n := ∞) (by decide)
        let _ : T2Space G.M := G.t2
        let _ : SigmaCompactSpace G.M := G.sigmaCompact
        ConnectedSpace G.M ∧ SimplyConnectedSpace G.M ∧
        (∀ t : ℝ, t ≤ 0 → MetricComplete (I := 𝓡 2) (G.atTime t)) ∧
        (∀ t : ℝ, t ≤ 0 → ∀ y : G.M, 0 < G.S.scalar t y) ∧
        ∃ Phi : (G.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M,
          ∀ (t : ℝ), t ≤ 0 → ∀ (y : G.M) (s : ℝ)
            (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
            (UniversalCover.liftedMetric (I := I) (F.S.metric t)).inner (Phi (y, s))
                (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (v, a))
                (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (w, c)) =
              (G.S.metric t).inner y v w + a * c) :=
  ⟨fun hsplit =>
      ancient_fixed_universal_cover_product_of_negative_time_splitting F hconnected
        hcomplete hsplit,
    fun hproduct =>
      negativeTimeUniversalCoverSplitting_of_ancient_fixed_universal_cover_product F
        hproduct⟩

theorem nullPlaneUniversalCoverSplitting_iff_ancient_fixed_universal_cover_product
    (hconnected : ConnectedSpace F.M)
    (hcomplete : ∀ t : ℝ, t ≤ 0 → MetricComplete (I := I) (F.atTime t))
    (hdim : Module.finrank ℝ E = 3)
    (hcurvature : ∀ t : ℝ, t ≤ 0 →
      PointedFlowNonnegativeCurvatureOperator (I := I) F t)
    (hbounded : ∀ a b : ℝ, a < b → b ≤ 0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc a b, ∀ x : F.M,
        F.rmNormSq (I := I) t x ≤ C)
    (hnotFlat : PointedFlowNotFlat (I := I) F)
    (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (x₀ : F.M) (v₀ w₀ : TangentSpace I x₀)
    (hplane : 0 <
      (F.S.metric t₀).inner x₀ v₀ v₀ *
        (F.S.metric t₀).inner x₀ w₀ w₀ -
          ((F.S.metric t₀).inner x₀ v₀ w₀) ^ 2)
    (hnull : F.S.rm04 t₀ x₀ (vec4 (I := I) v₀ w₀ w₀ v₀) = 0) :
    NullPlaneUniversalCoverSplitting (I := I) F ↔
      (let _ : ConnectedSpace F.M := hconnected
       ∃ G : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} (I := 𝓡 2) DifferentialGeometry.Geometry.Neck.ancientTimeInterval,
        let _ : TopologicalSpace G.M := G.topology
        let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.M := G.charted
        let _ : IsManifold (𝓡 2) ∞ G.M := G.smooth
        let _ : IsManifold (𝓡 2) 1 G.M :=
          IsManifold.of_le (I := 𝓡 2) (M := G.M) (n := ∞) (by decide)
        let _ : T2Space G.M := G.t2
        let _ : SigmaCompactSpace G.M := G.sigmaCompact
        ConnectedSpace G.M ∧ SimplyConnectedSpace G.M ∧
        (∀ t : ℝ, t ≤ 0 → MetricComplete (I := 𝓡 2) (G.atTime t)) ∧
        (∀ t : ℝ, t ≤ 0 → ∀ y : G.M, 0 < G.S.scalar t y) ∧
        ∃ Phi : (G.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M,
          ∀ (t : ℝ), t ≤ 0 → ∀ (y : G.M) (s : ℝ)
            (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
            (UniversalCover.liftedMetric (I := I) (F.S.metric t)).inner (Phi (y, s))
                (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (v, a))
                (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (w, c)) =
              (G.S.metric t).inner y v w + a * c) :=
  by
  refine ⟨fun hsplit => ?_, fun hproduct => ?_⟩
  · exact ancient_fixed_universal_cover_product_of_null_plane_of_nullPlaneSplitting F
      hconnected hcomplete t₀ ht₀ x₀ v₀ w₀ hplane hnull hdim hcurvature hbounded
      hnotFlat hsplit
  · intro _ _ _ _ _ _ _ _ _ _ _ _
    obtain ⟨G, _, _, _, hscalarG, Phi, hprod⟩ := hproduct
    exact ⟨G, Phi, fun t ht => hscalarG t ht.le, fun y => hscalarG 0 le_rfl y,
      fun t ht => hprod t ht.le⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

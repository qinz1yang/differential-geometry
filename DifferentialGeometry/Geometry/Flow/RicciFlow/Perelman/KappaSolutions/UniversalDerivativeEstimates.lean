module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.KLimThreeDimensionalBounded
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniversalKappaGap
public import DifferentialGeometry.Topology.Manifold.WorldBridges
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniversalNormalizedFlow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.MixedCurvatureScaling
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedIntrinsicTimeJets

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

section UniversalPrecompactness

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

variable (F : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) ancientTimeInterval)

def universalNormalizedSeq
    (X : ℕ → PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) ancientTimeInterval)
    {kappa : ℕ → ℝ} (hX : ∀ i, IsAncientKappaSolution (I := Topology.Manifold.ThreeSpaceModel) (kappa i) (X i))
    {t : ℕ → ℝ} (ht : ∀ i, t i ≤ 0) (p : ∀ i, (X i).M) :
    PointedFlowSeq.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) where
  D := ancientTimeInterval
  term := fun i => universalNormalizedFlow (X i) (hX i) (ht i) (p i)

theorem exists_universal_precompactness
    (X : ℕ → PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) ancientTimeInterval)
    {kappa : ℕ → ℝ} (hX : ∀ i, IsAncientKappaSolution (I := Topology.Manifold.ThreeSpaceModel) (kappa i) (X i))
    (hnotround : ∀ i, ¬ IsShrinkingSphericalSpaceFormFlow (I := Topology.Manifold.ThreeSpaceModel) (X i))
    {t : ℕ → ℝ} (ht : ∀ i, t i ≤ 0) (p : ∀ i, (X i).M) :
    ∃ (L : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) ancientTimeInterval) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ Phi : PointedCGHMaps (I := Topology.Manifold.ThreeSpaceModel) (universalNormalizedSeq X hX ht p)
        (L.atTime (I := Topology.Manifold.ThreeSpaceModel) 0) phi,
        IsAncientKappaSolution (I := Topology.Manifold.ThreeSpaceModel) universalKappaConstant L ∧
        PointedFlowScalarAtBase (I := Topology.Manifold.ThreeSpaceModel) L 1 ∧
        KLim (I := Topology.Manifold.ThreeSpaceModel) universalKappaConstant L ∧
        (∀ s : ℝ, s ≤ 0 →
          ∃ C : MetricConvergenceData (I := Topology.Manifold.ThreeSpaceModel)
            (Phi.atTime (X := universalNormalizedSeq X hX ht p) (L := L) s),
            ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData
              (I := Topology.Manifold.ThreeSpaceModel)
              (Phi.atTime (X := universalNormalizedSeq X hX ht p) (L := L) s) k) ∧
        (∀ a b : ℝ, a ≤ b → b ≤ 0 → ∀ K : Set L.M, IsCompact K →
          ∀ order : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
            Nonempty (Geometry.Metric.Comparison.MetricComparisonOn
              (fun s => L.S.metric s)
              (fun s => ((universalNormalizedSeq X hX ht p).term (phi i)).S.metric s)
              (Phi.map i) K (Icc a b) order ε)) ∧
        ((∀ i, NoncompactSpace (X i).M) → NoncompactSpace L.M) := by
  have hnorm (i : ℕ) : IsAncientKappaSolution (I := Topology.Manifold.ThreeSpaceModel) universalKappaConstant
      ((universalNormalizedSeq X hX ht p).term i) :=
    universalNormalizedFlow_isAncientKappaSolution_universal (X i) (hX i)
      (hnotround i) (ht i) (p i)
  have hbase (i : ℕ) : PointedFlowScalarAtBase (I := Topology.Manifold.ThreeSpaceModel)
      ((universalNormalizedSeq X hX ht p).term i) 1 :=
    universalNormalizedFlow_scalarAtBase (X i) (hX i) (ht i) (p i)
  obtain ⟨L, phi, hphi, Phi, hKL, hbaseL, hconv, hcmp, hanc⟩ :=
    exists_fixed_kappa_compactness (universalNormalizedSeq X hX ht p) rfl
      (fun i => ancientKappaThree_toKLim _ (hnorm i) Topology.Manifold.finrank_threeSpace_eq_three) hbase
  refine ⟨L, phi, hphi, Phi, hanc, hbaseL, hKL, hconv, hcmp, ?_⟩
  intro hnoncompact
  exact klim_pointedLimit_noncompact Phi (fun i => (hX i).connected) hnoncompact

end UniversalPrecompactness

section UniversalDerivativeEstimates

open Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped _root_.DifferentialGeometry.Manifold ContDiff

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

def mixedCurvatureWeight (a b : ℕ) : ℝ := 1 + (a : ℝ) / 2 + b

def UniversalMixedJetBound (a b : ℕ) (C : ℝ) : Prop :=
  ∀ (kappa : ℝ) (F : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) ancientTimeInterval),
    IsAncientKappaSolution (I := Topology.Manifold.ThreeSpaceModel) kappa F → ∀ t ≤ 0, ∀ x : F.M,
      mixedCurvatureNorm F.S ancientTimeInterval a b t x ≤ C * F.S.scalar t x ^ mixedCurvatureWeight a b

def RoundMixedJetBound (a b : ℕ) (C : ℝ) : Prop :=
  ∀ (kappa : ℝ) (F : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) ancientTimeInterval),
    IsAncientKappaSolution (I := Topology.Manifold.ThreeSpaceModel) kappa F →
    IsShrinkingSphericalSpaceFormFlow (I := Topology.Manifold.ThreeSpaceModel) F → ∀ t ≤ 0, ∀ x : F.M,
      mixedCurvatureNorm F.S ancientTimeInterval a b t x ≤ C * F.S.scalar t x ^ mixedCurvatureWeight a b

theorem exists_universal_mixed_jet_bound_of_not_round (a b : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (kappa : ℝ) (F : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) ancientTimeInterval),
        IsAncientKappaSolution (I := Topology.Manifold.ThreeSpaceModel) kappa F →
        ¬ IsShrinkingSphericalSpaceFormFlow (I := Topology.Manifold.ThreeSpaceModel) F → ∀ t ≤ 0, ∀ x : F.M,
          mixedCurvatureNorm F.S ancientTimeInterval a b t x ≤ C * F.S.scalar t x ^ mixedCurvatureWeight a b := by
  obtain ⟨C, hC, hbound⟩ := exists_normalized_klim_mixed_jet_bound (I := Topology.Manifold.ThreeSpaceModel)
    Topology.Manifold.finrank_threeSpace_eq_three universalKappaConstant 0 le_rfl a b
  refine ⟨C, hC, ?_⟩
  intro kappa F hF hnotround t ht x
  set Q : ℝ := F.S.scalar t x with hQdef
  have hQ : 0 < Q := ancientKappa_scalar_pos F hF ht x
  have hG : KLim universalKappaConstant (universalNormalizedFlow F hF ht x) :=
    ancientKappaThree_toKLim (universalNormalizedFlow F hF ht x)
      (universalNormalizedFlow_isAncientKappaSolution_universal F hF hnotround ht x)
      Topology.Manifold.finrank_threeSpace_eq_three
  have hbase : (universalNormalizedFlow F hF ht x).S.scalar 0
      (universalNormalizedFlow F hF ht x).basepoint = 1 :=
    universalNormalizedFlow_scalarAtBase F hF ht x
  have hdist : riemannianEDistOf (I := Topology.Manifold.ThreeSpaceModel)
      ((universalNormalizedFlow F hF ht x).S.metric 0)
      (universalNormalizedFlow F hF ht x).basepoint
      (universalNormalizedFlow F hF ht x).basepoint ≤ ENNReal.ofReal 0 := by
    rw [riemannianEDistOf_self]
    exact bot_le
  have hnorm := (hbound ancientTimeInterval (universalNormalizedFlow F hF ht x) hG hbase
    0 le_rfl (universalNormalizedFlow F hF ht x).basepoint hdist).2
  have hnorm' : mixedCurvatureNorm (curvatureNormalizedSolution F.S t Q hQ) (DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.ancientTimeInterval) a b 0 x ≤ C :=
    hnorm
  have hscale := mixedCurvatureNorm_curvatureNormalizedSolution (I := Topology.Manifold.ThreeSpaceModel) F.S F.isSolution
    hF.carrier_eq hF.regular_eq t Q hQ ht a b (le_refl (0 : ℝ)) x
  have hpt : parabolicTime t Q 0 = t := by simp [parabolicTime]
  rw [hpt] at hscale
  have hexp : (-(1 : ℝ) - (a : ℝ) / 2 - (b : ℝ)) = -(mixedCurvatureWeight a b) := by
    simp only [mixedCurvatureWeight]; ring
  rw [hexp, Real.rpow_neg hQ.le] at hscale
  rw [hscale] at hnorm'
  have hw : 0 < Q ^ mixedCurvatureWeight a b := Real.rpow_pos_of_pos hQ _
  have hfinal := (inv_mul_le_iff₀ hw).1 hnorm'
  linarith [hfinal]

theorem exists_universal_mixed_jet_bound (a b : ℕ) {C₁ : ℝ}
    (hround : RoundMixedJetBound.{u} a b C₁) :
    ∃ C : ℝ, 0 < C ∧ UniversalMixedJetBound.{u} a b C := by
  obtain ⟨C₀, hC₀, hmain⟩ := exists_universal_mixed_jet_bound_of_not_round.{u} a b
  refine ⟨max C₀ C₁, lt_max_of_lt_left hC₀, ?_⟩
  intro kappa F hF t ht x
  have hR : 0 ≤ F.S.scalar t x ^ mixedCurvatureWeight a b :=
    Real.rpow_nonneg (ancientKappa_scalar_pos F hF ht x).le _
  by_cases hsph : IsShrinkingSphericalSpaceFormFlow (I := Topology.Manifold.ThreeSpaceModel) F
  · exact (hround kappa F hF hsph t ht x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hR)
  · exact (hmain kappa F hF hsph t ht x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hR)

end UniversalDerivativeEstimates

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

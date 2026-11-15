module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.KLimThreeDimensionalBounded
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniversalKappaGap
public import DifferentialGeometry.Topology.Manifold.WorldBridges

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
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

def universalNormalizedFlow {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := Topology.Manifold.ThreeSpaceModel) kappa F) {t : ℝ} (ht : t ≤ 0) (p : F.M) :
    PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) ancientTimeInterval :=
  curvatureNormalizedFlow F hF.carrier_eq hF.regular_eq t (F.S.scalar t p)
    (ancientKappa_scalar_pos F hF ht p) ht p

theorem universalNormalizedFlow_isAncientKappaSolution {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := Topology.Manifold.ThreeSpaceModel) kappa F) {t : ℝ} (ht : t ≤ 0) (p : F.M) :
    IsAncientKappaSolution (I := Topology.Manifold.ThreeSpaceModel) kappa (universalNormalizedFlow F hF ht p) :=
  isAncientKappaSolution_curvatureNormalizedFlow F hF t (F.S.scalar t p)
    (ancientKappa_scalar_pos F hF ht p) ht p rfl

theorem universalNormalizedFlow_scalarAtBase {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := Topology.Manifold.ThreeSpaceModel) kappa F) {t : ℝ} (ht : t ≤ 0) (p : F.M) :
    PointedFlowScalarAtBase (I := Topology.Manifold.ThreeSpaceModel) (universalNormalizedFlow F hF ht p) 1 :=
  curvatureNormalizedFlow_scalar_base F hF.carrier_eq hF.regular_eq t (F.S.scalar t p)
    (ancientKappa_scalar_pos F hF ht p) ht p rfl

theorem universalNormalizedFlow_not_isShrinkingSphericalSpaceFormFlow {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := Topology.Manifold.ThreeSpaceModel) kappa F)
    (hnotround : ¬ IsShrinkingSphericalSpaceFormFlow (I := Topology.Manifold.ThreeSpaceModel) F)
    {t : ℝ} (ht : t ≤ 0) (p : F.M) :
    ¬ IsShrinkingSphericalSpaceFormFlow (I := Topology.Manifold.ThreeSpaceModel) (universalNormalizedFlow F hF ht p) := by
  intro hround
  exact hnotround (round_of_curvatureNormalizedFlow_round F Topology.Manifold.finrank_threeSpace_eq_three
    hF.connected t (F.S.scalar t p)
    (ancientKappa_scalar_pos F hF ht p) ht p hround)

theorem universalNormalizedFlow_isAncientKappaSolution_universal {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := Topology.Manifold.ThreeSpaceModel) kappa F)
    (hnotround : ¬ IsShrinkingSphericalSpaceFormFlow (I := Topology.Manifold.ThreeSpaceModel) F)
    {t : ℝ} (ht : t ≤ 0) (p : F.M) :
    IsAncientKappaSolution (I := Topology.Manifold.ThreeSpaceModel) universalKappaConstant
      (universalNormalizedFlow F hF ht p) := by
  rcases ancientKappaThree_universal_kappa_gap (universalNormalizedFlow F hF ht p)
    (universalNormalizedFlow_isAncientKappaSolution F hF ht p) Topology.Manifold.finrank_threeSpace_eq_three with
    hround | huniversal
  · exact absurd hround
      (universalNormalizedFlow_not_isShrinkingSphericalSpaceFormFlow F hF hnotround ht p)
  · exact huniversal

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
              (fun s => L.S.base.metric s)
              (fun s => ((universalNormalizedSeq X hX ht p).term (phi i)).S.base.metric s)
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

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

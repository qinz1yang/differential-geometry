module

public import DifferentialGeometry.Geometry.Riemannian.MinimizingCurve
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.NeckRegionAxialArms
public import DifferentialGeometry.Analysis.SpecialFunctions.Trigonometry
public import DifferentialGeometry.Geometry.Neck.SpatialNeckAmbientDistance
public import DifferentialGeometry.Geometry.Neck.SpatialNeckRays
import all Mathlib.Data.Nat.Find

@[expose] public section

noncomputable section

open Set
open DifferentialGeometry.Geometry.Comparison.Toponogov
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold

open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem _root_.DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.exists_minimizingArms_of_strongNeckNecklace {J : RealTimeInterval}
    {S : SolutionOn (I := ThreeSpaceModel) (M := M) J} {eps L D t : ℝ}
    (hg : RiemannianMetricComplete (S.base.metric t)) (hL : 0 < L) (hLeps : L < eps⁻¹)
    (hLD : 3 * L ≤ D) (c : ℕ → M) (nk : ∀ k, StrongNeck S eps (c k) t) {i₀ m : ℕ}
    (hi₀ : i₀ ≤ m) (hstep : ∀ k < m, c (k + 1) = (nk k).map ((nk k).center, L))
    (hscalar : ∀ k ≤ m, S.scalar t (c i₀) ≤ 4 * S.scalar t (c k))
    (hsep : ∀ i k, i < k → k < m →
      Disjoint ((nk (k + 1)).map '' (univ ×ˢ ({0} : Set ℝ)))
        (connectedComponentIn ((nk k).map '' (univ ×ˢ ({0} : Set ℝ)))ᶜ (c i)))
    (hlow : D ≤ Real.sqrt (S.scalar t (c i₀)) *
      metricDistance (S.base.metric t) (c i₀) (c 0))
    (hhigh : D ≤ Real.sqrt (S.scalar t (c i₀)) *
      metricDistance (S.base.metric t) (c i₀) (c m)) :
    ∃ (arms : Fin 2 → Topology.ThreeManifold.MinimizingArm (S.base.metric t) (c i₀)) (ell : Fin 2 → ℝ),
      (∀ j, ell j ∈ Ioc 0 (arms j).length) ∧
      (∀ j, Real.sqrt (S.scalar t (c i₀)) * ell j ∈ Icc D (2 * D)) ∧
      Real.arccos (9 / 2 * (14 / (Real.sqrt (1 - eps) * L)) - 1) ≤
        comparisonAngle (ell 0) (ell 1)
          (metricDistance (S.base.metric t) ((arms 0).point (ell 0)) ((arms 1).point (ell 1))) :=
  exists_minimizingArms_of_neckNecklace hg hL hLeps hLD c (fun k => (nk k).toSpatialNeck) hi₀
    hstep hscalar hsep hlow hhigh

end DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u

theorem exists_strongNeck_threshold_of_neckNecklace
    {delta : ℝ} (hdelta : 0 < delta) (hdelta1 : delta < 1 / 11)
    {kappa : ℝ} (hkappa : 0 < kappa) {rho : ℝ} (hrho : 0 < rho) {Phi : ℝ → ℝ}
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    ∃ D Q₀ theta : ℝ, 0 < D ∧ 0 < Q₀ ∧ 0 < theta ∧
      ∀ (P : OrientedThreeStage.{u}) (a s : ℝ) (G : P.IncomingSlab a s) (t : ℝ)
        (c : ℕ → P.Carrier) (nk : ∀ k, Geometry.Neck.SpatialNeck (G.flow.base.metric t) (3000)⁻¹ (c k))
        (i₀ m : ℕ), i₀ ≤ m →
        (∀ k < m, c (k + 1) = (nk k).map ((nk k).center, 100)) →
        (∀ k ≤ m, G.flow.scalar t (c i₀) ≤ 4 * G.flow.scalar t (c k)) →
        (∀ i k, i < k → k < m →
          Disjoint ((nk (k + 1)).map '' (Set.univ ×ˢ ({0} : Set ℝ)))
            (connectedComponentIn ((nk k).map '' (Set.univ ×ˢ ({0} : Set ℝ)))ᶜ (c i))) →
        D ≤ Real.sqrt (G.flow.scalar t (c i₀)) *
          Geometry.Metric.metricDistance (G.flow.base.metric t) (c i₀) (c 0) →
        D ≤ Real.sqrt (G.flow.scalar t (c i₀)) *
          Geometry.Metric.metricDistance (G.flow.base.metric t) (c i₀) (c m) →
        t < s → Q₀ ≤ G.flow.scalar t (c i₀) →
        a ≤ t - theta / G.flow.scalar t (c i₀) →
        Perelman.PhiAlmostNonnegative G.flow
          (Set.Icc (t - theta / G.flow.scalar t (c i₀)) t) Phi →
        (∀ (τ : (RealTimeInterval.closedOpen a s G.lt).FlowTime)
          (B : Perelman.FlowMetricBall G.flow τ),
          t - theta / G.flow.scalar t (c i₀) ≤ τ → (τ : ℝ) ≤ t → B.radius ≤ rho →
            B.IsParabolicallyRmControlled → B.IsKappaNoncollapsed kappa) →
        Nonempty (StrongNeck G.flow delta (c i₀) t) := by
  obtain ⟨D, Q₀, theta, hD, hQ₀, htheta, hthr⟩ :=
    exists_strongNeck_threshold_of_minimizing_arms.{u} hdelta hdelta1 Real.pi_div_two_pos
      hkappa hrho hPhi
  refine ⟨D, Q₀, theta, hD, hQ₀, htheta, ?_⟩
  intro P a s G t c nk i₀ m hi₀ hstep hscalar hsep hlow hhigh hts hQ hwin hpinch hnc
  have hcomplete := RiemannianMetricComplete.of_compact (G.flow.base.metric t)
  rcases lt_or_ge (9 * D) ((3000 : ℝ)⁻¹)⁻¹ with hsmall | hlarge
  · obtain ⟨arms, ell, hell, hlen, hang⟩ :=
      Geometry.Neck.SpatialNeck.exists_axial_minimizingArms hcomplete (nk i₀) hD hsmall
    refine hthr P a s G (c i₀) t hts hQ hwin hpinch hnc arms ell hell hlen
      ((Real.pi_div_two_le_arccos_of_nonpos ?_).trans hang)
    apply div_nonpos_of_nonpos_of_nonneg <;> norm_num
  · have hLD : 3 * (100 : ℝ) ≤ D := by
      rw [inv_inv] at hlarge
      linarith
    obtain ⟨arms, ell, hell, hlen, hang⟩ :=
      Geometry.Neck.exists_minimizingArms_of_neckNecklace hcomplete (by norm_num : (0 : ℝ) < 100)
        (by norm_num : (100 : ℝ) < ((3000 : ℝ)⁻¹)⁻¹) hLD c nk hi₀ hstep hscalar hsep hlow
        hhigh
    refine hthr P a s G (c i₀) t hts hQ hwin hpinch hnc arms ell hell hlen
      ((Real.pi_div_two_le_arccos_of_nonpos ?_).trans hang)
    have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - (3000 : ℝ)⁻¹ by norm_num)
    have hs0 := Real.sqrt_nonneg (1 - (3000 : ℝ)⁻¹)
    have hs : (63 : ℝ) / 100 ≤ Real.sqrt (1 - (3000 : ℝ)⁻¹) := by nlinarith
    have hpos : 0 < Real.sqrt (1 - (3000 : ℝ)⁻¹) * 100 := by positivity
    have hle : 14 / (Real.sqrt (1 - (3000 : ℝ)⁻¹) * 100) ≤ 2 / 9 := by
      rw [div_le_div_iff₀ hpos (by norm_num)]
      nlinarith
    linarith

end DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

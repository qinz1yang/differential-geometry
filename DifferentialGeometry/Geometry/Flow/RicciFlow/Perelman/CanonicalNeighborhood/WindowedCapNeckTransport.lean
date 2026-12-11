module

public import Mathlib.Data.Finset.Lattice.Fold
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedStrongNeckTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedCanonical
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalCapTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalToleranceMonotone
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedDistanceComparison

public section
public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}

omit [SigmaCompactSpace M] in
theorem WindowedModelWitness.canonicalAlternative_cap_of_transported_necks
    {delta kappa epsm eps C rho : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S D x t)
    {U : Set W.model.M} (L : LocalCap W.model.S (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) epsm W.model.basepoint 0 U)
    (hdelta : delta ≤ 1 / 4) (hrho : 0 ≤ rho) (hbuffer : 8 * rho ≤ modelRadius delta)
    (houter : U ⊆ riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint rho)
    (heps : epsm ≤ eps) (hsmall : eps < 1 / 11)
    (necks : ∀ i, StrongNeck S D eps (W.embedding (L.chain.centers i)) t)
    (hmap : ∀ i, (necks i).map = (L.chain.necks i).map.trans W.embedding)
    (hfar : ∀ y ∈ L.tube,
      20000 ≤ DifferentialGeometry.Geometry.Neck.metricDistance (W.model.S.metric 0) W.model.basepoint y) :
    Nonempty (CanonicalAlternative S D eps C x t (W.embedding '' U)) := by
  have hsource : U ⊆ W.embedding.source :=
    houter.trans ((riemannianClosedBallOf_mono _ _
      (by linarith : rho ≤ modelRadius delta + 1)).trans W.buffered_ball)
  have htube : L.tube ⊆ U := subset_union_right.trans L.union_eq.ge
  have hdeep : ∀ y ∈ W.embedding '' L.tube,
      10000 / Real.sqrt (S.scalar t x) ≤ DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) x y :=
    W.metricDistance_ge_on_image hdelta hrho hbuffer (htube.trans houter) (by
      intro y hy
      norm_num
      exact hfar y hy)
  exact canonicalAlternative_transport_cap_of_necks (L.monoEps heps hsmall)
    W.embedding hsource necks hmap W.base_map hdeep

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem LocalCap.exists_windowed_transport_tolerance
    {P : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval}
    [PreconnectedSpace P.M] {alpha : ℝ} {U : Set P.M}
    (L : LocalCap P.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval (Geometry.Neck.neckModelTolerance alpha) P.basepoint 0 U)
    (ha : 0 < alpha) (hsmall : alpha < 1 / 32)
    (hfar : ∀ y ∈ L.tube,
      20000 ≤ DifferentialGeometry.Geometry.Neck.metricDistance (P.S.metric 0) P.basepoint y) :
    ∃ delta₀ : ℝ, 0 < delta₀ ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
        (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
        (delta kappa C : ℝ) (x : M) (t : ℝ)
        (W : WindowedModelWitness delta kappa S D x t), delta ≤ delta₀ →
        IsSolutionOn S D → Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
        ∀ hmodel : W.model = P,
          Nonempty (CanonicalAlternative S D (2 * alpha) C x t
            (W.embedding '' (hmodel.symm ▸ U))) := by
  let _ : LocallyCompactSpace P.M := Manifold.locallyCompact_of_finiteDimensional DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
  let _ : RegularSpace P.M := inferInstance
  let _ : PseudoMetricSpace P.M := (P.S.metric 0).toPseudoMetricSpace
  have htube : IsCompact L.tube := by
    rw [← L.tube_eq]
    exact (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
      (L.tubeMap.contMDiffOn_toFun.continuousOn.mono L.tube_domain)
  have hU : IsCompact U := by
    rw [L.union_eq]
    exact L.core.compact.union htube
  obtain ⟨rho, hrho, hUrho⟩ := hU.isBounded.subset_closedBall_lt 0 P.basepoint
  have houter : U ⊆ riemannianClosedBallOf (P.S.metric 0) P.basepoint rho := by
    intro z hz
    change riemannianEDistOf (P.S.metric 0) P.basepoint z ≤ ENNReal.ofReal rho
    rw [← SmoothRiemannianMetric.toPseudoMetricSpace_edist, edist_dist]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [Metric.mem_closedBall, dist_comm] using hUrho hz)
  obtain ⟨d, hdpos, hd⟩ := L.chain.exists_windowed_transport_tolerance ha hsmall
  let delta₀ := min d (min (1 / 4) ((8 * rho + 1)⁻¹ ^ 2))
  have hradpos : 0 < 8 * rho + 1 := by positivity
  have hpos : 0 < delta₀ := lt_min hdpos
    (lt_min (by norm_num) (sq_pos_of_pos (inv_pos.mpr hradpos)))
  refine ⟨delta₀, hpos, ?_⟩
  intro M _ _ _ _ _ D S delta kappa C x t W hdelta hS hreg hmodel
  subst P
  have hdd : delta ≤ d := hdelta.trans (min_le_left _ _)
  have hdelta' := hdelta.trans (min_le_right _ _)
  have hd4 : delta ≤ 1 / 4 := hdelta'.trans (min_le_left _ _)
  have hdsq : delta ≤ (8 * rho + 1)⁻¹ ^ 2 := hdelta'.trans (min_le_right _ _)
  have hbuffer : 8 * rho ≤ modelRadius delta := by
    have hh := modelRadius_anti W.eps_pos hdsq
    rw [modelRadius, Real.sqrt_sq (inv_nonneg.mpr hradpos.le), inv_inv] at hh
    linarith
  obtain ⟨necks, hmap⟩ := hd M D S delta kappa x t W hdd hS hreg rfl
  exact W.canonicalAlternative_cap_of_transported_necks L hd4 hrho.le hbuffer houter
    ((Geometry.Neck.neckModelTolerance_le alpha).trans (by linarith)) (by linarith) necks hmap hfar

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

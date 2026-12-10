module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ComponentVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RoundModelWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ReservedCanonical
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessProjection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedRoundCanonical

public section

set_option autoImplicit false

noncomputable section

section RoundImageVolume

open Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

theorem roundModelComponentVolume
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
    {δ κ : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness δ κ S D x t)
    (hround : IsShrinkingSphericalSpaceFormFlow W.model)
    (hδ : δ ≤ 1 / 2)
    (hbuffer : 2 * (2 * (Real.pi / Real.sqrt (1 / 6)) + 1) ≤ modelRadius δ) :
    ENNReal.ofReal ((κ / 32) / (S.scalar t x * Real.sqrt (S.scalar t x))) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M (S.metric t) (connectedComponent x) := by
  obtain ⟨K,hKuniv⟩ := exists_canonicalWitness_univ_of_shrinkingSphericalSpaceFormFlow
    W.model hround W.model_scalar_base (eps := 1 / 2) (by norm_num) (by norm_num)
  let _ : ConnectedSpace W.model.M := W.model_ancient.connected
  have hwhole : K.domain.carrier = connectedComponent W.model.basepoint := by
    rw [hKuniv,PreconnectedSpace.connectedComponent_eq_univ]
  have hv := sourcedWholeComponentVolume W K hδ hbuffer hwhole
  have hcoef : κ * (2⁻¹ : ℝ)^3 / 4 = κ / 32 := by ring
  simpa only [hcoef] using hv

theorem exists_ball_volume_of_roundModelWitness (κ C1 C2 : ℝ) (hκ : 0 < κ) :
    ∃ k : ℝ, 0 < k ∧ ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {D : Analysis.TimeInterval.RealTimeInterval}
      {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.Carrier)} {δ ε : ℝ} {x : P.Carrier} {t : ℝ}
      (W : WindowedModelWitness δ κ S D x t)
      (V : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (S.metric t) ε C1 C2 x),
      IsShrinkingSphericalSpaceFormFlow W.model → δ ≤ 1 / 2 →
      2 * (2 * (Real.pi / Real.sqrt (1 / 6)) + 1) ≤ modelRadius δ →
      V.domain.carrier = connectedComponent x →
      ∀ r : ℝ, 0 < r →
      r ^ 4 * normSq0S (S.metric t) x 4 (metricRm04At (S.metric t) x) ≤ 1 →
      ENNReal.ofReal (k * r^3) ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.Carrier (S.metric t)
          (riemannianBallOf (S.metric t) x r) := by
  obtain ⟨k,hk,hball⟩ := exists_ball_volume_of_normalizedComponentVolume.{u} C1 C2 (κ/32)
    (by positivity)
  refine ⟨k,hk,?_⟩
  intro P D S δ ε x t W V hround hδ hbuffer hwhole r hr hcurv
  apply hball V hwhole ?_ r hr hcurv
  rw [hwhole]
  exact roundModelComponentVolume W hround hδ hbuffer

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end RoundImageVolume

section RoundReservedWitness

open Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

theorem exists_reservedCanonical_of_roundWindow
    {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 11) :
    ∃ C δ₀ : ℝ, 1 ≤ C ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
        {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
        {δ κ : ℝ} {x : M} {t : ℝ} (W : WindowedModelWitness δ κ S D x t),
        δ ≤ δ₀ → IsSolutionOn S D →
        Ioo (t - (δ * S.scalar t x)⁻¹) t ⊆ D.regular →
        IsShrinkingSphericalSpaceFormFlow W.model →
        Nonempty (ReservedCanonicalWitness (S.metric t) ε C C (κ/32) x) := by
  obtain ⟨C,d,hC,hd,hprod⟩ :=
    exists_windowed_bufferedCanonical_with_cap_neck_charts_of_round_model.{u} hε hsmall 1
  let A : ℝ := 2 * (Real.pi / Real.sqrt (1/6)) + 1
  have hA : 0 < A := by dsimp [A]; positivity
  let b : ℝ := ((2*A)⁻¹)^2
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨C,min d (min (1/2) b),hC,lt_min hd (lt_min (by norm_num) hb),
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num),?_⟩
  intro M _ _ _ _ _ D S δ κ x t W hδ hS hreg hround
  have hδhalf : δ ≤ 1/2 := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδb : δ ≤ b := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hbuf : 2*A ≤ modelRadius δ := by
    calc
      2*A = modelRadius b := by
        dsimp [b,modelRadius]
        rw [Real.sqrt_sq (by positivity),inv_inv]
      _ ≤ modelRadius δ := modelRadius_anti W.eps_pos hδb
  obtain ⟨B,hB⟩ := hprod W (hδ.trans (min_le_left _ _)) hS hreg hround
  let K := B.canonicalWitnessMono B.tolerance_lt.le hsmall
  have hchart : K.capTubeHasNeckChart ε := hB.mono_eps B.tolerance_lt.le hsmall
  refine ⟨⟨K.toSpatial,K.capTubeHasNeckChart_toSpatial hchart,fun _ => ?_⟩⟩
  exact roundModelComponentVolume W hround hδhalf hbuf

theorem exists_roundWindow_ball_bound {ε κ : ℝ}
    (hε : 0 < ε) (hsmall : ε < 1 / 11) (hκ : 0 < κ) :
    ∃ δ₀ k : ℝ, 0 < δ₀ ∧ 0 < k ∧
      ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {D : Analysis.TimeInterval.RealTimeInterval}
        {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.Carrier)}
        {δ : ℝ} {x : P.Carrier} {t : ℝ} (W : WindowedModelWitness δ κ S D x t),
        δ ≤ δ₀ → IsSolutionOn S D →
        Ioo (t - (δ * S.scalar t x)⁻¹) t ⊆ D.regular →
        IsShrinkingSphericalSpaceFormFlow W.model →
        ∀ r : ℝ, 0 < r → r^4 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S
          (S.metric t) x 4 (metricRm04At (S.metric t) x) ≤ 1 →
        ENNReal.ofReal (k*r^3) ≤ DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure
          DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.Carrier (S.metric t) (riemannianBallOf (S.metric t) x r) := by
  obtain ⟨C,d,_,hd,_,hprod⟩ := exists_reservedCanonical_of_roundWindow.{u} hε hsmall
  obtain ⟨k,hk,hball⟩ := exists_ball_volume_of_reservedCanonicalWitness.{u} ε C C (κ/32) (by positivity)
  refine ⟨d,k,hd,hk,?_⟩
  intro P D S δ x t W hδ hS hreg hround r hr hcurv
  obtain ⟨V⟩ := hprod W hδ hS hreg hround
  exact hball V r hr hcurv

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end RoundReservedWitness

end

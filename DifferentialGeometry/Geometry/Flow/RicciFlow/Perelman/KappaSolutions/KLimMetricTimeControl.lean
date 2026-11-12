module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.NormalizedKLimMetricControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Metric.TimeDifference

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff

universe u uE uH

section Metric

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D : RealTimeInterval}

end Metric

section Pointed

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {D : RealTimeInterval}

local instance timeControlTopology (F : PointedFlowData.{u, uE, uH} (I := I) D) :
    TopologicalSpace F.M := F.topology
local instance timeControlCharted (F : PointedFlowData.{u, uE, uH} (I := I) D) :
    ChartedSpace H F.M := F.charted
local instance timeControlSmooth (F : PointedFlowData.{u, uE, uH} (I := I) D) :
    IsManifold I ∞ F.M := F.smooth
private local instance timeControlT2 (F : PointedFlowData.{u, uE, uH} (I := I) D) :
    T2Space F.M := F.t2

theorem KLim.metric_inner_time_difference_le
    {F : PointedFlowData.{u, uE, uH} (I := I) D} {kappa C a s t : ℝ}
    (hK : KLim kappa F) (hs : s ∈ Icc a 0) (ht : t ∈ Icc a 0)
    (x : F.M) (hC : F.S.scalar 0 x ≤ C) (v : TangentSpace I x) :
    |(F.S.base.metric t).inner x v v - (F.S.base.metric s).inner x v v| ≤
      ((C * Real.exp (C * (-a))) * (F.S.base.metric 0).inner x v v) * |t - s| := by
  have hslab : Icc a 0 ⊆ D.carrier := by
    intro q hq
    simpa only [hK.carrier_eq, mem_Iic] using hq.2
  have hreg : Ioo a 0 ⊆ D.regular := by
    intro q hq
    simpa only [hK.regular_eq, mem_Iio] using hq.2
  have hRic (q : ℝ) (hq : q ∈ Ioo a 0) :
      ‖F.S.ricciAt q x (vec2 v v)‖ ≤
        ((C / 2) * Real.exp (C * (-a))) * (F.S.base.metric 0).inner x v v :=
    hK.ricci_energy_bound_on_backward_slab ⟨hq.1.le, hq.2.le⟩ x hC v le_rfl
  have h := DifferentialGeometry.PDE.RicciFlow.Estimates.abs_metric_inner_time_sub_le_of_ricci_bound
    F.S F.isSolution hslab hreg x v hRic hs ht
  convert h using 1
  ring

end Pointed

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

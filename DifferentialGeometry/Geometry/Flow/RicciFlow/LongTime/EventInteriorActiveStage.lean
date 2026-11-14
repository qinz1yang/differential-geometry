module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.IncomingSlabScalarDerivative

@[expose] public section

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

universe u

theorem activeStage_lt_last_of_eventInterior (H : ObservedHistory.{u})
    (σ : Icc (0 : ℝ) H.horizon)
    (hj : ∃ j : Fin H.eventCount, H.time j.castSucc < (σ : ℝ) ∧ (σ : ℝ) < H.time j.succ) :
    H.activeStage σ < Fin.last H.eventCount ∧ (σ : ℝ) < H.horizon := by
  obtain ⟨j, h1, h2⟩ := hj
  have hact : H.activeStage σ = j.castSucc :=
    H.activeStage_eq_of_mem_slab j σ h1.le h2
  refine ⟨hact ▸ Fin.castSucc_lt_last j, h2.trans_le ?_⟩
  exact (H.time_strictMono.monotone (Fin.le_last _)).trans H.time_le_horizon

end DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

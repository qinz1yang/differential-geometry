module

public import Mathlib.Order.Filter.AtTopBot.Finite
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegularSlice.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.ObservedHistory
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.SmoothReconstruction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.StandardCertificates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.ClassifiedHistory
public import DifferentialGeometry.Topology.Connected.LevelComponentTransport

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set Filter
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

namespace RegularSlice
variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {T : ObservationTower P g}

def curvatureOneMetric (s : RegularSlice T) : s.stage.Metric :=
  scaleMetric (4 * s.time)⁻¹ (inv_pos.mpr (mul_pos (by norm_num) s.positive)) s.metric

def initial (s : RegularSlice T) : InitialIdentification P g s.history :=
  T.observeInitial s.time s.positive.le

end RegularSlice

def hasArbitrarilyLateNonemptySlices {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (T : ObservationTower P g) : Prop :=
  ∀ B : ℝ, ∃ s : RegularSlice T, B < s.time ∧ Nonempty s.stage.Carrier

theorem exists_regular_slice_after {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (T : ObservationTower P g) (B : ℝ) :
    ∃ s : RegularSlice T, B < s.time := by
  obtain ⟨t, ht, hBt, hreg, hpre, _⟩ := DifferentialGeometry.RicciFlow.Surgery.late_prefix_with_initial T B
  exact ⟨⟨t, ht, hreg, hpre⟩, hBt⟩

theorem empty_slice_or_arbitrarily_late {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (T : ObservationTower P g) :
    (∃ s : RegularSlice T, IsEmpty s.stage.Carrier) ∨
      hasArbitrarilyLateNonemptySlices T := by
  classical
  by_cases h : hasArbitrarilyLateNonemptySlices T
  · exact Or.inr h
  · left
    simp only [hasArbitrarilyLateNonemptySlices, not_forall, not_exists,
      not_and, not_nonempty_iff] at h
    obtain ⟨B, hB⟩ := h
    obtain ⟨s, hs⟩ := exists_regular_slice_after T B
    exact ⟨s, hB s hs⟩

theorem exists_common_late_slice {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (T : ObservationTower P g) (hlate : hasArbitrarilyLateNonemptySlices T)
    {ι : Type*} (indices : Finset ι) (q : ι → RegularSlice T → Prop)
    (eventually : ∀ i ∈ indices, ∃ B : ℝ, ∀ s : RegularSlice T,
      B < s.time → q i s) (B : ℝ) :
    ∃ s : RegularSlice T, B < s.time ∧ Nonempty s.stage.Carrier ∧
      ∀ i ∈ indices, q i s := by
  classical
  have hbound : ∃ R : ℝ, B ≤ R ∧ ∀ i ∈ indices, ∀ s : RegularSlice T,
      R < s.time → q i s := by
    induction indices using Finset.induction_on with
    | empty => exact ⟨B, le_rfl, by simp⟩
    | @insert a set ha ih =>
      obtain ⟨R, hBR, hR⟩ := ih (fun i hi => eventually i (Finset.mem_insert_of_mem hi))
      obtain ⟨S, hS⟩ := eventually a (Finset.mem_insert_self _ _)
      refine ⟨max R S, hBR.trans (le_max_left _ _), ?_⟩
      intro i hi s hs
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hS s ((le_max_right _ _).trans_lt hs)
      · exact hR i hi s ((le_max_left _ _).trans_lt hs)
  obtain ⟨R, hBR, hR⟩ := hbound
  obtain ⟨s, hs, hne⟩ := hlate R
  exact ⟨s, hBR.trans_lt hs, hne, fun i hi => hR i hi s hs⟩

theorem geometrizes_of_late_slice_supply
    (M : ConnectedClosedOrientedManifold.{u} 3)
    {g : (ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold).Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery
      (ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (supply : ∃ B : ℝ, ∀ s : RegularSlice F.observation,
      B < s.time → Nonempty s.stage.Carrier →
        DifferentialGeometry.Topology.ThreeManifold.ComponentsGeometrize s.stage.toClosedOrientedManifold) :
    DifferentialGeometry.Topology.ThreeManifold.Geometrizes M := by
  apply DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.geometrizes_of_raw_late M F
  obtain ⟨B, hB⟩ := supply
  refine ⟨B, ?_⟩
  intro t ht hBt hreg hpre hne
  exact hB ⟨t, ht, hreg, hpre⟩ hBt hne

end DifferentialGeometry.RicciFlow.LongTime
end

section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Curvature
open Set
open DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem slice_level_point {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    (s : RegularSlice F.observation) (p : s.stage.Carrier) {ρ a b c : ℝ} (hρ : 0 < ρ)
    {y₁ y₂ : s.stage.Carrier} (hy₁ : y₁ ∈ riemannianBallOf s.metric p ρ)
    (hy₂ : y₂ ∈ riemannianBallOf s.metric p ρ)
    (h₁ : metricScalarAt s.metric y₁ ≤ a) (h₂ : b ≤ metricScalarAt s.metric y₂) (hac : a ≤ c)
    (hcb : c ≤ b) :
    ∃ z ∈ riemannianBallOf s.metric p ρ, metricScalarAt s.metric z = c ∧
      z ∈ connectedComponent p :=
  DifferentialGeometry.Topology.exists_level_point_between s.metric p hρ hy₁ hy₂ h₁ h₂ hac hcb

end DifferentialGeometry.RicciFlow.LongTime
end
end

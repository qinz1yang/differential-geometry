module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgerySepEvent
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingSliceBandEstimates

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Manifold
open DifferentialGeometry DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

section Shift

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {p : CutoffParameters}

def retainedSign (b : (H.event i).RetainedBoundaryIndex) : ℝ :=
  if b.1.2 then 1 else -1

theorem retainedSign_mul_self (b : (H.event i).RetainedBoundaryIndex) :
    retainedSign b * retainedSign b = 1 := by
  unfold retainedSign
  split_ifs <;> norm_num

theorem abs_retainedSign (b : (H.event i).RetainedBoundaryIndex) :
    |retainedSign b| = 1 := by
  unfold retainedSign
  split_ifs <;> norm_num

theorem sliceChart_apply (R : GeometricCutoffRecord H i p)
    (α : (H.event i).transition.trace.tubes.Index) (y : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (R.delta α)) :
    (R.backward α).sliceChart y = ((R.neck α).chart y).1 :=
  (R.backward α).terminal_chart _ y

theorem sliceHeight_sliceChart (R : GeometricCutoffRecord H i p)
    (α : (H.event i).transition.trace.tubes.Index) (y : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (R.delta α)) :
    (R.backward α).sliceHeight ((R.backward α).sliceChart y) = y.1.2 :=
  Geometry.Neck.chartHeight_chart
    ((R.backward α).stageChart_smooth i le_rfl _).isEmbedding.injective y

theorem neckSlab_subset_height (R : GeometricCutoffRecord H i p)
    (b : (H.event i).RetainedBoundaryIndex) (S : Set ℝ) :
    neckSlab R b S ⊆ {x | x ∈ Set.range (R.backward b.1.1).sliceChart ∧
      retainedSign b * (R.backward b.1.1).sliceHeight x - 1 ∈ S} := by
  rintro _ ⟨y, hy, rfl⟩
  have hbuf := R.recenter_in_buffer b y
  have hchart := R.recenter_chart b y hbuf
  set y' : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (R.delta b.1.1) := ⟨_, hbuf⟩ with hy'
  have hx : ((R.static b).neck.chart y).1 = (R.backward b.1.1).sliceChart y' := by
    rw [sliceChart_apply, hchart]
  refine ⟨?_, ?_⟩
  · rw [hx]
    exact ⟨y', rfl⟩
  · rw [hx, sliceHeight_sliceChart]
    have h1 : y'.1.2 = retainedSign b * (1 + y.1.2) := rfl
    have h2 : retainedSign b * (retainedSign b * (1 + y.1.2)) - 1 = y.1.2 := by
      have := retainedSign_mul_self b
      linear_combination (1 + y.1.2) * this
    rw [h1, h2]
    exact hy

theorem neckSlab_eq_height (R : GeometricCutoffRecord H i p)
    (b : (H.event i).RetainedBoundaryIndex) {S : Set ℝ}
    (hS : S ⊆ Ioo (-((R.static b).delta)⁻¹ - 1) (((R.static b).delta)⁻¹ + 1)) :
    neckSlab R b S = {x | x ∈ Set.range (R.backward b.1.1).sliceChart ∧
      retainedSign b * (R.backward b.1.1).sliceHeight x - 1 ∈ S} := by
  refine (neckSlab_subset_height R b S).antisymm ?_
  rintro _ ⟨⟨y', rfl⟩, hz⟩
  rw [sliceHeight_sliceChart] at hz
  have hmem : ((y'.1.1, retainedSign b * y'.1.2 - 1) : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder) ∈
      DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (R.static b).delta := hS hz
  refine ⟨⟨_, hmem⟩, hz, ?_⟩
  have hbuf := R.recenter_in_buffer b ⟨_, hmem⟩
  rw [R.recenter_chart b ⟨_, hmem⟩ hbuf, sliceChart_apply]
  have key : ∀ w : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (R.delta b.1.1), w.1 = y'.1 →
      ((R.neck b.1.1).chart w).1 = ((R.neck b.1.1).chart y').1 := fun w hw => by
    rw [Subtype.ext hw]
  refine key _ (Prod.ext rfl ?_)
  have := retainedSign_mul_self b
  change retainedSign b * (1 + (retainedSign b * y'.1.2 - 1)) = y'.1.2
  linear_combination y'.1.2 * this

theorem neckSlab_subset_center_band (R : GeometricCutoffRecord H i p)
    (b : (H.event i).RetainedBoundaryIndex) {S : Set ℝ} {m w : ℝ}
    (hSm : ∀ z ∈ S, |z - m| < w) :
    neckSlab R b S ⊆ {x | x ∈ Set.range (R.backward b.1.1).sliceChart ∧
      |(R.backward b.1.1).sliceHeight x - retainedSign b * (1 + m)| < w} := by
  intro x hx
  obtain ⟨hr, hz⟩ := neckSlab_subset_height R b S hx
  refine ⟨hr, ?_⟩
  have h1 := hSm _ hz
  have h2 : (R.backward b.1.1).sliceHeight x - retainedSign b * (1 + m) =
      retainedSign b * (retainedSign b * (R.backward b.1.1).sliceHeight x - 1 - m) := by
    have := retainedSign_mul_self b
    linear_combination (-(R.backward b.1.1).sliceHeight x) * this
  rw [h2, abs_mul, abs_retainedSign, one_mul]
  exact h1

theorem neckSlab_fifty_height (R : GeometricCutoffRecord H i p)
    (b : (H.event i).RetainedBoundaryIndex) {x : (H.stage i.castSucc).Carrier}
    (hx : x ∈ neckSlab R b {50}) :
    x ∈ Set.range (R.backward b.1.1).sliceChart ∧
      (R.backward b.1.1).sliceHeight x = retainedSign b * 51 := by
  obtain ⟨hr, hz⟩ := neckSlab_subset_height R b {50} hx
  refine ⟨hr, ?_⟩
  have h50 : retainedSign b * (R.backward b.1.1).sliceHeight x - 1 = 50 := hz
  have := retainedSign_mul_self b
  linear_combination retainedSign b * h50 - (R.backward b.1.1).sliceHeight x * this

end Shift

end DifferentialGeometry.RicciFlow.LongTime

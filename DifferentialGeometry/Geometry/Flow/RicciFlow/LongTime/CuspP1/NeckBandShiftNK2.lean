import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.SurgerySepEventSG2
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingSliceBandNK

set_option autoImplicit false
noncomputable section
open Set Manifold
open DifferentialGeometry DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

section Shift

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {p : CutoffParameters}

def retainedSign_NK2 (b : (H.event i).RetainedBoundaryIndex) : ℝ :=
  if b.1.2 then 1 else -1

theorem retainedSign_mul_self_NK2 (b : (H.event i).RetainedBoundaryIndex) :
    retainedSign_NK2 b * retainedSign_NK2 b = 1 := by
  unfold retainedSign_NK2
  split_ifs <;> norm_num

theorem abs_retainedSign_NK2 (b : (H.event i).RetainedBoundaryIndex) :
    |retainedSign_NK2 b| = 1 := by
  unfold retainedSign_NK2
  split_ifs <;> norm_num

theorem sliceChart_apply_NK2 (R : GeometricCutoffRecord H i p)
    (α : (H.event i).transition.trace.tubes.Index) (y : neckBuffer (R.delta α)) :
    (R.backward α).sliceChart_NK y = ((R.neck α).chart y).1 :=
  (R.backward α).terminal_chart _ y

theorem sliceHeight_sliceChart_NK2 (R : GeometricCutoffRecord H i p)
    (α : (H.event i).transition.trace.tubes.Index) (y : neckBuffer (R.delta α)) :
    (R.backward α).sliceHeight_NK ((R.backward α).sliceChart_NK y) = y.1.2 :=
  chartHeight_chart_NK
    ((R.backward α).stageChart_smooth i le_rfl _).isEmbedding.injective y

theorem neckSlab_subset_height_NK2 (R : GeometricCutoffRecord H i p)
    (b : (H.event i).RetainedBoundaryIndex) (S : Set ℝ) :
    neckSlab_SG2 R b S ⊆ {x | x ∈ Set.range (R.backward b.1.1).sliceChart_NK ∧
      retainedSign_NK2 b * (R.backward b.1.1).sliceHeight_NK x - 1 ∈ S} := by
  rintro _ ⟨y, hy, rfl⟩
  have hbuf := R.recenter_in_buffer b y
  have hchart := R.recenter_chart b y hbuf
  set y' : neckBuffer (R.delta b.1.1) := ⟨_, hbuf⟩ with hy'
  have hx : ((R.static b).neck.chart y).1 = (R.backward b.1.1).sliceChart_NK y' := by
    rw [sliceChart_apply_NK2, hchart]
  refine ⟨?_, ?_⟩
  · rw [hx]
    exact ⟨y', rfl⟩
  · rw [hx, sliceHeight_sliceChart_NK2]
    have h1 : y'.1.2 = retainedSign_NK2 b * (1 + y.1.2) := rfl
    have h2 : retainedSign_NK2 b * (retainedSign_NK2 b * (1 + y.1.2)) - 1 = y.1.2 := by
      have := retainedSign_mul_self_NK2 b
      linear_combination (1 + y.1.2) * this
    rw [h1, h2]
    exact hy

theorem neckSlab_eq_height_NK2 (R : GeometricCutoffRecord H i p)
    (b : (H.event i).RetainedBoundaryIndex) {S : Set ℝ}
    (hS : S ⊆ Ioo (-((R.static b).delta)⁻¹ - 1) (((R.static b).delta)⁻¹ + 1)) :
    neckSlab_SG2 R b S = {x | x ∈ Set.range (R.backward b.1.1).sliceChart_NK ∧
      retainedSign_NK2 b * (R.backward b.1.1).sliceHeight_NK x - 1 ∈ S} := by
  refine (neckSlab_subset_height_NK2 R b S).antisymm ?_
  rintro _ ⟨⟨y', rfl⟩, hz⟩
  rw [sliceHeight_sliceChart_NK2] at hz
  have hmem : ((y'.1.1, retainedSign_NK2 b * y'.1.2 - 1) : NeckCylinder) ∈
      neckBuffer (R.static b).delta := hS hz
  refine ⟨⟨_, hmem⟩, hz, ?_⟩
  have hbuf := R.recenter_in_buffer b ⟨_, hmem⟩
  rw [R.recenter_chart b ⟨_, hmem⟩ hbuf, sliceChart_apply_NK2]
  have key : ∀ w : neckBuffer (R.delta b.1.1), w.1 = y'.1 →
      ((R.neck b.1.1).chart w).1 = ((R.neck b.1.1).chart y').1 := fun w hw => by
    rw [Subtype.ext hw]
  refine key _ (Prod.ext rfl ?_)
  have := retainedSign_mul_self_NK2 b
  change retainedSign_NK2 b * (1 + (retainedSign_NK2 b * y'.1.2 - 1)) = y'.1.2
  linear_combination y'.1.2 * this

theorem neckSlab_subset_center_band_NK2 (R : GeometricCutoffRecord H i p)
    (b : (H.event i).RetainedBoundaryIndex) {S : Set ℝ} {m w : ℝ}
    (hSm : ∀ z ∈ S, |z - m| < w) :
    neckSlab_SG2 R b S ⊆ {x | x ∈ Set.range (R.backward b.1.1).sliceChart_NK ∧
      |(R.backward b.1.1).sliceHeight_NK x - retainedSign_NK2 b * (1 + m)| < w} := by
  intro x hx
  obtain ⟨hr, hz⟩ := neckSlab_subset_height_NK2 R b S hx
  refine ⟨hr, ?_⟩
  have h1 := hSm _ hz
  have h2 : (R.backward b.1.1).sliceHeight_NK x - retainedSign_NK2 b * (1 + m) =
      retainedSign_NK2 b * (retainedSign_NK2 b * (R.backward b.1.1).sliceHeight_NK x - 1 - m) := by
    have := retainedSign_mul_self_NK2 b
    linear_combination (-(R.backward b.1.1).sliceHeight_NK x) * this
  rw [h2, abs_mul, abs_retainedSign_NK2, one_mul]
  exact h1

theorem neckSlab_fifty_height_NK2 (R : GeometricCutoffRecord H i p)
    (b : (H.event i).RetainedBoundaryIndex) {x : (H.stage i.castSucc).Carrier}
    (hx : x ∈ neckSlab_SG2 R b {50}) :
    x ∈ Set.range (R.backward b.1.1).sliceChart_NK ∧
      (R.backward b.1.1).sliceHeight_NK x = retainedSign_NK2 b * 51 := by
  obtain ⟨hr, hz⟩ := neckSlab_subset_height_NK2 R b {50} hx
  refine ⟨hr, ?_⟩
  have h50 : retainedSign_NK2 b * (R.backward b.1.1).sliceHeight_NK x - 1 = 50 := hz
  have := retainedSign_mul_self_NK2 b
  linear_combination retainedSign_NK2 b * h50 - (R.backward b.1.1).sliceHeight_NK x * this

end Shift

end DifferentialGeometry.RicciFlow.LongTime

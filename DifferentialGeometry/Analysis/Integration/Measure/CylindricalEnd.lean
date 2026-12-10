module

public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Order.Compact
public import DifferentialGeometry.Topology.Ends.CylindricalCore

public section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Topology.IsClosedEmbedding

variable {C X : Type*} [TopologicalSpace C] [TopologicalSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

theorem tendsto_measure_image_cylinder_tail
    {e : C × Ici (0 : ℝ) → X} (he : IsClosedEmbedding e)
    (μ : Measure X) (hfinite : μ (range e) ≠ ∞) :
    Tendsto (fun R : ℝ => μ (e '' {p | R ≤ p.2.val})) atTop (𝓝 0) := by
  let S (R : ℝ) : Set X := e '' {p | R ≤ p.2.val}
  have hmeas (R : ℝ) : MeasurableSet (S R) :=
    (he.isClosedMap _ (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd))).measurableSet
  have hanti : Antitone S := by
    intro R T hRT
    exact image_mono (fun p hp => hRT.trans hp)
  have hinter : (⋂ R : ℝ, S R) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨p, hp, hpx⟩ := mem_iInter.mp hx 0
    obtain ⟨q, hq, hqx⟩ := mem_iInter.mp hx (p.2.val + 1)
    have hqp : q = p := he.injective (hqx.trans hpx.symm)
    rw [hqp] at hq
    change p.2.val + 1 ≤ p.2.val at hq
    linarith
  have hfin : μ (S 0) ≠ ∞ :=
    ne_top_of_le_ne_top hfinite (measure_mono (image_subset_range _ _))
  have ht := tendsto_measure_iInter_atTop (fun R => (hmeas R).nullMeasurableSet) hanti ⟨0, hfin⟩
  simpa only [hinter, measure_empty, Function.comp_def, S] using ht

end Topology.IsClosedEmbedding

section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Integration.Measure

theorem exists_pos_subset_cylindricalCore_measure_compl_lt
    {ι X : Type*} [Finite ι] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {C : ι → Type*} [∀ i, TopologicalSpace (C i)]
    (e : ∀ i, C i × Ici (0 : ℝ) → X)
    (he : ∀ i, _root_.Topology.IsClosedEmbedding (e i))
    (μ : Measure X) (hfinite : ∀ i, μ (range (e i)) ≠ ⊤)
    {B : Set X} (hB : IsCompact B) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ B ⊆ DifferentialGeometry.Topology.cylindricalCore e (fun _ => R) ∧
      μ ((DifferentialGeometry.Topology.cylindricalCore e (fun _ => R))ᶜ) < ε := by
  classical
  let _ := Fintype.ofFinite ι
  have hsum : Tendsto (fun R : ℝ => ∑ i, μ (e i '' {p | R ≤ p.2.val}))
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
      (fun i _ => (he i).tendsto_measure_image_cylinder_tail μ (hfinite i))
  have hheight (i : ι) : ∀ᶠ R : ℝ in atTop, ∀ p, e i p ∈ B → p.2.val ≤ R := by
    obtain ⟨b, hb⟩ := ((he i).isCompact_preimage hB).bddAbove_image
      (continuous_subtype_val.comp continuous_snd).continuousOn
    filter_upwards [eventually_ge_atTop b] with R hR
    intro p hp
    exact (hb ⟨p, hp, rfl⟩).trans hR
  obtain ⟨R, hR, hb, hm⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((eventually_all.mpr hheight).and (hsum.eventually (Iio_mem_nhds hε)))).exists
  refine ⟨R, hR, ?_, ?_⟩
  · intro x hx htail
    obtain ⟨i, p, hp, hpx⟩ := mem_iUnion.mp htail
    change R < p.2.val at hp
    exact hp.not_ge (hb i p (hpx.symm ▸ hx))
  · calc
      μ ((DifferentialGeometry.Topology.cylindricalCore e (fun _ => R))ᶜ) = μ (⋃ i, e i '' {p | R < p.2.val}) := by
        rw [DifferentialGeometry.Topology.cylindricalCore, compl_compl]
      _ ≤ ∑ i, μ (e i '' {p | R < p.2.val}) := measure_iUnion_fintype_le μ _
      _ ≤ ∑ i, μ (e i '' {p | R ≤ p.2.val}) :=
        Finset.sum_le_sum (fun i _ => measure_mono (image_mono (by
          intro p hp
          change R < p.2.val at hp
          change R ≤ p.2.val
          exact hp.le)))
      _ < ε := hm

end DifferentialGeometry.Analysis.Integration.Measure

end

end

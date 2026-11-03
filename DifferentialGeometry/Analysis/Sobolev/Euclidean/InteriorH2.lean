module

public import DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.WeakPartial
public import DifferentialGeometry.Analysis.Sobolev.Tools.DifferenceQuotient.LocalWeakLimit
public import DifferentialGeometry.Analysis.Sobolev.Tools.RestrictedDiffQuotLp

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Euclidean

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem memWkp_two_two_of_uniform_diffQuot_bound
    {Ω Ω'' : Set E}
    (hΩ : IsOpen Ω) (hΩ'' : IsOpen Ω'')
    (hcomp : IsCompact (closure Ω'')) (hsub : closure Ω'' ⊆ Ω)
    {u : E → ℝ} {u_i : Fin d → E → ℝ}
    (hu : DeGiorgi.MemW1p 2 u Ω)
    (hui : ∀ i, DeGiorgi.HasWeakPartialDeriv i (u_i i) u Ω)
    (hui_loc : ∀ i, LocallyIntegrable (u_i i) (volume.restrict Ω))
    {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hbd : ∃ M : Fin d → Fin d → ℝ,
      (∀ i j, 0 ≤ M i j) ∧
      ∀ i j h, 0 < |h| → |h| ≤ h₀ →
        eLpNorm (diffQuot j h (u_i i)) 2 (volume.restrict Ω'')
          ≤ ENNReal.ofReal (M i j)) :
    MemWkp 2 2 u Ω'' := by
  classical
  rcases hbd with ⟨M, hM_nn, hM_bound⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ :=
    hcomp.exists_cthickening_subset_open hΩ hsub
  set δ : ℝ := min h₀ δ₀ with hδ_def
  have hδ_pos : 0 < δ := lt_min hh₀ hδ₀_pos
  have hδ_le_h₀ : δ ≤ h₀ := min_le_left _ _
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_right _ _
  have hroom : Metric.cthickening δ (closure Ω'') ⊆ Ω :=
    (Metric.cthickening_mono hδ_le_δ₀ (closure Ω'')).trans hδ₀_sub
  let w : Fin d → E → ℝ := fun i => chosenWeakPartialOrZero 2 i u Ω
  have hw_weak : ∀ i, DeGiorgi.HasWeakPartialDeriv i (w i) u Ω :=
    fun i => chosenWeakPartialOrZero_isWeakPartial_of_mem hu i
  have hw_memLp : ∀ i, MemLp (w i) 2 (volume.restrict Ω) :=
    fun i => chosenWeakPartialOrZero_memLp_of_mem hu i
  have hw_eq : ∀ i, w i =ᵐ[volume.restrict Ω] u_i i := by
    intro i
    exact DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ (hw_weak i) (hui i)
      ((hw_memLp i).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
      (hui_loc i)
  have hsecond : ∀ i k, ∃ g : E → ℝ,
      MemLp g 2 (volume.restrict Ω'') ∧
      DeGiorgi.HasWeakPartialDeriv k g (w i) Ω'' ∧
      eLpNorm g 2 (volume.restrict Ω'') ≤ ENNReal.ofReal (M i k) := by
    intro i k
    have hbound : ∀ h : ℝ, 0 < |h| → |h| ≤ δ →
        eLpNorm (diffQuot k h (w i)) 2 (volume.restrict Ω'')
          ≤ ENNReal.ofReal (M i k) := by
      intro h hh_pos hh_le
      have hroom_q : Metric.cthickening |h| Ω'' ⊆ Ω := by
        refine (Metric.cthickening_subset_of_subset |h| subset_closure).trans ?_
        exact (Metric.cthickening_mono hh_le (closure Ω'')).trans hroom
      have heq := diffQuot_congr_ae_on (d := d) hΩ.measurableSet
        hΩ''.measurableSet k h hroom_q (hw_eq i)
      calc
        eLpNorm (diffQuot k h (w i)) 2 (volume.restrict Ω'')
            = eLpNorm (diffQuot k h (u_i i)) 2 (volume.restrict Ω'') :=
              eLpNorm_congr_ae heq
        _ ≤ ENNReal.ofReal (M i k) :=
          hM_bound i k h hh_pos (hh_le.trans hδ_le_h₀)
    exact hasWeakPartialDeriv_of_diffQuot_uniform_bound_local
      (d := d) hΩ hΩ'' hcomp hδ_pos hroom (hw_memLp i) k (hM_nn i k) hbound
  have hu_memLp : MemLp u 2 (volume.restrict Ω'') :=
    hu.1.mono_measure (Measure.restrict_mono_set volume (fun x hx => hsub (subset_closure hx)))
  have hw_memW1p : ∀ i, DeGiorgi.MemW1p 2 (w i) Ω'' := by
    intro i
    refine ⟨(hw_memLp i).mono_measure (Measure.restrict_mono_set volume (fun x hx => hsub (subset_closure hx))), ?_⟩
    intro k
    rcases hsecond i k with ⟨g, hg_memLp, hg_weak, _⟩
    exact ⟨g, hg_memLp, hg_weak⟩
  have hw_weak_Ω'' : ∀ i, DeGiorgi.HasWeakPartialDeriv i (w i) u Ω'' :=
    fun i => DeGiorgi.HasWeakPartialDeriv.restrict hΩ''
      (fun x hx => hsub (subset_closure hx)) (hw_weak i)
  exact memWkp_two_of_hasWeakPartialDeriv (d := d) (p := 2)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ'' hu_memLp hw_memW1p hw_weak_Ω''

end Euclidean
end Sobolev
end Analysis
end DifferentialGeometry

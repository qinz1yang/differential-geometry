module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import DifferentialGeometry.Analysis.Calculus.ParametricIntegral

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Topology ContDiff Convolution

namespace DifferentialGeometry.Analysis

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem contDiffOn_planeIntegral_of_compact_support {n : ℕ∞}
    {f : P → ℂ → ℝ} {S : Set P} {K : Set ℂ} (hS : IsOpen S) (hK : IsCompact K)
    (hzero : ∀ p, ∀ w, p ∈ S → w ∉ K → f p w = 0)
    (hf : ContDiffOn ℝ n (fun q : P × ℂ => f q.1 q.2) (S ×ˢ univ)) :
    ContDiffOn ℝ n (fun p => ∫ w : ℂ, f p w) S := by
  haveI : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_ne_top
  have h := DifferentialGeometry.Analysis.contDiffOn_integral_of_isCompact
    (V := P) (X := ℂ) (F := ℝ) (K := K) (Ω := S ×ˢ univ)
    (f := fun q : P × ℂ => f q.1 q.2) n hK (volume : Measure ℂ)
    hS (hS.prod isOpen_univ) (fun q hq => ⟨hq.1, mem_univ q.2⟩) hf
  refine h.congr ?_
  intro p hp
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun w hw => hzero p w hp hw)).symm

end DifferentialGeometry.Analysis

module

public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Basic
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Quadratic.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Calculus.Variation

open MeasureTheory Set

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {ι : Type*} [Fintype ι]

noncomputable def variationalForce
    (A : ι → ℝ → X →L[ℝ] X) (g : ι → ℝ → ℝ) (e : ι → X →L[ℝ] ℝ) (t : ℝ) (v : X) :
    X →L[ℝ] ℝ :=
  ∑ i, (inner ℝ (A i t v) v + g i t) • e i

omit [CompleteSpace X] in
theorem integrableOn_variationalForce_of_continuousOn
    {L : ℝ} (hL : 0 < L) (u : timeH1 X L)
    (A : ι → ℝ → X →L[ℝ] X) (g : ι → ℝ → ℝ) (e : ι → X →L[ℝ] ℝ)
    (hA : ∀ i, ContinuousOn (A i) (Icc 0 L))
    (hg : ∀ i, ContinuousOn (g i) (Icc 0 L)) :
    IntegrableOn (fun t => variationalForce A g e t (u.deriv t)) (Icc 0 L) volume := by
  have hterm : ∀ i : ι, IntegrableOn
      (fun t => (inner ℝ (A i t (u.deriv t)) (u.deriv t) + g i t) • e i)
      (Icc 0 L) volume := by
    intro i
    have hAmeas : AEStronglyMeasurable (A i) (timeMeasure L) := by
      simpa only [timeMeasure] using
        (hA i).aestronglyMeasurable measurableSet_Icc
    obtain ⟨C0, hC0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA i)
    let C : NNReal := ⟨max C0 0, le_max_right C0 0⟩
    have hC : ∀ᵐ t ∂timeMeasure L, ‖A i t‖ ≤ (C : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (hC0 t ht).trans (le_max_left C0 0)
    have hquad := timeQuad_int (A i) hAmeas C hC hL.le u.deriv
    have hquadOn : IntegrableOn
        (fun t => inner ℝ (A i t (u.deriv t)) (u.deriv t)) (Icc 0 L) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).1 hquad
    have hgOn : IntegrableOn (g i) (Icc 0 L) volume :=
      (hg i).integrableOn_Icc
    exact (hquadOn.add hgOn).smul_const (e i)
  change IntegrableOn (fun t => ∑ i, (inner ℝ (A i t (u.deriv t)) (u.deriv t) + g i t) • e i)
    (Icc 0 L) volume
  exact integrable_finsetSum Finset.univ (fun i _ => hterm i)

omit [CompleteSpace X] in
theorem integrableOn_variationalForce_of_contDiffOn
    {L : ℝ} (hL : 0 < L) (u : timeH1 X L)
    (A : ι → ℝ → X →L[ℝ] X) (g : ι → ℝ → ℝ) (e : ι → X →L[ℝ] ℝ)
    (hA : ∀ i, ContDiffOn ℝ 1 (A i) (Icc 0 L))
    (hg : ∀ i, ContDiffOn ℝ 1 (g i) (Icc 0 L)) :
    IntegrableOn (fun t => variationalForce A g e t (u.deriv t)) (Icc 0 L) volume :=
  integrableOn_variationalForce_of_continuousOn hL u A g e
    (fun i => (hA i).continuousOn) (fun i => (hg i).continuousOn)

end DifferentialGeometry.Analysis.Calculus.Variation

end

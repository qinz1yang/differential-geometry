module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import DifferentialGeometry.Analysis.Integration.Gaussian.VolumeTail
public import DifferentialGeometry.Analysis.Integration.GaussianVolumeBound

@[expose] public section

open DifferentialGeometry.Analysis.Integration

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Analysis.Integration

open MeasureTheory Set

private theorem radial_inner_annuli_cover {X : Type*} (d : X → ℝ)
    {r : ℝ} (hr : 0 < r) :
    {x | d x < r} ∪
      (⋃ j : ℕ, {x | r * ((j : ℝ) + 1) ≤ d x ∧ d x < r * ((j : ℝ) + 2)}) = univ := by
  ext x
  constructor
  · intro _
    trivial
  · intro _
    by_cases hx : d x < r
    · exact Or.inl hx
    · have hdr : r ≤ d x := le_of_not_gt hx
      have hratio : 1 ≤ d x / r := (le_div_iff₀ hr).mpr (by simpa using hdr)
      have hfloor : 1 ≤ ⌊d x / r⌋₊ := (Nat.one_le_floor_iff _).mpr hratio
      let j : ℕ := ⌊d x / r⌋₊ - 1
      have hj : (j : ℝ) + 1 = (⌊d x / r⌋₊ : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hfloor
      have hlower : r * ((j : ℝ) + 1) ≤ d x := by
        rw [hj, mul_comm]
        exact (le_div_iff₀ hr).mp (Nat.floor_le (by linarith))
      have hupper : d x < r * ((j : ℝ) + 2) := by
        calc
          d x < ((⌊d x / r⌋₊ : ℝ) + 1) * r :=
            (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (d x / r))
          _ = r * ((j : ℝ) + 2) := by rw [← hj]; ring
      exact Or.inr (mem_iUnion.mpr ⟨j, hlower, hupper⟩)

theorem radial_lintegral_le_inner_add_annuli
    {X : Type*} [MeasurableSpace X] (mu : Measure X) (d : X → ℝ)
    {r : ℝ} (hr : 0 < r) (f : X → ENNReal) (inner : ENNReal) (annular : ℕ → ENNReal)
    (hinner : ∀ x, d x < r → f x ≤ inner)
    (hannular : ∀ j : ℕ, ∀ x, r * ((j : ℝ) + 1) ≤ d x →
      d x < r * ((j : ℝ) + 2) → f x ≤ annular j) :
    (∫⁻ x, f x ∂mu) ≤ inner * mu {x | d x < r} +
      ∑' j : ℕ, annular j * mu {x | r * ((j : ℝ) + 1) ≤ d x ∧
        d x < r * ((j : ℝ) + 2)} := by
  let A : ℕ → Set X := fun j =>
    {x | r * ((j : ℝ) + 1) ≤ d x ∧ d x < r * ((j : ℝ) + 2)}
  have hfirst : (∫⁻ x in {x | d x < r}, f x ∂mu) ≤ inner * mu {x | d x < r} := by
    have h := setLIntegral_mono (μ := mu) (s := {x | d x < r}) measurable_const hinner
    simpa only [lintegral_const, Measure.restrict_apply_univ] using h
  have hshell (j : ℕ) : (∫⁻ x in A j, f x ∂mu) ≤ annular j * mu (A j) := by
    have h := setLIntegral_mono (μ := mu) (s := A j) measurable_const
      (fun x hx => hannular j x hx.1 hx.2)
    simpa only [lintegral_const, Measure.restrict_apply_univ] using h
  calc
    (∫⁻ x, f x ∂mu) = ∫⁻ x in {x | d x < r} ∪ ⋃ j, A j, f x ∂mu := by
      rw [radial_inner_annuli_cover d hr, Measure.restrict_univ]
    _ ≤ (∫⁻ x in {x | d x < r}, f x ∂mu) + ∫⁻ x in ⋃ j, A j, f x ∂mu :=
      lintegral_union_le f _ _
    _ ≤ inner * mu {x | d x < r} + ∑' j, annular j * mu (A j) :=
      add_le_add hfirst ((lintegral_iUnion_le A f).trans (ENNReal.tsum_le_tsum hshell))

theorem gaussian_lintegral_le_inner_add_cubic_tail
    {X : Type*} [MeasurableSpace X] (mu : Measure X) (d ell : X → ℝ)
    {r theta A B v W : ℝ} (hr : 0 < r) (htheta : 0 < theta)
    (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hnonneg : ∀ x, 0 ≤ ell x)
    (hcoercive : ∀ x, collapsedVolumeChi * (d x) ^ 2 / (theta * r ^ 2) - B ≤ ell x)
    (hinnerVolume : mu {x | d x < r} ≤ ENNReal.ofReal (v * r ^ 3))
    (houterVolume : ∀ j : ℕ,
      mu {x | d x < r * ((j : ℝ) + 2)} ≤ ENNReal.ofReal (W * ((j : ℝ) + 2) ^ 3 * r ^ 3)) :
    (∫⁻ x, ENNReal.ofReal (A * Real.exp (-ell x)) ∂mu) ≤
      ENNReal.ofReal (A * v * r ^ 3) +
        ENNReal.ofReal (A * Real.exp B * W * r ^ 3 *
          ∑' j : ℕ, ((j : ℝ) + 2) ^ 3 *
            Real.exp (-collapsedVolumeChi * ((j : ℝ) + 1) ^ 2 / theta)) := by
  exact DifferentialGeometry.Analysis.lintegral_exp_le_of_quadratic_coercivity_and_cubic_volume
    (c := collapsedVolumeChi) mu d ell hr htheta collapsedVolumeChi_pos hA hW
    hnonneg hcoercive hinnerVolume houterVolume

end DifferentialGeometry.Analysis.Integration

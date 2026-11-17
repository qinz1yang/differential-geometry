module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import DifferentialGeometry.Topology.Maps.ProperRestriction
public import DifferentialGeometry.Topology.Compactness.FiniteWitness

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry.Topology

theorem isProperMap_circleHeight_upper :
    IsProperMap (fun x : ↥((fun z : Circle => (z : ℂ).re) ⁻¹' Ioo (-1 : ℝ) 1 ∩
        {z : Circle | 0 ≤ (z : ℂ).im}) => (⟨(x.1 : ℂ).re, x.2.1⟩ : Ioo (-1 : ℝ) 1)) := by
  have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  exact @Topology.isProperMap_restrictPreimage_inter_isClosed Circle ℝ _ Circle.instCompactSpace _ _
    (fun z : Circle => (z : ℂ).re) (Complex.continuous_re.comp hc) (Ioo (-1 : ℝ) 1)
    {z : Circle | 0 ≤ (z : ℂ).im} (isClosed_le continuous_const (Complex.continuous_im.comp hc))

theorem isCompact_circle_axis_points :
    IsCompact {z : Circle | (z : ℂ).re = 0 ∧ |(z : ℂ).im| < 2} := by
  apply DifferentialGeometry.Topology.isCompact_of_finite_strict_witness (M := Circle) (ι := Unit)
    isClosed_univ (subset_univ _)
    (fun _ (z : Circle) => (z : ℂ).re) (fun _ (z : Circle) => (z : ℂ).im)
    (fun _ => Complex.continuous_re.comp
      (continuous_subtype_val : Continuous fun z : Circle => (z : ℂ)))
    (fun _ => Complex.continuous_im.comp
      (continuous_subtype_val : Continuous fun z : Circle => (z : ℂ))) (fun _ => 0) (fun _ => 2)
  · rintro z ⟨h1, h2⟩
    exact ⟨(), h1, h2⟩
  · intro z _ _ h1 _
    refine ⟨h1, ?_⟩
    have hz := Complex.abs_im_le_norm (z : ℂ)
    rw [Circle.norm_coe] at hz
    linarith only [hz]

end DifferentialGeometry.Topology

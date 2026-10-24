import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import DifferentialGeometry.Analysis.Integration.Lp.Cutoff
import DifferentialGeometry.Analysis.Integration.Lp.CutoffMemLp

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

theorem memLp_parabolic_cutoff_derivatives
    {Ω : Set E} {μ : Measure E} {u dtU du d2u η : E → ℝ} {p : ℝ≥0∞}
    (hu : MemLp u p (μ.restrict Ω))
    (hdtU : MemLp dtU p (μ.restrict Ω))
    (hdu : MemLp du p (μ.restrict Ω))
    (hd2u : MemLp d2u p (μ.restrict Ω))
    (et ex : E) (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ω) :
    let v := fun x => η x * u x
    let vt := fun x => η x * dtU x + fderiv ℝ η x et * u x
    let vx := fun x => η x * du x + fderiv ℝ η x ex * u x
    let vxx := fun x => η x * d2u x + 2 * fderiv ℝ η x ex * du x +
      fderiv ℝ (fun y => fderiv ℝ η y ex) x ex * u x
    MemLp v p μ ∧ MemLp vt p μ ∧ MemLp vx p μ ∧ MemLp vxx p μ := by
  dsimp only
  exact DifferentialGeometry.Analysis.memLp_cutoff_derivatives
    hu hdtU hdu hd2u et ex hη hηc hηs

theorem memLp_nondivergence_cutoff
    {Ω : Set E} {μ : Measure E} {u dtU du d2u a f η : E → ℝ} {p : ℝ≥0∞}
    (hu : MemLp u p (μ.restrict Ω))
    (hdtU : MemLp dtU p (μ.restrict Ω))
    (hdu : MemLp du p (μ.restrict Ω))
    (hd2u : MemLp d2u p (μ.restrict Ω))
    (hf : MemLp f p (μ.restrict Ω))
    (ha : MemLp a ∞ (μ.restrict Ω))
    (et ex : E) (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ω) :
    let v := fun x => η x * u x
    let vt := fun x => η x * dtU x + fderiv ℝ η x et * u x
    let vx := fun x => η x * du x + fderiv ℝ η x ex * u x
    let vxx := fun x => η x * d2u x + 2 * fderiv ℝ η x ex * du x +
      fderiv ℝ (fun y => fderiv ℝ η y ex) x ex * u x
    let residual := fun x => η x * f x + fderiv ℝ η x et * u x -
      a x * (2 * fderiv ℝ η x ex * du x +
        fderiv ℝ (fun y => fderiv ℝ η y ex) x ex * u x)
    MemLp v p μ ∧ MemLp vt p μ ∧ MemLp vx p μ ∧
      MemLp vxx p μ ∧ MemLp residual p μ := by
  dsimp only
  obtain ⟨hv, hvt, hvx, hvxx⟩ :=
    memLp_parabolic_cutoff_derivatives hu hdtU hdu hd2u et ex hη hηc hηs
  have hz : MemLp (0 : E → ℝ) p (μ.restrict Ω) := MemLp.zero
  obtain ⟨hcutf, -, -, -⟩ :=
    DifferentialGeometry.Analysis.memLp_cutoff_derivatives
      hf hz hz hz et ex hη hηc hηs
  obtain ⟨-, htime, -, -⟩ :=
    DifferentialGeometry.Analysis.memLp_cutoff_derivatives
      hu hz hz hz et ex hη hηc hηs
  obtain ⟨-, -, -, hbracket⟩ :=
    DifferentialGeometry.Analysis.memLp_cutoff_derivatives
      (ha.fun_mul hu) hz (ha.fun_mul hdu) hz et ex hη hηc hηs
  refine ⟨hv, hvt, hvx, hvxx, ?_⟩
  have hres := (hcutf.add htime).sub hbracket
  convert hres using 1
  ext x
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

end DifferentialGeometry.Analysis.Parabolic

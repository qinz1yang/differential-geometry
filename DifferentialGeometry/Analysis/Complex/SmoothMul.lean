module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis

theorem Complex.contMDiff_mul_prod :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ (fun y : ℂ × ℂ => y.1 * y.2) :=
  (contDiff_fst.mul contDiff_snd).contMDiff

end DifferentialGeometry.Analysis

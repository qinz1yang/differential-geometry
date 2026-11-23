module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.TangentCone.Prod

@[expose] public section

noncomputable section

open Function
open scoped ContDiff

namespace DifferentialGeometry.Analysis

variable {T K F : Type*} [TopologicalSpace T] [TopologicalSpace K]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem continuous_deriv_affine_family {f g : K × ℝ → F} {a : T → ℝ}
    (hf : ∀ k, Differentiable ℝ (fun t => f (k, t)))
    (hg : ∀ k, Differentiable ℝ (fun t => g (k, t))) (ha : Continuous a)
    (hdf : Continuous (fun p : K × ℝ => deriv (fun t => f (p.1, t)) p.2))
    (hdg : Continuous (fun p : K × ℝ => deriv (fun t => g (p.1, t)) p.2)) :
    Continuous (fun p : (T × K) × ℝ =>
      deriv (fun t => f (p.1.2, t) + a p.1.1 • (g (p.1.2, t) - f (p.1.2, t))) p.2) := by
  have hproj : Continuous (fun p : (T × K) × ℝ => (p.1.2, p.2)) :=
    (continuous_snd.comp continuous_fst).prodMk continuous_snd
  exact ((hdf.comp hproj).add ((ha.comp (continuous_fst.comp continuous_fst)).smul
    ((hdg.comp hproj).sub (hdf.comp hproj)))).congr fun p =>
      (((hf p.1.2 p.2).hasDerivAt.add
        (((hg p.1.2 p.2).hasDerivAt.sub (hf p.1.2 p.2).hasDerivAt).const_smul
          (a p.1.1))).deriv).symm

end DifferentialGeometry.Analysis

module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis

variable {γ : ℝ → ℝ × ℝ} {γ' : ℝ × ℝ} {t : ℝ}

theorem HasDerivAt.fst_comp (h : HasDerivAt γ γ' t) :
    HasDerivAt (fun u => (γ u).1) γ'.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

theorem HasDerivAt.snd_comp (h : HasDerivAt γ γ' t) :
    HasDerivAt (fun u => (γ u).2) γ'.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

theorem Diffeomorph.hasDerivAt_prod_fst (Φ : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) (y t : ℝ) :
    HasDerivAt (fun u => Φ (u, y)) (fderiv ℝ Φ (t, y) (1, 0)) t := by
  have h1 : ContDiff ℝ ∞ Φ := contMDiff_iff_contDiff.mp Φ.contMDiff
  have hc : HasDerivAt (fun u : ℝ => ((u, y) : ℝ × ℝ)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  exact (h1.differentiable (by simp) (t, y)).hasFDerivAt.comp_hasDerivAt t hc

theorem Diffeomorph.hasDerivAt_prod_snd (Φ : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) (x w : ℝ) :
    HasDerivAt (fun u => Φ (x, u)) (fderiv ℝ Φ (x, w) (0, 1)) w := by
  have h1 : ContDiff ℝ ∞ Φ := contMDiff_iff_contDiff.mp Φ.contMDiff
  have hc : HasDerivAt (fun u : ℝ => ((x, u) : ℝ × ℝ)) (0, 1) w :=
    (hasDerivAt_const w x).prodMk (hasDerivAt_id w)
  exact (h1.differentiable (by simp) (x, w)).hasFDerivAt.comp_hasDerivAt w hc

end DifferentialGeometry.Analysis

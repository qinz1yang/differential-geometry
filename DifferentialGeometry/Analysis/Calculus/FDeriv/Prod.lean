module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Prod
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
end
section ProdGraph

noncomputable section

open Set
open scoped Topology

namespace DifferentialGeometry
namespace Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem injective_fderiv_prod_mk_fst {g : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g p) :
    Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => (q.1, g q)) p) ↔
      fderiv ℝ g p (0, 1) ≠ 0 := by
  have hD : fderiv ℝ (fun q : ℝ × ℝ => (q.1, g q)) p =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ g p) :=
    (hasFDerivAt_fst.prodMk hg.hasFDerivAt).fderiv
  constructor
  · intro hinj hzero
    have hL : (fderiv ℝ (fun q : ℝ × ℝ => (q.1, g q)) p) (0 : ℝ × ℝ) =
        (fderiv ℝ (fun q : ℝ × ℝ => (q.1, g q)) p) (0, 1) := by
      rw [hD]
      simp [hzero]
    have hEq : (0 : ℝ × ℝ) = (0, 1) := hinj hL
    have hbad : (1 : ℝ) = 0 := by simpa using congrArg Prod.snd hEq
    norm_num at hbad
  · intro hne u v huv
    have h0 : ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ g p)) (u - v) = 0 := by
      rw [← hD]
      rw [map_sub, huv, sub_self]
    have hfirst : (u - v).1 = 0 := by
      simpa using congrArg Prod.fst h0
    have hsnd : fderiv ℝ g p (u - v) = 0 := by
      simpa using congrArg Prod.snd h0
    have hunit : u - v = (u.2 - v.2) • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp [hfirst]
    have hsm : (u.2 - v.2) • fderiv ℝ g p (0, 1) = 0 := by
      rw [← map_smul, ← hunit, hsnd]
    have hsecond : u.2 = v.2 := by
      have := (smul_eq_zero.mp hsm).resolve_right hne
      linarith
    exact sub_eq_zero.mp (Prod.ext hfirst (sub_eq_zero.mpr hsecond))

end Analysis
end DifferentialGeometry
end
end ProdGraph

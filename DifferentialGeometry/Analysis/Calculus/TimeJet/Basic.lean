module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Data.Set.Prod

@[expose] public section

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis.Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem derivWithin_time_eq_fderivWithin
    {f : ℝ × E → F} {J : Set ℝ} {V : Set E}
    (hJ : UniqueDiffOn ℝ J) (hf : ContDiffOn ℝ ∞ f (J ×ˢ V))
    {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ V) :
    derivWithin (fun s => f (s, x)) J t =
      fderivWithin ℝ f (J ×ˢ V) (t, x) (1, 0) := by
  have hd := (hf.differentiableOn (by simp) (t, x) ⟨ht, hx⟩).hasFDerivWithinAt
  have hparam : HasDerivWithinAt (fun s : ℝ => (s, x)) (1, 0) J t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)).hasDerivWithinAt
  have hmaps : MapsTo (fun s : ℝ => (s, x)) J (J ×ˢ V) := fun _ hs => ⟨hs, hx⟩
  exact (hd.comp_hasDerivWithinAt t hparam hmaps).derivWithin (hJ t ht)

theorem contDiffOn_iteratedDerivWithin_time
    {f : ℝ × E → F} {J : Set ℝ} {V : Set E}
    (hJ : UniqueDiffOn ℝ J) (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f (J ×ˢ V)) (k : ℕ) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × E => iteratedDerivWithin k (fun s => f (s, q.2)) J q.1)
      (J ×ˢ V) := by
  induction k with
  | zero => simpa only [iteratedDerivWithin_zero] using hf
  | succ k hk =>
    have hd := (hk.fderivWithin (hJ.prod hV.uniqueDiffOn) (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := (1, (0 : E))))
    apply hd.congr
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    rw [iteratedDerivWithin_succ]
    exact derivWithin_time_eq_fderivWithin hJ hk ht hx

end DifferentialGeometry.Analysis.Calculus

end

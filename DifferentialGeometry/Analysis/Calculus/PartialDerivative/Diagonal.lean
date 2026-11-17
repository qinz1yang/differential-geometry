module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

noncomputable section

open scoped Topology

namespace DifferentialGeometry.Analysis

lemma hasDerivWithinAt_diag {F : ℝ × ℝ → ℝ} {F' : (ℝ × ℝ) →L[ℝ] ℝ}
    {a b : ℝ} {J : Set ℝ} {t : ℝ}
    (hF : HasFDerivWithinAt F F' (J ×ˢ J) (t, t))
    (ha : HasDerivWithinAt (fun s => F (s, t)) a J t)
    (hb : HasDerivWithinAt (fun s => F (t, s)) b J t)
    (ht : t ∈ J) (huniq : UniqueDiffWithinAt ℝ J t) :
    HasDerivWithinAt (fun s => F (s, s)) (a + b) J t := by
  have hφ1 : HasDerivWithinAt (fun s : ℝ => (s, t)) ((1, 0) : ℝ × ℝ) J t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t t)).hasDerivWithinAt
  have h1 : HasDerivWithinAt (fun s => F (s, t)) (F' (1, 0)) J t :=
    hF.comp_hasDerivWithinAt (f := fun s : ℝ => (s, t)) (x := t) hφ1 (fun s hs => ⟨hs, ht⟩)
  have he1 : F' (1, 0) = a := (h1.derivWithin huniq).symm.trans (ha.derivWithin huniq)
  have hφ2 : HasDerivWithinAt (fun s : ℝ => (t, s)) ((0, 1) : ℝ × ℝ) J t :=
    ((hasDerivAt_const t t).prodMk (hasDerivAt_id t)).hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun s => F (t, s)) (F' (0, 1)) J t :=
    hF.comp_hasDerivWithinAt (f := fun s : ℝ => (t, s)) (x := t) hφ2 (fun s hs => ⟨ht, hs⟩)
  have he2 : F' (0, 1) = b := (h2.derivWithin huniq).symm.trans (hb.derivWithin huniq)
  have hφ : HasDerivWithinAt (fun s : ℝ => (s, s)) ((1, 1) : ℝ × ℝ) J t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_id t)).hasDerivWithinAt
  have hd : HasDerivWithinAt (fun s => F (s, s)) (F' (1, 1)) J t :=
    hF.comp_hasDerivWithinAt (f := fun s : ℝ => (s, s)) (x := t) hφ (fun s hs => ⟨hs, hs⟩)
  refine hd.congr_deriv ?_
  calc F' (1, 1) = F' ((1, 0) + (0, 1)) := by norm_num
    _ = F' (1, 0) + F' (0, 1) := map_add F' (1, 0) (0, 1)
    _ = a + b := by rw [he1, he2]

end DifferentialGeometry.Analysis

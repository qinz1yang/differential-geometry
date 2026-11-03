module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import DifferentialGeometry.Analysis.Calculus.SmoothExtension.JetGluing.Parametric

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace SmoothExtension

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiff_if_le_of_jet_match
    (fL fR : ℝ → F)
    (hL : ContDiffOn ℝ ∞ fL (Set.Iic (0 : ℝ))) (hR : ContDiffOn ℝ ∞ fR (Set.Ici (0 : ℝ)))
    (hjet : ∀ n : ℕ, iteratedDerivWithin n fL (Set.Iic 0) 0 = iteratedDerivWithin n fR (Set.Ici 0)
      0) :
    ContDiff ℝ ∞ (fun t => if t ≤ 0 then fL t else fR t) := by
  have hL' : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => fL q.1)
      (Set.Iic (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) := by
    simpa only [Function.comp_def] using
      hL.comp contDiffOn_fst (fun q hq => hq.1)
  have hR' : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => fR q.1)
      (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) := by
    simpa only [Function.comp_def] using
      hR.comp contDiffOn_fst (fun q hq => hq.1)
  have hjet' : ∀ (i : ℕ), ∀ w ∈ (Set.univ : Set ℝ),
      iteratedDerivWithin i (fun t => (fun q : ℝ × ℝ => fL q.1) (t, w))
          (Set.Iic 0) 0 =
        iteratedDerivWithin i (fun t => (fun q : ℝ × ℝ => fR q.1) (t, w))
          (Set.Ici 0) 0 := by
    intro i w _
    simpa only using hjet i
  have h := contDiffOn_glue_of_jet_param (E := ℝ) (V := (Set.univ : Set ℝ)) isOpen_univ
    (fun q : ℝ × ℝ => fL q.1) (fun q : ℝ × ℝ => fR q.1) hL' hR' hjet'
  have hpath : ContDiffOn ℝ ∞ (fun t : ℝ => (t, (0 : ℝ))) Set.univ :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  have hcomp := h.comp hpath (fun t _ => ⟨Set.mem_univ _, Set.mem_univ _⟩)
  simpa only [Function.comp_def, contDiffOn_univ] using hcomp

end SmoothExtension
end Analysis
end DifferentialGeometry

end

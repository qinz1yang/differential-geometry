module

public import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.BoundaryFaithfulness

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Hyperbolic

open DifferentialGeometry.Hyperboloid

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem eq_of_boundaryHomeomorph_eq (hdim : 2 ≤ Module.rank ℝ E)
    {f g : Hyperboloid E ≃ᵢ Hyperboloid F}
    (hfg : boundaryHomeomorph f = boundaryHomeomorph g) : f = g := by
  have hb : boundaryHomeomorph (f.trans g.symm) =
      boundaryHomeomorph (IsometryEquiv.refl (Hyperboloid E)) := by
    rw [boundaryHomeomorph_trans, ← boundaryHomeomorph_symm, hfg, boundaryHomeomorph_refl]
    exact Homeomorph.self_trans_symm (boundaryHomeomorph g)
  have he := boundaryHomeomorph_injective hdim hb
  apply IsometryEquiv.ext
  intro x
  have hx := congrArg (fun k : Hyperboloid E ≃ᵢ Hyperboloid E => g (k x)) he
  change g (g.symm (f x)) = g x at hx
  simpa only [g.apply_symm_apply] using hx

end DifferentialGeometry.Geometry.Hyperbolic

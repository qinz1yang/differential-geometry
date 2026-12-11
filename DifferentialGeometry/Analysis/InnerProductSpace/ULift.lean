module

public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

noncomputable section

universe u v

namespace ULift

instance innerProductSpace {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] :
    InnerProductSpace ℝ (ULift.{v} E) where
  inner x y := inner ℝ x.down y.down
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner x.down
  conj_inner_symm x y := inner_conj_symm x.down y.down
  add_left x y z := inner_add_left x.down y.down z.down
  smul_left x y r := inner_smul_left x.down y.down r

end ULift

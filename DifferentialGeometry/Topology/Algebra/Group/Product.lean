module

public import Mathlib.Algebra.Group.Prod

@[expose] public section

set_option autoImplicit false

namespace MonoidHom

theorem prod_ext {M N P : Type*} [MulOneClass M] [MulOneClass N] [Monoid P]
    {f g : M × N →* P} (h1 : f.comp (MonoidHom.inl M N) = g.comp (MonoidHom.inl M N))
    (h2 : f.comp (MonoidHom.inr M N) = g.comp (MonoidHom.inr M N)) : f = g := by
  refine MonoidHom.ext fun x => ?_
  have hx : x = MonoidHom.inl M N x.1 * MonoidHom.inr M N x.2 := by simp
  rw [hx, map_mul, map_mul]
  exact congrArg₂ (· * ·) (DFunLike.congr_fun h1 x.1) (DFunLike.congr_fun h2 x.2)

end MonoidHom

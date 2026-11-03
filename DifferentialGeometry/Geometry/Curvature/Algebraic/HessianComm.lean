module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Abel

@[expose] public section

namespace DifferentialGeometry.Geometry.Curvature

theorem hessian_comm_eq
    {V R : Type*} [AddCommGroup R]
    (N : V → V → V → V → V → V → R)
    (hOut : ∀ u v a b c d, N u v a b c d = -N u v a b d c)
    (hIn : ∀ u v a b c d, N u v b a c d = -N u v a b c d)
    (hPair : ∀ u v a b c d, N u v a b c d = N u v c d a b)
    (hBianchi : ∀ v a x y z w, N v a x y z w + N v x y a z w + N v y a x z w = 0)
    (a b c d i : V) :
    -N a b i c d i - N a c i b d i + N a d i b c i +
          N b a i c d i + N b c i a d i - N b d i a c i =
      N i i a b c d +
        (N a b c i d i - N b a c i d i) +
        (N a i b c d i - N i a b c d i) -
        (N a i b d c i - N i a b d c i) -
        (N b i a c d i - N i b a c d i) +
        (N b i a d c i - N i b a d c i) := by
  linear_combination (norm := abel)
    -(hBianchi a b c i d i) +
      (hBianchi a b d i c i) +
      (hBianchi b a c i d i) -
      (hBianchi b a d i c i) +
      (hBianchi i a b c d i) +
      (hBianchi i a b d i c) -
      (hBianchi i c d i a b) -
      (hIn a b c i d i) +
      (hPair a b c i d i) +
      (hIn b a c i d i) -
      (hPair b a c i d i) -
      (hOut i a b d c i) -
      (hIn i b a c d i) +
      (hOut i b a d c i) -
      (hIn i b a d i c) -
      (hPair i c a b d i) -
      (hPair i d a b i c) -
      (hPair i i a b c d)

end DifferentialGeometry.Geometry.Curvature

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.Calculus

theorem hasDerivAt_bilin_self {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hsymm : ∀ u v, B u v = B v u)
    {G : ℝ → V} {G' : V} {t : ℝ} (hG : HasDerivAt G G' t) :
    HasDerivAt (fun s => B (G s) (G s)) (2 * B G' (G t)) t := by
  have hB := ContinuousLinearMap.hasFDerivAt_of_bilinear
    (B := B) (f := G) (g := G) hG.hasFDerivAt hG.hasFDerivAt
  let Gf : ℝ →L[ℝ] V := ContinuousLinearMap.toSpanSingleton ℝ G'
  have hGf1 : Gf 1 = G' := by
    simp [Gf]
  have hder : HasDerivAt (fun s => B (G s) (G s))
      ((B.precompR ℝ (G t) Gf + B.precompL ℝ Gf (G t)) 1) t :=
    hB.hasDerivAt
  have hval : ((B.precompR ℝ (G t) Gf + B.precompL ℝ Gf (G t)) 1) =
      2 * B G' (G t) := by
    rw [add_apply]
    have hr : (B.precompR ℝ (G t) Gf) 1 = B (G t) (Gf 1) := rfl
    have hl : (B.precompL ℝ Gf (G t)) 1 = B (Gf 1) (G t) := rfl
    rw [hr, hl, hGf1, hsymm (G t) G']
    ring
  rwa [hval] at hder

end DifferentialGeometry.Analysis.Calculus

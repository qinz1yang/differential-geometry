module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import DifferentialGeometry.Analysis.ODE.Regularity.FirstOrderSmoothness

@[expose] public section

namespace DifferentialGeometry

open Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiffOn_ode2
    {F : E × E → E} {y : ℝ → E} {J : Set ℝ} {V : Set (E × E)}
    (hJ : IsOpen J) (hF : ContDiffOn ℝ ∞ F V)
    (hmem : ∀ t ∈ J, (y t, deriv y t) ∈ V)
    (hy₁ : ∀ t ∈ J, HasDerivAt y (deriv y t) t)
    (hy₂ : ∀ t ∈ J, HasDerivAt (deriv y) (F (y t, deriv y t)) t)
    (n : ℕ) :
    ContDiffOn ℝ n y J ∧ ContDiffOn ℝ n (deriv y) J := by
  let z : ℝ → E × E := fun t => (y t, deriv y t)
  let v : ℝ → E × E → E × E := fun _ p => (p.2, F p)
  have hz : ∀ t ∈ J, HasDerivAt z (v t (z t)) t := by
    intro t ht
    exact (hy₁ t ht).prodMk (hy₂ t ht)
  have hmem : ∀ t ∈ J, (t, z t) ∈ (Set.univ : Set ℝ) ×ˢ V := by
    intro t ht
    exact ⟨Set.mem_univ t, hmem t ht⟩
  have hv : ∀ t ∈ J,
      ContDiffWithinAt ℝ ∞ (Function.uncurry v) ((Set.univ : Set ℝ) ×ˢ V) (t, z t) := by
    intro t ht
    have hFcomp : ContDiffWithinAt ℝ ∞
        (fun q : ℝ × (E × E) => F q.2) ((Set.univ : Set ℝ) ×ˢ V) (t, z t) := by
      simpa only [Function.comp_def] using
        (hF (z t) (hmem t ht).2).comp (t, z t) contDiffWithinAt_snd
          (fun q hq => hq.2)
    have hsnd : ContDiffWithinAt ℝ ∞
        (fun q : ℝ × (E × E) => q.2.2) ((Set.univ : Set ℝ) ×ˢ V) (t, z t) := by
      simpa only [Function.comp_apply] using
        (contDiffWithinAt_snd (E := ℝ) (F := E × E)
          (s := (Set.univ : Set ℝ) ×ˢ V) (p := (t, z t))).snd
    dsimp only [v, Function.uncurry]
    exact hsnd.prodMk hFcomp
  have hzsm : ContDiffOn ℝ ∞ z J :=
    DifferentialGeometry.Analysis.ODE.contDiffOn_infty_of_hasDerivAt_of_contDiffWithinAt
      hJ hmem hv hz
  have hzn : ContDiffOn ℝ n z J := contDiffOn_infty.mp hzsm n
  exact ⟨by simpa only [z] using hzn.fst, by simpa only [z] using hzn.snd⟩

theorem contDiffOn_infty_of_secondOrderODE
    {F : E × E → E} {y : ℝ → E} {J : Set ℝ} {V : Set (E × E)}
    (hJ : IsOpen J) (hF : ContDiffOn ℝ ∞ F V)
    (hmem : ∀ t ∈ J, (y t, deriv y t) ∈ V)
    (hy₁ : ∀ t ∈ J, HasDerivAt y (deriv y t) t)
    (hy₂ : ∀ t ∈ J, HasDerivAt (deriv y) (F (y t, deriv y t)) t) :
    ContDiffOn ℝ ∞ y J ∧ ContDiffOn ℝ ∞ (deriv y) J :=
  ⟨contDiffOn_infty.mpr fun n => (contDiffOn_ode2 hJ hF hmem hy₁ hy₂ n).1,
    contDiffOn_infty.mpr fun n => (contDiffOn_ode2 hJ hF hmem hy₁ hy₂ n).2⟩

end DifferentialGeometry

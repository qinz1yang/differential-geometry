module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

noncomputable section

open Filter

namespace DifferentialGeometry.Analysis

theorem fderiv_eq_of_upper_barriers {X : Type*} [NormedAddCommGroup X] [NormedSpace Real X]
    {f F G : X → Real} {x : X} (hf : DifferentiableAt Real f x)
    (hF : DifferentiableAt Real F x) (hG : DifferentiableAt Real G x)
    (hFup : f ≤ᶠ[nhds x] F) (hGup : f ≤ᶠ[nhds x] G)
    (hFx : F x = f x) (hGx : G x = f x) :
    fderiv Real F x = fderiv Real G x := by
  have hFmin : IsLocalMin (fun y ↦ F y - f y) x := by
    change ∀ᶠ y in nhds x, F x - f x ≤ F y - f y
    filter_upwards [hFup] with y hy
    rw [hFx, sub_self]
    exact sub_nonneg.mpr hy
  have hGmin : IsLocalMin (fun y ↦ G y - f y) x := by
    change ∀ᶠ y in nhds x, G x - f x ≤ G y - f y
    filter_upwards [hGup] with y hy
    rw [hGx, sub_self]
    exact sub_nonneg.mpr hy
  have hFzero := hFmin.fderiv_eq_zero
  have hGzero := hGmin.fderiv_eq_zero
  change fderiv Real (F - f) x = 0 at hFzero
  change fderiv Real (G - f) x = 0 at hGzero
  rw [fderiv_sub hF hf] at hFzero
  rw [fderiv_sub hG hf] at hGzero
  have hFzero' : fderiv Real F x - fderiv Real f x = 0 := hFzero
  have hGzero' : fderiv Real G x - fderiv Real f x = 0 := hGzero
  exact sub_eq_zero.mp hFzero' |>.trans (sub_eq_zero.mp hGzero').symm

theorem not_differentiableAt_of_upper_barriers
    {X : Type*} [NormedAddCommGroup X] [NormedSpace Real X]
    {f F G : X → Real} {x : X}
    (hF : DifferentiableAt Real F x) (hG : DifferentiableAt Real G x)
    (hFup : f ≤ᶠ[nhds x] F) (hGup : f ≤ᶠ[nhds x] G)
    (hFx : F x = f x) (hGx : G x = f x)
    (hne : fderiv Real F x ≠ fderiv Real G x) :
    ¬ DifferentiableAt Real f x := by
  intro hf
  exact hne (fderiv_eq_of_upper_barriers hf hF hG hFup hGup hFx hGx)

end DifferentialGeometry.Analysis

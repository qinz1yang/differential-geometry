/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bennett Chow, OpenAI
-/
module

public import DifferentialGeometry.Topology.Morse.RegularLevel.Sublevel

public section

set_option autoImplicit false

open Set
open scoped Manifold Topology

noncomputable section

namespace DifferentialGeometry.Topology.Manifold

variable {m : ℕ} {H : Type} [TopologicalSpace H]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ (Morse.MorseModel (m + 1)) H)

theorem manifoldSublevelBoundary_iff_mem_levelSet [I.Boundaryless]
    [IsManifold I (⊤ : WithTop ℕ∞) M]
    (f : M → ℝ) (a : ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg : ∀ x : M, f x = a → ¬ Morse.IsCriticalPointAt I f x)
    (x : Morse.SublevelSpace f a) :
    @ModelWithCorners.IsBoundaryPoint ℝ _ (Morse.MorseModel (m + 1)) _ _
      (Morse.MorseHalfSpace m) _ (Morse.morseModelWithCornersHalfSpace m)
      (Morse.SublevelSpace f a) _ (Morse.manifoldSublevelChartedSpace I f a hf hreg) x ↔
      f x.1 = a := by
  classical
  let _ : ChartedSpace (Morse.MorseHalfSpace m) (Morse.SublevelSpace f a) :=
    Morse.manifoldSublevelChartedSpace I f a hf hreg
  rw [@ModelWithCorners.isBoundaryPoint_iff ℝ _ (Morse.MorseModel (m + 1)) _ _
      (Morse.MorseHalfSpace m) _ (Morse.morseModelWithCornersHalfSpace m)
      (Morse.SublevelSpace f a) _ (Morse.manifoldSublevelChartedSpace I f a hf hreg)]
  rw [Morse.frontier_morseHalfSpace_range]
  constructor
  · intro hx
    by_contra hxne
    have hlt : f x.1 < a := lt_of_le_of_ne (show f x.1 ≤ a from x.2) hxne
    have hchart : chartAt (Morse.MorseHalfSpace m) x =
        Morse.manifoldSublevelInteriorChart I f a x hlt hf := by
      change (if h : f x.1 = a then Morse.manifoldSublevelBoundaryChart I f a x h hf hreg
        else Morse.manifoldSublevelInteriorChart I f a x
          (lt_of_le_of_ne (show f x.1 ≤ a from x.2) h) hf) =
        Morse.manifoldSublevelInteriorChart I f a x hlt hf
      rw [dite_eq_right hxne]
    change (chartAt (Morse.MorseHalfSpace m) x).extend
      (Morse.morseModelWithCornersHalfSpace m) x ∈
        {w : Morse.MorseModel (m + 1) | w (Fin.last m) = 0} at hx
    rw [hchart] at hx
    have hpos := Morse.manifoldSublevelInteriorChart_extend_last_pos I f a hf x hlt
    have hzero :
        (Morse.manifoldSublevelInteriorChart I f a x hlt hf).extend
          (Morse.morseModelWithCornersHalfSpace m) x (Fin.last m) = 0 := by
      change (Morse.manifoldSublevelInteriorChart I f a x hlt hf).extend
        (Morse.morseModelWithCornersHalfSpace m) x ∈
          {w : Morse.MorseModel (m + 1) | w (Fin.last m) = 0} at hx
      exact hx
    rw [OpenPartialHomeomorph.extend_coe] at hzero
    change (Morse.manifoldSublevelInteriorChart I f a x hlt hf x :
      Morse.MorseModel (m + 1)) (Fin.last m) = 0 at hzero
    linarith
  · intro hx
    have hchart : chartAt (Morse.MorseHalfSpace m) x =
        Morse.manifoldSublevelBoundaryChart I f a x hx hf hreg := by
      change (if h : f x.1 = a then Morse.manifoldSublevelBoundaryChart I f a x h hf hreg
        else Morse.manifoldSublevelInteriorChart I f a x
          (lt_of_le_of_ne (show f x.1 ≤ a from x.2) h) hf) =
        Morse.manifoldSublevelBoundaryChart I f a x hx hf hreg
      rw [dite_eq_left hx]
    change (chartAt (Morse.MorseHalfSpace m) x).extend
      (Morse.morseModelWithCornersHalfSpace m) x ∈
        {w : Morse.MorseModel (m + 1) | w (Fin.last m) = 0}
    rw [hchart]
    have hzero := Morse.manifoldSublevelBoundaryChart_extend_last_zero I f a hf hreg x hx
    change (Morse.manifoldSublevelBoundaryChart I f a x hx hf hreg x :
      Morse.MorseModel (m + 1)) (Fin.last m) = 0
    exact hzero

end DifferentialGeometry.Topology.Manifold

/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.PlanarDiskFamilyMove

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_isPLHomeomorphOn_map_disk_eqOn_compl
    {A B U : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsPLBall 2 A) (hB : IsPLBall 2 B)
    (hU : IsOpen U) (hc : IsPreconnected U) (hAU : A ⊆ U) (hBU : B ⊆ U) :
    ∃ h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      IsPLHomeomorphOn h univ univ ∧ EqOn h id Uᶜ ∧ h '' A = B := by
  obtain ⟨h, hh, hfix, hmatch⟩ :=
    exists_isPLHomeomorphOn_map_disk_family_eqOn_compl (ι := Unit)
      (A := fun _ => A) (B := fun _ => B) (fun _ => hA) (fun _ => hB) hU hc
      (fun _ => hAU) (fun _ => hBU)
      (by intro i j hij; exact (hij (Subsingleton.elim i j)).elim)
      (by intro i j hij; exact (hij (Subsingleton.elim i j)).elim)
  exact ⟨h, hh, hfix, hmatch ()⟩

end DifferentialGeometry.Topology.PiecewiseLinear

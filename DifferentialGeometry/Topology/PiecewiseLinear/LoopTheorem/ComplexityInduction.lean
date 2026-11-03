/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryBranchDescent
public import DifferentialGeometry.Topology.Combinatorics.WellFoundedDescent

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u v

namespace NormalSingularSetTriangulation

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM : Set M}

theorem nonempty_branch_of_complexity_ne_zero (T : NormalSingularSetTriangulation D BdM)
    (h : T.complexity ≠ 0) : Nonempty T.Branch := by
  rw [← not_isEmpty_iff]
  intro hempty
  let _ : Finite T.Branch := T.finite_branch
  have hclosed : T.closedBranchCount = 0 :=
    Finite.card_eq_zero_iff.mpr (Subtype.isEmpty_of_false fun c _ => hempty.false c)
  have hboundary : T.boundaryBranchCount = 0 :=
    Finite.card_eq_zero_iff.mpr (Subtype.isEmpty_of_false fun c _ => hempty.false c)
  exact h (Nat.add_eq_zero_iff.mpr ⟨hclosed, hboundary⟩)

end NormalSingularSetTriangulation

namespace NormalSingularCellData

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

theorem doublePointSet_eq_empty_of_complexity_eq_zero (hD : NormalSingularCellData D BdM B)
    (h : hD.singularSet.complexity = 0) : doublePointSet D D.domain = ∅ :=
  (doublePointSet_eq_empty_iff_injOn D D.domain).mpr (hD.complexity_eq_zero_iff.mp h)

theorem exists_complexity_eq_zero_of_descendingSurgery_of_motive
    (motive : ∀ D₀ : SingularTwoCell M, NormalSingularCellData D₀ BdM B → Prop)
    (step : ∀ (D₀ : SingularTwoCell M) (hD₀ : NormalSingularCellData D₀ BdM B),
      hD₀.singularSet.complexity ≠ 0 → motive D₀ hD₀ →
      ∃ S : hD₀.DescendingSurgery, motive S.cell S.normal)
    (hD : NormalSingularCellData D BdM B) (hmotive : motive D hD) :
    ∃ (D' : SingularTwoCell M) (hD' : NormalSingularCellData D' BdM B),
      hD'.singularSet.complexity = 0 ∧ D'.IsNonsingular ∧
      doublePointSet D' D'.domain = ∅ ∧ motive D' hD' := by
  let State := (D : SingularTwoCell M) × NormalSingularCellData D BdM B
  let measure : State → ℕ := fun p => p.2.singularSet.complexity
  obtain ⟨⟨D', hD'⟩, hzero, hmotive'⟩ :=
    Combinatorics.exists_measure_eq_zero_of_step measure (fun p => motive p.1 p.2)
      (fun p hne hp => by
        obtain ⟨S, hSmotive⟩ := step p.1 p.2 hne hp
        exact ⟨⟨S.cell, S.normal⟩, S.complexity_lt, hSmotive⟩)
      ⟨D, hD⟩ hmotive
  exact ⟨D', hD', hzero, hD'.complexity_eq_zero_iff.mp hzero,
    hD'.doublePointSet_eq_empty_of_complexity_eq_zero hzero, hmotive'⟩

theorem exists_complexity_eq_zero_of_descendingSurgery {X : Type v} [TopologicalSpace X]
    [PathConnectedSpace X] {x : X} {N : Subgroup (FundamentalGroup X x)} {ρ : X → M}
    (step : ∀ (D₀ : SingularTwoCell M) (hD₀ : NormalSingularCellData D₀ BdM B),
      hD₀.singularSet.complexity ≠ 0 →
      (∃ (e : loopCircle ≃ₜ frontier D₀.domain) (δ : freeLoop X),
        (∀ θ, ρ (δ θ) = D₀ (e θ)) ∧ ¬loopClassMeets δ x N) →
      ∃ (S : hD₀.DescendingSurgery) (e : loopCircle ≃ₜ frontier S.cell.domain)
        (δ : freeLoop X), (∀ θ, ρ (δ θ) = S.cell (e θ)) ∧ ¬loopClassMeets δ x N)
    (hD : NormalSingularCellData D BdM B)
    (hloop : ∃ (e : loopCircle ≃ₜ frontier D.domain) (δ : freeLoop X),
      (∀ θ, ρ (δ θ) = D (e θ)) ∧ ¬loopClassMeets δ x N) :
    ∃ (D' : SingularTwoCell M) (hD' : NormalSingularCellData D' BdM B),
      hD'.singularSet.complexity = 0 ∧
      ∃ (e : loopCircle ≃ₜ frontier D'.domain) (δ : freeLoop X),
        (∀ θ, ρ (δ θ) = D' (e θ)) ∧ ¬loopClassMeets δ x N := by
  obtain ⟨D', hD', hzero, -, -, hD'loop⟩ :=
    exists_complexity_eq_zero_of_descendingSurgery_of_motive
      (fun D₀ _ => ∃ (e : loopCircle ≃ₜ frontier D₀.domain) (δ : freeLoop X),
        (∀ θ, ρ (δ θ) = D₀ (e θ)) ∧ ¬loopClassMeets δ x N)
      (fun D₀ hD₀ hne hD₀loop => by
        obtain ⟨S, e, δ, hδ, hδN⟩ := step D₀ hD₀ hne hD₀loop
        exact ⟨S, e, δ, hδ, hδN⟩)
      hD hloop
  exact ⟨D', hD', hzero, hD'loop⟩

theorem exists_isNonsingular_of_descendingSurgery {X : Type v} [TopologicalSpace X]
    [PathConnectedSpace X] {x : X} {N : Subgroup (FundamentalGroup X x)} {ρ : X → M}
    (step : ∀ (D₀ : SingularTwoCell M) (hD₀ : NormalSingularCellData D₀ BdM B),
      hD₀.singularSet.complexity ≠ 0 →
      (∃ (e : loopCircle ≃ₜ frontier D₀.domain) (δ : freeLoop X),
        (∀ θ, ρ (δ θ) = D₀ (e θ)) ∧ ¬loopClassMeets δ x N) →
      ∃ (S : hD₀.DescendingSurgery) (e : loopCircle ≃ₜ frontier S.cell.domain)
        (δ : freeLoop X), (∀ θ, ρ (δ θ) = S.cell (e θ)) ∧ ¬loopClassMeets δ x N)
    (hD : NormalSingularCellData D BdM B)
    (hloop : ∃ (e : loopCircle ≃ₜ frontier D.domain) (δ : freeLoop X),
      (∀ θ, ρ (δ θ) = D (e θ)) ∧ ¬loopClassMeets δ x N) :
    ∃ (D' : SingularTwoCell M) (hD' : NormalSingularCellData D' BdM B),
      hD'.singularSet.complexity = 0 ∧ D'.IsNonsingular ∧
      doublePointSet D' D'.domain = ∅ ∧
      ∃ (e : loopCircle ≃ₜ frontier D'.domain) (δ : freeLoop X),
        (∀ θ, ρ (δ θ) = D' (e θ)) ∧ ¬loopClassMeets δ x N := by
  obtain ⟨D', hD', hzero, hD'loop⟩ :=
    exists_complexity_eq_zero_of_descendingSurgery step hD hloop
  exact ⟨D', hD', hzero, hD'.complexity_eq_zero_iff.mp hzero,
    hD'.doublePointSet_eq_empty_of_complexity_eq_zero hzero, hD'loop⟩

end NormalSingularCellData

end DifferentialGeometry.Topology.PiecewiseLinear

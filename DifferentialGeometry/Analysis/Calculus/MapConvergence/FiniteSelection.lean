module

public import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem mapCInfConvergence_finiteSelection
    {ι σ : Type*} [Fintype ι]
    {U : Set X} (hU : IsOpen U) (slot : ι → Option σ)
    {g : σ → ℕ → X → X} {ginf : σ → X → X}
    (hg : ∀ s, MapCInfConvergenceOnCompacts U (g s) (ginf s))
    (hgc : ∀ s k, ContDiffOn ℝ ∞ (g s k) U)
    (hginfc : ∀ s, ContDiffOn ℝ ∞ (ginf s) U) :
    MapCInfConvergenceOnCompacts U
      (fun k z i =>
        match slot i with
        | some s => g s k z
        | none => z)
      (fun z i =>
        match slot i with
        | some s => ginf s z
        | none => z) := by
  classical
  apply mapCInfConvergence_pi hU
  · intro i
    cases h : slot i with
    | none =>
        change MapCInfConvergenceOnCompacts U (fun (_ : ℕ) (y : X) => y) (fun y : X => y)
        exact mapCInfConvergence_const (U := U) (fun x : X => x)
    | some s =>
        change MapCInfConvergenceOnCompacts U (fun k y => g s k y) (fun y => ginf s y)
        exact hg s
  · intro i k
    cases h : slot i with
    | none =>
        change ContDiffOn ℝ ∞ (fun y : X => y) U
        exact contDiffOn_id
    | some s =>
        change ContDiffOn ℝ ∞ (g s k) U
        exact hgc s k
  · intro i
    cases h : slot i with
    | none =>
        change ContDiffOn ℝ ∞ (fun y : X => y) U
        exact contDiffOn_id
    | some s =>
        change ContDiffOn ℝ ∞ (ginf s) U
        exact hginfc s

theorem mapCInfConvergence_finiteSelection_id
    {ι σ : Type*} [Fintype ι]
    {U : Set X} (hU : IsOpen U) (slot : ι → Option σ)
    {g : σ → ℕ → X → X}
    (hg : ∀ s, MapCInfConvergenceOnCompacts U (g s) id)
    (hgc : ∀ s k, ContDiffOn ℝ ∞ (g s k) U) :
    MapCInfConvergenceOnCompacts U
      (fun k z i =>
        match slot i with
        | some s => g s k z
        | none => z)
      (fun z _ => z) := by
  classical
  apply (mapCInfConvergence_finiteSelection (U := U) (ginf := fun _ z => z)
    hU slot hg hgc (fun _ => contDiffOn_id)).congr hU
  · intro k
    exact Set.eqOn_refl _ _
  · intro z _hz
    funext i
    change (fun _ : ι => z) i =
      (match slot i with
      | some s => z
      | none => z)
    cases h : slot i <;> rfl

theorem mapCInfConvergence_finiteSelection_apply_id
    {ι σ : Type*}
    {U : Set X} (slot : ι → Option σ)
    {g : σ → ℕ → X → X}
    (hg : ∀ s, MapCInfConvergenceOnCompacts U (g s) id)
    (i : ι) :
    MapCInfConvergenceOnCompacts U
      (fun k z =>
        match slot i with
        | some s => g s k z
        | none => z) id := by
  classical
  cases h : slot i with
  | none =>
      change MapCInfConvergenceOnCompacts U (fun (_ : ℕ) (z : X) => z) (fun z : X => z)
      exact mapCInfConvergence_const (U := U) (fun x : X => x)
  | some s =>
      change MapCInfConvergenceOnCompacts U (g s) id
      exact hg s

theorem contDiffOn_finiteSelection_apply
    {ι σ : Type*}
    {U : Set X} (slot : ι → Option σ)
    {g : σ → X → X}
    (hg : ∀ s, ContDiffOn ℝ ∞ (g s) U)
    (i : ι) :
    ContDiffOn ℝ ∞
      (fun z =>
        match slot i with
        | some s => g s z
        | none => z) U := by
  classical
  cases h : slot i with
  | none =>
      change ContDiffOn ℝ ∞ (fun z : X => z) U
      exact contDiffOn_id
  | some s =>
      change ContDiffOn ℝ ∞ (g s) U
      exact hg s

end CheegerGromovCompactness
end DifferentialGeometry

module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.TwoParameter

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Filter Set _root_.Topology
open scoped ContDiff

theorem contDiffOn_cutoffInterpolation
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : Set X} {V : Set Y}
    {cut : Y → ℝ} {safe : Y → Y} {F : X → Y} {R : Y → X}
    (hcut : ContDiff ℝ ∞ cut) (hsafe : ContDiff ℝ ∞ safe)
    (hF : ContDiffOn ℝ ∞ F U) (hR : ContDiffOn ℝ ∞ R V)
    (hsafeV : MapsTo (fun x => safe (F x)) U V) :
    ContDiffOn ℝ ∞ (fun x => x + cut (F x) • (R (safe (F x)) - x)) U := by
  have hsafeF : ContDiffOn ℝ ∞ (fun x => safe (F x)) U :=
    hsafe.contDiffOn.comp hF (fun _ _ => Set.mem_univ _)
  have hback : ContDiffOn ℝ ∞ (fun x => R (safe (F x))) U := hR.comp hsafeF hsafeV
  exact contDiffOn_id.add
    ((hcut.contDiffOn.comp hF (fun _ _ => Set.mem_univ _)).smul
      (hback.sub contDiffOn_id))

theorem mapCInfConvergence_cutoffInterpolation
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ProperSpace Y]
    {U : Set X} {V : Set Y} (hU : IsOpen U) (hV : IsOpen V)
    {F : ℕ → X → Y} {Finf : X → Y} {R : ℕ → Y → X} {Rinf : Y → X}
    (hF : MapCInfConvergenceOnCompacts U F Finf)
    (hR : MapCInfConvergenceOnCompacts V R Rinf)
    (hFc : ∀ k, ContDiffOn ℝ ∞ (F k) U) (hFinfc : ContDiffOn ℝ ∞ Finf U)
    (hRc : ∀ l, ContDiffOn ℝ ∞ (R l) V) (hRinfc : ContDiffOn ℝ ∞ Rinf V)
    (cut : Y → ℝ) (safe : Y → Y) (hcut : ContDiff ℝ ∞ cut) (hsafe : ContDiff ℝ ∞ safe)
    (hsafeV : MapsTo safe Set.univ V)
    (hdiag : ∀ x ∈ U, x + cut (Finf x) • (Rinf (safe (Finf x)) - x) = x)
    (kn ln : ℕ → ℕ) (hkn : Tendsto kn atTop atTop) (hln : Tendsto ln atTop atTop) :
    MapCInfConvergenceOnCompacts U
      (fun m x => x + cut (F (kn m) x) • (R (ln m) (safe (F (kn m) x)) - x)) id := by
  let safeF : ℕ → X → Y := fun m x => safe (F (kn m) x)
  let safeFinf : X → Y := fun x => safe (Finf x)
  have hFk : MapCInfConvergenceOnCompacts U (fun m => F (kn m)) Finf :=
    hF.comp_tendsto_atTop hkn
  have hRl : MapCInfConvergenceOnCompacts V (fun m => R (ln m)) Rinf :=
    hR.comp_tendsto_atTop hln
  have hsafeF : MapCInfConvergenceOnCompacts U safeF safeFinf := by
    apply MapCInfConvergenceOnCompacts.comp hU isOpen_univ hFk
      (mapCInfConvergence_const (U := (Set.univ : Set Y)) safe)
      (fun m => hFc (kn m)) hFinfc
      (fun _ => hsafe.contDiffOn) hsafe.contDiffOn
    · exact fun _ _ => Set.mem_univ _
    · exact fun _ _ _ => Set.mem_univ _
  have hsafeFc : ∀ m, ContDiffOn ℝ ∞ (safeF m) U := by
    intro m
    exact hsafe.contDiffOn.comp (hFc (kn m)) (fun _ _ => Set.mem_univ _)
  have hsafeFinfc : ContDiffOn ℝ ∞ safeFinf U :=
    hsafe.contDiffOn.comp hFinfc (fun _ _ => Set.mem_univ _)
  have hsafeMap : MapsTo safeFinf U V := by
    intro x _hx
    exact hsafeV (Set.mem_univ (Finf x))
  have hsafeMapk : ∀ m, MapsTo (safeF m) U V := by
    intro m x _hx
    exact hsafeV (Set.mem_univ (F (kn m) x))
  let back : ℕ → X → X := fun m x => R (ln m) (safeF m x)
  let backInf : X → X := fun x => Rinf (safeFinf x)
  have hback : MapCInfConvergenceOnCompacts U back backInf := by
    exact MapCInfConvergenceOnCompacts.comp hU hV hsafeF hRl hsafeFc
      hsafeFinfc (fun m => hRc (ln m)) hRinfc hsafeMap hsafeMapk
  have hbackc : ∀ m, ContDiffOn ℝ ∞ (back m) U := by
    intro m
    exact (hRc (ln m)).comp (hsafeFc m) (hsafeMapk m)
  have hbackInfc : ContDiffOn ℝ ∞ backInf U := hRinfc.comp hsafeFinfc hsafeMap
  let targets : ℕ → X → Y × X := fun m x => (F (kn m) x, back m x)
  let targetsInf : X → Y × X := fun x => (Finf x, backInf x)
  have htargets : MapCInfConvergenceOnCompacts U targets targetsInf :=
    mapCInfConvergence_prodMk hU hFk hback (fun m => hFc (kn m)) hFinfc
      hbackc hbackInfc
  have htargetsc : ∀ m, ContDiffOn ℝ ∞ (targets m) U :=
    fun m => (hFc (kn m)).prodMk (hbackc m)
  have htargetsInfc : ContDiffOn ℝ ∞ targetsInf U := hFinfc.prodMk hbackInfc
  let outer : X × (Y × X) → X := fun q =>
    q.1 + cut q.2.1 • (q.2.2 - q.1)
  have houter : ContDiff ℝ ∞ outer := by fun_prop
  have hconv := mapCInfConvergenceOnCompacts_comp_prodMk_id
    (E' := X) (P := X) (Q := Y × X)
    hU (isOpen_univ : IsOpen (Set.univ : Set (X × (Y × X))))
    (mapCInfConvergence_const (U := U) (fun x : X => x)) htargets
    (fun _ => contDiffOn_id) contDiffOn_id htargetsc htargetsInfc
    houter.contDiffOn
    (fun _ _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _)
    (fun x hx => hdiag x hx)
  change MapCInfConvergenceOnCompacts U
    (fun m y => y + cut (F (kn m) y) •
      (R (ln m) (safe (F (kn m) y)) - y)) (fun y : X => y)
  simpa only [safeF, safeFinf, back, backInf, targets, targetsInf, outer] using hconv

end CheegerGromovCompactness
end DifferentialGeometry

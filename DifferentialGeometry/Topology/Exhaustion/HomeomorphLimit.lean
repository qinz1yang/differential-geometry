module

public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Homeomorph.Defs

@[expose] public section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

universe u

structure CompatibleHomeomorphExhaustion {X : Type u} [TopologicalSpace X]
    (D : CompactExhaustion X) where
  stage : ℕ → X ≃ₜ X
  image_core : ∀ i, stage i '' D i = D i
  eqOn_core : ∀ i, EqOn (stage (i + 1)) (stage i) (D i)

namespace CompatibleHomeomorphExhaustion

variable {X : Type u} [TopologicalSpace X] {D : CompactExhaustion X}

theorem eqOn_core_of_le (H : CompatibleHomeomorphExhaustion D) {i j : ℕ}
    (hij : i ≤ j) : EqOn (H.stage j) (H.stage i) (D i) := by
  induction j, hij using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ j hij ih =>
      intro x hx
      exact (H.eqOn_core j (D.subset hij hx)).trans (ih hx)

theorem image_stage_core_of_le (H : CompatibleHomeomorphExhaustion D) {i j : ℕ}
    (hij : i ≤ j) : H.stage j '' D i = D i := by
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    rw [H.eqOn_core_of_le hij hx]
    rw [← H.image_core i]
    exact ⟨x, hx, rfl⟩
  · intro y hy
    have hy' : y ∈ H.stage i '' D i := by
      rw [H.image_core i]
      exact hy
    obtain ⟨x, hx, rfl⟩ := hy'
    exact ⟨x, hx, H.eqOn_core_of_le hij hx⟩

noncomputable def limitMap (H : CompatibleHomeomorphExhaustion D) : X → X :=
  fun x => H.stage (D.find x) x

private theorem limitMap_eq_stage (H : CompatibleHomeomorphExhaustion D) {i : ℕ} {x : X}
    (hx : x ∈ D i) : H.limitMap x = H.stage i x :=
  (H.eqOn_core_of_le (D.mem_iff_find_le.mp hx) (D.mem_find x)).symm

private theorem image_limitMap_core (H : CompatibleHomeomorphExhaustion D) (i : ℕ) :
    H.limitMap '' D i = D i := by
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    rw [H.limitMap_eq_stage hx]
    rw [← H.image_core i]
    exact ⟨x, hx, rfl⟩
  · intro y hy
    have hy' : y ∈ H.stage i '' D i := by
      rw [H.image_core i]
      exact hy
    obtain ⟨x, hx, rfl⟩ := hy'
    exact ⟨x, hx, H.limitMap_eq_stage hx⟩

noncomputable def symm (H : CompatibleHomeomorphExhaustion D) :
    CompatibleHomeomorphExhaustion D where
  stage i := (H.stage i).symm
  image_core i := by
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      have hx' : x ∈ H.stage i '' D i := by
        rw [H.image_core i]
        exact hx
      obtain ⟨z, hz, hzx⟩ := hx'
      have hzy : z = (H.stage i).symm x := by
        apply (H.stage i).injective
        rw [hzx, (H.stage i).apply_symm_apply]
      exact hzy ▸ hz
    · intro y hy
      refine ⟨H.stage i y, ?_, (H.stage i).symm_apply_apply y⟩
      rw [← H.image_core i]
      exact ⟨y, hy, rfl⟩
  eqOn_core i := by
    intro y hy
    let x := (H.stage i).symm y
    have hx : x ∈ D i := by
      have hy' : y ∈ H.stage i '' D i := by
        rw [H.image_core i]
        exact hy
      obtain ⟨z, hz, hzy⟩ := hy'
      have hzx : z = x := by
        apply (H.stage i).injective
        rw [hzy, (H.stage i).apply_symm_apply]
      exact hzx ▸ hz
    have heq := H.eqOn_core i hx
    apply (H.stage (i + 1)).injective
    rw [(H.stage (i + 1)).apply_symm_apply]
    simpa only [x, (H.stage i).apply_symm_apply] using heq.symm

theorem symm_limitMap_leftInverse (H : CompatibleHomeomorphExhaustion D) :
    Function.LeftInverse H.symm.limitMap H.limitMap := by
  intro x
  rw [H.limitMap_eq_stage (D.mem_find x)]
  have himage : H.stage (D.find x) x ∈ D (D.find x) := by
    rw [← H.image_core (D.find x)]
    exact ⟨x, D.mem_find x, rfl⟩
  rw [H.symm.limitMap_eq_stage himage]
  exact (H.stage (D.find x)).symm_apply_apply x

theorem symm_limitMap_rightInverse (H : CompatibleHomeomorphExhaustion D) :
    Function.RightInverse H.symm.limitMap H.limitMap := by
  intro y
  rw [H.symm.limitMap_eq_stage (D.mem_find y)]
  have himage : (H.stage (D.find y)).symm y ∈ D (D.find y) := by
    rw [← H.symm.image_core (D.find y)]
    exact ⟨y, D.mem_find y, rfl⟩
  change H.limitMap ((H.stage (D.find y)).symm y) = y
  rw [H.limitMap_eq_stage himage]
  exact (H.stage (D.find y)).apply_symm_apply y

theorem continuous_limitMap (H : CompatibleHomeomorphExhaustion D) :
    Continuous H.limitMap := by
  rw [continuous_iff_continuousAt]
  intro x
  have hnhds : D (D.find x + 1) ∈ 𝓝 x :=
    mem_interior_iff_mem_nhds.mp (D.subset_interior_succ (D.find x) (D.mem_find x))
  exact (H.stage (D.find x + 1)).continuous.continuousAt.congr (by
    filter_upwards [hnhds] with y hy
    exact (H.limitMap_eq_stage hy).symm)

noncomputable def limitHomeomorph (H : CompatibleHomeomorphExhaustion D) : X ≃ₜ X :=
  Homeomorph.mk
    ⟨H.limitMap, H.symm.limitMap, H.symm_limitMap_leftInverse,
      H.symm_limitMap_rightInverse⟩
    H.continuous_limitMap H.symm.continuous_limitMap

theorem limitHomeomorph_eq_stage (H : CompatibleHomeomorphExhaustion D) {i : ℕ} {x : X}
    (hx : x ∈ D i) : H.limitHomeomorph x = H.stage i x :=
  H.limitMap_eq_stage hx

theorem image_limitHomeomorph_core (H : CompatibleHomeomorphExhaustion D) (i : ℕ) :
    H.limitHomeomorph '' D i = D i :=
  H.image_limitMap_core i

theorem eventually_eqOn_limitHomeomorph_of_isCompact (H : CompatibleHomeomorphExhaustion D)
    {C : Set X} (hC : IsCompact C) :
    ∀ᶠ i in atTop, EqOn H.limitHomeomorph (H.stage i) C := by
  obtain ⟨n, hn⟩ := D.exists_superset_of_isCompact hC
  exact eventually_atTop.mpr ⟨n, fun i hi x hx => H.limitHomeomorph_eq_stage (D.subset hi (hn hx))⟩

theorem exists_limitHomeomorph (H : CompatibleHomeomorphExhaustion D) :
    ∃ h : X ≃ₜ X, (∀ i x, x ∈ D i → h x = H.stage i x) ∧
      ∀ C, IsCompact C → ∀ᶠ i in atTop, EqOn h (H.stage i) C :=
  ⟨H.limitHomeomorph, (fun _ _ hx => H.limitHomeomorph_eq_stage hx),
    fun _ hC => H.eventually_eqOn_limitHomeomorph_of_isCompact hC⟩

end CompatibleHomeomorphExhaustion

end DifferentialGeometry.Topology

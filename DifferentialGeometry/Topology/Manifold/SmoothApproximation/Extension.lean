module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.Separation.Regular
public import DifferentialGeometry.Topology.Manifold.CompactSectionExtension
public import Mathlib.Geometry.Manifold.Algebra.Structures

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Manifold

theorem exists_contMDiff_two_eqOn_of_isCompact
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {u : M → ℝ} {U : Set M} (hU : IsOpen U) (hUi : U ⊆ I.interior M)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) 2 u U) {B : Set M} (hB : IsCompact B) (hBU : B ⊆ U) :
    ∃ (v : M → ℝ) (V O O' : Set M), IsOpen V ∧ B ⊆ V ∧ V ⊆ U ∧ EqOn v u V ∧
      ContMDiff I 𝓘(ℝ, ℝ) 2 v ∧ IsOpen O ∧ I.boundary M ⊆ O' ∧ closure O' ⊆ O ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ v O := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨V₀, hV₀o, hBV₀, hV₀c⟩ := exists_isOpen_superset_and_isCompact_closure hB
  have hV₀U : V₀ ∩ U ∈ 𝓝ˢ B :=
    (hV₀o.inter hU).mem_nhdsSet.mpr (subset_inter hBV₀ hBU)
  obtain ⟨V₁, hV₁o, hBV₁, hV₁sub⟩ := hB.exists_isOpen_closure_subset hV₀U
  have hV₁c : IsCompact (closure V₁) :=
    hV₀c.of_isClosed_subset isClosed_closure (hV₁sub.trans (inter_subset_left.trans subset_closure))
  have hV₁U : closure V₁ ⊆ V₀ ∩ U := hV₁sub
  obtain ⟨V₂, hV₂o, hV₁V₂, hV₂sub⟩ := hV₁c.exists_isOpen_closure_subset
    ((hV₀o.inter hU).mem_nhdsSet.mpr hV₁U)
  have hV₂c : IsCompact (closure V₂) :=
    hV₀c.of_isClosed_subset isClosed_closure (hV₂sub.trans (inter_subset_left.trans subset_closure))
  obtain ⟨V₃, hV₃o, hV₂V₃, hV₃sub⟩ := hV₂c.exists_isOpen_closure_subset
    ((hV₀o.inter hU).mem_nhdsSet.mpr hV₂sub)
  obtain ⟨t, ρ, hρ⟩ :=
    DifferentialGeometry.Topology.exists_finite_smoothBumpCovering_of_isCompact
      (I := I) (M := M) hV₁c (fun _ : M => V₂)
      (fun x hx => hV₂o.mem_nhds (hV₁V₂ hx))
  let χ : M → ℝ := fun y => ∏ i : t, (1 - ρ i y)
  have hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ := by
    dsimp only [χ]
    exact contMDiff_finsetProd fun i _ =>
      (contMDiff_const.sub ((ρ i).contMDiff)).of_le (by simp)
  have hχzero : ∀ x ∈ closure V₁, ∀ᶠ y in 𝓝 x, χ y = 0 := by
    intro x hx
    obtain ⟨i, hi⟩ := ρ.eventuallyEq_one' x hx
    filter_upwards [hi] with y hy
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hy])
  let v : M → ℝ := fun y => (1 - χ y) * u y
  have hvu : EqOn v u V₁ := by
    intro y hy
    have hzero := (hχzero y (subset_closure hy)).self_of_nhds
    simp [v, hzero]
  have hv0 : ∀ y, y ∉ closure V₂ → v y = 0 := by
    intro y hy
    have hyV₂ : y ∉ V₂ := fun h => hy (subset_closure h)
    have hρzero : ∀ i : t, ρ i y = 0 := by
      intro i
      by_contra hne
      exact hy (subset_closure ((hρ i).2 (subset_closure hne)))
    have hχone : χ y = 1 := by
      dsimp only [χ]
      exact Finset.prod_eq_one fun i _ => by simp [hρzero i]
    simp [v, hχone]
  have hv : ContMDiff I 𝓘(ℝ, ℝ) 2 v := by
    intro y
    by_cases hy : y ∈ U
    · exact ((contMDiffAt_const.sub (hχ.contMDiffAt.of_le (by simp))).mul
        (hu.contMDiffAt (hU.mem_nhds hy)))
    · have hyV₂ : y ∉ closure V₂ := fun h => hy (hV₂sub h).2
      have hρzero : ∀ i : t, ∀ᶠ z in 𝓝 y, ρ i z = 0 := by
        intro i
        have hyt : y ∉ tsupport (ρ i) := fun h => hyV₂ (subset_closure ((hρ i).2 h))
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hyt] with z hz
        by_contra hne
        exact hz (subset_closure hne)
      have hχone : ∀ᶠ z in 𝓝 y, χ z = 1 := by
        have hρall : ∀ᶠ z in 𝓝 y, ∀ i : t, ρ i z = 0 :=
          eventually_all.2 hρzero
        filter_upwards [hρall] with z hz
        dsimp only [χ]
        exact Finset.prod_eq_one fun i _ => by simp [hz i]
      exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (hχone.mono fun z hz => by simp [v, hz])
  refine ⟨v, V₁, (closure V₂)ᶜ, (closure V₃)ᶜ, hV₁o, hBV₁,
    subset_closure.trans (hV₁U.trans inter_subset_right), hvu, hv, isClosed_closure.isOpen_compl, ?_, ?_, ?_⟩
  · intro y hy hy₃
    exact (I.isInteriorPoint_iff_not_isBoundaryPoint y).mp
      (hUi (hV₃sub hy₃).2) hy
  · rw [closure_compl]
    exact compl_subset_compl.mpr (hV₂V₃.trans (interior_maximal subset_closure hV₃o))
  · exact contMDiffOn_const.congr fun y hy => hv0 y hy

end DifferentialGeometry.Manifold

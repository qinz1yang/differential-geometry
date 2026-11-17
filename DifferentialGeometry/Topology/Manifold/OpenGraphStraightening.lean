module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import DifferentialGeometry.Topology.Manifold.OpenSubgraph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {HX : Type*} [TopologicalSpace HX] {J : ModelWithCorners ℝ F HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]

theorem exists_partialDiffeomorph_openGraph_band [FiniteDimensional ℝ F] [J.Boundaryless]
    [IsManifold J ∞ X] [SigmaCompactSpace X] [T2Space X] {a c r : ℝ} (hac : a < c) (hcr : c < r)
    (h : X → ℝ) (hh : Continuous h) (hch : ∀ x, c < h x) :
    ∃ P : PartialDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) (X × ℝ) (X × ℝ) ∞,
      P.source = {z | a < z.2 ∧ z.2 < r} ∧ P.target = {z | a < z.2 ∧ z.2 < h z.1} ∧
      (∀ z ∈ P.source, (P z).1 = z.1) ∧ (∀ z ∈ P.source, z.2 ≤ c → P z = z) ∧
      ∀ x, StrictMonoOn (fun u => (P (x, u)).2) (Ioo a r) := by
  obtain ⟨Φh, hsh, hth, hfh, hidh, hmh⟩ :=
    exists_partialDiffeomorph_openSubgraph_prod (J := J) (c := c) h hh hch
  obtain ⟨Φr, hsr, htr, hfr, hidr, hmr⟩ :=
    exists_partialDiffeomorph_openSubgraph_prod (J := J) (c := c) (fun _ : X => r) continuous_const
      (fun _ => hcr)
  have hlevel : ∀ (Φ : PartialDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) (X × ℝ) (X × ℝ) ∞)
      (k : X → ℝ), Φ.source = {z | z.2 < k z.1} → (∀ z, (Φ z).1 = z.1) →
      (∀ z, z.2 ≤ c → Φ z = z) → (∀ x, StrictMonoOn (fun u => (Φ (x, u)).2) (Iio (k x))) →
      (∀ x, c < k x) → ∀ z ∈ Φ.source, (a < (Φ z).2 ↔ a < z.2) := by
    intro Φ k hs hf hid hm hck z hz
    rcases le_or_gt z.2 c with hzc | hcz
    · rw [hid z hzc]
    · have hz' : z.2 ∈ Iio (k z.1) := by rw [hs] at hz; exact hz
      have hc' : c ∈ Iio (k z.1) := hck z.1
      have hlt := hm z.1 hc' hz' hcz
      have hcc : (Φ (z.1, c)).2 = c := by rw [hid (z.1, c) le_rfl]
      change (Φ (z.1, c)).2 < (Φ (z.1, z.2)).2 at hlt
      rw [hcc] at hlt
      constructor <;> intro _ <;> linarith
  have hlh := hlevel Φh h hsh hfh hidh hmh hch
  have hlr := hlevel Φr (fun _ => r) hsr hfr hidr hmr (fun _ => hcr)
  have hsymm_fst : ∀ (Φ : PartialDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) (X × ℝ)
      (X × ℝ) ∞), Φ.target = univ → (∀ z, (Φ z).1 = z.1) → ∀ y, (Φ.symm y).1 = y.1 := by
    intro Φ ht hf y
    have hy : y ∈ Φ.target := by rw [ht]; exact mem_univ y
    have h1 := Φ.right_inv' hy
    have h2 := hf (Φ.symm y)
    change (Φ (Φ.symm y)).1 = (Φ.symm y).1 at h2
    change Φ (Φ.symm y) = y at h1
    rw [← h2, h1]
  have hsymm_mem : ∀ (Φ : PartialDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) (X × ℝ)
      (X × ℝ) ∞), Φ.target = univ → ∀ y, Φ.symm y ∈ Φ.source := by
    intro Φ ht y
    exact Φ.map_target' (by rw [ht]; exact mem_univ y)
  have hsymm_app : ∀ (Φ : PartialDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) (X × ℝ)
      (X × ℝ) ∞), Φ.target = univ → ∀ y, Φ (Φ.symm y) = y := by
    intro Φ ht y
    exact Φ.right_inv' (by rw [ht]; exact mem_univ y)
  have hglob : ∀ (Φ : PartialDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) (X × ℝ)
      (X × ℝ) ∞), Φ.target = univ →
      ContMDiff (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) ∞ (Φ.symm : X × ℝ → X × ℝ) := by
    intro Φ ht
    rw [← contMDiffOn_univ]
    have h1 := Φ.symm.contMDiffOn_toFun
    change ContMDiffOn _ _ _ _ Φ.target at h1
    rwa [ht] at h1
  set S : Set (X × ℝ) := {z | a < z.2 ∧ z.2 < r} with hSdef
  set T : Set (X × ℝ) := {z | a < z.2 ∧ z.2 < h z.1} with hTdef
  have hSsub : S ⊆ Φr.source := fun z hz => by rw [hsr]; exact hz.2
  have hTsub : T ⊆ Φh.source := fun z hz => by rw [hsh]; exact hz.2
  have hS : IsOpen S := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd continuous_const)
  have hT : IsOpen T := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd (hh.comp continuous_fst))
  have hmaps : ∀ z ∈ S, Φh.symm (Φr z) ∈ T := by
    intro z hz
    have hm := hsymm_mem Φh hth (Φr z)
    refine ⟨?_, by rw [hsh] at hm; exact hm⟩
    have h1 : a < (Φr z).2 := (hlr z (hSsub hz)).mpr hz.1
    have h2 := hlh (Φh.symm (Φr z)) hm
    rw [hsymm_app Φh hth] at h2
    exact h2.mp h1
  have hmaps' : ∀ z ∈ T, Φr.symm (Φh z) ∈ S := by
    intro z hz
    have hm := hsymm_mem Φr htr (Φh z)
    refine ⟨?_, by rw [hsr] at hm; exact hm⟩
    have h1 : a < (Φh z).2 := (hlh z (hTsub hz)).mpr hz.1
    have h2 := hlr (Φr.symm (Φh z)) hm
    rw [hsymm_app Φr htr] at h2
    exact h2.mp h1
  let P : PartialDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) (X × ℝ) (X × ℝ) ∞ :=
    { toFun := fun z => Φh.symm (Φr z)
      invFun := fun z => Φr.symm (Φh z)
      source := S
      target := T
      map_source' := hmaps
      map_target' := hmaps'
      left_inv' := fun z hz => by
        rw [hsymm_app Φh hth]
        exact Φr.left_inv' (hSsub hz)
      right_inv' := fun z hz => by
        rw [hsymm_app Φr htr]
        exact Φh.left_inv' (hTsub hz)
      open_source := hS
      open_target := hT
      contMDiffOn_toFun := (hglob Φh hth).comp_contMDiffOn (Φr.contMDiffOn_toFun.mono hSsub)
      contMDiffOn_invFun := (hglob Φr htr).comp_contMDiffOn (Φh.contMDiffOn_toFun.mono hTsub) }
  have hPapp : ∀ z, P z = Φh.symm (Φr z) := fun _ => rfl
  refine ⟨P, rfl, rfl, fun z _ => ?_, fun z hz hzc => ?_, fun x => ?_⟩
  · rw [hPapp, hsymm_fst Φh hth hfh, hfr]
  · have hz₁ : Φr z = z := hidr z hzc
    have hz₂ : Φh z = z := hidh z hzc
    have hzs : z ∈ Φh.source := by rw [hsh]; exact lt_of_le_of_lt hzc (hch z.1)
    rw [hPapp, hz₁]
    have := Φh.left_inv' hzs
    change Φh.symm (Φh z) = z at this
    rwa [hz₂] at this
  · intro u₁ hu₁ u₂ hu₂ h12
    simp only [hPapp]
    have hr12 : (Φr (x, u₁)).2 < (Φr (x, u₂)).2 := hmr x hu₁.2 hu₂.2 h12
    set y₁ := Φr (x, u₁) with hy₁
    set y₂ := Φr (x, u₂) with hy₂
    have hy₁x : y₁.1 = x := hfr (x, u₁)
    have hy₂x : y₂.1 = x := hfr (x, u₂)
    set w₁ := Φh.symm y₁ with hw₁
    set w₂ := Φh.symm y₂ with hw₂
    have hw₁x : w₁.1 = x := (hsymm_fst Φh hth hfh y₁).trans hy₁x
    have hw₂x : w₂.1 = x := (hsymm_fst Φh hth hfh y₂).trans hy₂x
    have hw₁s : w₁.2 ∈ Iio (h x) := by
      have := hsymm_mem Φh hth y₁
      rw [hsh] at this
      change w₁.2 < h w₁.1 at this
      rwa [hw₁x] at this
    have hw₂s : w₂.2 ∈ Iio (h x) := by
      have := hsymm_mem Φh hth y₂
      rw [hsh] at this
      change w₂.2 < h w₂.1 at this
      rwa [hw₂x] at this
    by_contra hcon
    push Not at hcon
    have hle := (hmh x).monotoneOn hw₂s hw₁s hcon
    have e₁ : (Φh (x, w₁.2)).2 = y₁.2 := by
      have : ((x, w₁.2) : X × ℝ) = w₁ := Prod.ext hw₁x.symm rfl
      rw [this, hw₁, hsymm_app Φh hth]
    have e₂ : (Φh (x, w₂.2)).2 = y₂.2 := by
      have : ((x, w₂.2) : X × ℝ) = w₂ := Prod.ext hw₂x.symm rfl
      rw [this, hw₂, hsymm_app Φh hth]
    change (Φh (x, w₂.2)).2 ≤ (Φh (x, w₁.2)).2 at hle
    rw [e₁, e₂] at hle
    linarith

theorem exists_circle_openGraph_straightening :
    ∃ P : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ)
        (Circle × ℝ) ∞,
      P.source = {z | 0 < z.2 ∧ z.2 < 1} ∧
      P.target = {z | 0 < z.2 ∧ z.2 < 2 + ((z.1 : ℂ)).re} ∧
      (∀ z ∈ P.source, (P z).1 = z.1) ∧ (∀ z ∈ P.source, z.2 ≤ 1 / 2 → P z = z) ∧
      ∀ x, StrictMonoOn (fun u => (P (x, u)).2) (Ioo 0 1) := by
  have hcont : Continuous fun z : Circle => 2 + ((z : ℂ)).re :=
    continuous_const.add (Complex.continuous_re.comp continuous_subtype_val)
  have hlow : ∀ z : Circle, (1 / 2 : ℝ) < 2 + ((z : ℂ)).re := by
    intro z
    have h1 : |((z : ℂ)).re| ≤ 1 := by
      have := Complex.abs_re_le_norm (z : ℂ)
      rwa [Circle.norm_coe] at this
    have h2 := neg_abs_le ((z : ℂ)).re
    linarith
  exact exists_partialDiffeomorph_openGraph_band
    (J := 𝓡 1) (a := 0) (c := 1 / 2) (r := 1) (by norm_num) (by norm_num) _ hcont hlow

end DifferentialGeometry.Topology

end

module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Order.Compact
public import Mathlib.Geometry.Manifold.Diffeomorph
public import DifferentialGeometry.Analysis.Calculus.Interpolation.RelativeRectangleExtension

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace DifferentialGeometry.Analysis

private def extendBoxById {P ι : Type*} (l u : ι → ℝ) (f : P × (ι → ℝ) → (ι → ℝ))
    (q : P × (ι → ℝ)) : (ι → ℝ) := by
  classical
  exact if q.2 ∈ Icc l u then f q else q.2

private theorem contDiffOn_extendBoxById
    {P ι : Type*} [Fintype ι] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {l u : ι → ℝ} {ε : ℝ} {f : P × (ι → ℝ) → (ι → ℝ)} {S : Set P} (hε : 0 < ε)
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ Icc l u))
    (hfixed : ∀ p ∈ S, ∀ x ∈ Icc l u,
      (∃ i, x i ≤ l i + ε ∨ u i - ε ≤ x i) → f (p, x) = x) :
    ContDiffOn ℝ ∞ (extendBoxById l u f) (S ×ˢ univ) := by
  intro q hq
  by_cases hqint : ∀ i, l i < q.2 i ∧ q.2 i < u i
  · have hqbox : q.2 ∈ Icc l u :=
      ⟨fun i => (hqint i).1.le, fun i => (hqint i).2.le⟩
    have hmem : S ×ˢ Icc l u ∈ 𝓝[S ×ˢ univ] q := by
      rw [show q = (q.1, q.2) from rfl]
      exact nhdsWithin_prod self_mem_nhdsWithin
        (by simpa only [nhdsWithin_univ] using
          pi_Icc_mem_nhds (fun i => (hqint i).1) (fun i => (hqint i).2))
    apply ((hf q ⟨hq.1, hqbox⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq_of_mem _ hq
    filter_upwards [hmem] with r hr
    simp only [extendBoxById, ite_eq_left hr.2]
  · have hnot : ∃ i, q.2 i ≤ l i ∨ u i ≤ q.2 i := by
      by_contra h
      push Not at h
      exact hqint h
    obtain ⟨i, hi⟩ := hnot
    let U : Set (P × (ι → ℝ)) := {r | r.2 i < l i + ε ∨ u i - ε < r.2 i}
    have hcoord : Continuous fun r : P × (ι → ℝ) => r.2 i :=
      (continuous_apply i).comp continuous_snd
    have hU : IsOpen U :=
      (isOpen_lt hcoord continuous_const).union (isOpen_lt continuous_const hcoord)
    have hUq : q ∈ U := by
      rcases hi with hi | hi
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    apply contDiffWithinAt_snd.congr_of_eventuallyEq_of_mem _ hq
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hUq)]
      with r hr hUr
    by_cases hrbox : r.2 ∈ Icc l u
    · simp only [extendBoxById, ite_eq_left hrbox]
      exact hfixed r.1 hr.1 r.2 hrbox ⟨i, hUr.imp le_of_lt le_of_lt⟩
    · simp only [extendBoxById, ite_eq_right hrbox]

theorem exists_diffeomorph_extension_of_box_family
    {ι P : Type*} [Fintype ι] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {l u : ι → ℝ} {ε : ℝ} (hε : 0 < ε)
    {S : Set P} {f g : P → (ι → ℝ) → (ι → ℝ)}
    (hf : ContDiffOn ℝ ∞ (fun q : P × (ι → ℝ) => f q.1 q.2) (S ×ˢ Icc l u))
    (hg : ContDiffOn ℝ ∞ (fun q : P × (ι → ℝ) => g q.1 q.2) (S ×ˢ Icc l u))
    (hfmap : ∀ p ∈ S, MapsTo (f p) (Icc l u) (Icc l u))
    (hgmap : ∀ p ∈ S, MapsTo (g p) (Icc l u) (Icc l u))
    (hleft : ∀ p ∈ S, ∀ x ∈ Icc l u, g p (f p x) = x)
    (hright : ∀ p ∈ S, ∀ x ∈ Icc l u, f p (g p x) = x)
    (hfixed : ∀ p ∈ S, ∀ x ∈ Icc l u,
      (∃ i, x i ≤ l i + ε ∨ u i - ε ≤ x i) → f p x = x ∧ g p x = x) :
    ∃ F G : P → (ι → ℝ) → (ι → ℝ),
      ContDiffOn ℝ ∞ (fun q : P × (ι → ℝ) => F q.1 q.2) (S ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun q : P × (ι → ℝ) => G q.1 q.2) (S ×ˢ univ) ∧
      (∀ p ∈ S, (∀ x, G p (F p x) = x) ∧ (∀ x, F p (G p x) = x)) ∧
      (∀ p ∈ S, ∀ x ∈ Icc l u, F p x = f p x ∧ G p x = g p x) ∧
      (∀ p ∈ S, ∀ x, x ∉ Icc l u → F p x = x ∧ G p x = x) ∧
      (∀ p ∈ S, HasCompactSupport (fun x => F p x - x) ∧
        HasCompactSupport (fun x => G p x - x)) := by
  classical
  let F : P → (ι → ℝ) → (ι → ℝ) :=
    fun p x => extendBoxById l u (fun q => f q.1 q.2) (p, x)
  let G : P → (ι → ℝ) → (ι → ℝ) :=
    fun p x => extendBoxById l u (fun q => g q.1 q.2) (p, x)
  have hF : ContDiffOn ℝ ∞ (fun q : P × (ι → ℝ) => F q.1 q.2) (S ×ˢ univ) :=
    contDiffOn_extendBoxById hε hf (fun p hp x hx he => (hfixed p hp x hx he).1)
  have hG : ContDiffOn ℝ ∞ (fun q : P × (ι → ℝ) => G q.1 q.2) (S ×ˢ univ) :=
    contDiffOn_extendBoxById hε hg (fun p hp x hx he => (hfixed p hp x hx he).2)
  have hGF (p : P) (hp : p ∈ S) : Function.LeftInverse (G p) (F p) := by
    intro x
    by_cases hx : x ∈ Icc l u
    · simp only [F, G, extendBoxById, ite_eq_left hx, ite_eq_left (hfmap p hp hx)]
      exact hleft p hp x hx
    · simp only [F, G, extendBoxById, ite_eq_right hx]
  have hFG (p : P) (hp : p ∈ S) : Function.RightInverse (G p) (F p) := by
    intro x
    by_cases hx : x ∈ Icc l u
    · simp only [F, G, extendBoxById, ite_eq_left hx, ite_eq_left (hgmap p hp hx)]
      exact hright p hp x hx
    · simp only [F, G, extendBoxById, ite_eq_right hx]
  refine ⟨F, G, hF, hG, fun p hp => ⟨hGF p hp, hFG p hp⟩, ?_, ?_, ?_⟩
  · intro p hp x hx
    constructor
    · simp only [F, extendBoxById]
      rw [ite_eq_left hx]
    · simp only [G, extendBoxById]
      rw [ite_eq_left hx]
  · intro p hp x hx
    constructor
    · simp only [F, extendBoxById]
      rw [ite_eq_right hx]
    · simp only [G, extendBoxById]
      rw [ite_eq_right hx]
  · intro p hp
    constructor
    · apply HasCompactSupport.intro (K := Icc l u) isCompact_Icc
      intro x hx
      simp only [F, extendBoxById, ite_eq_right hx, sub_self]
    · apply HasCompactSupport.intro (K := Icc l u) isCompact_Icc
      intro x hx
      simp only [G, extendBoxById, ite_eq_right hx, sub_self]

end DifferentialGeometry.Analysis
end

section RelativeRectangleDiffeomorph

noncomputable section
open Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Analysis

theorem exists_diffeomorph_extension_of_rectangle_family
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {a b c d ε : ℝ} (hε : 0 < ε) {f g : P × ℂ → ℂ} {S : Set P}
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ Complex.reProdIm (Icc a b) (Icc c d)))
    (hg : ContDiffOn ℝ ∞ g (S ×ˢ Complex.reProdIm (Icc a b) (Icc c d)))
    (hfmap : ∀ p ∈ S, MapsTo (fun z ↦ f (p, z)) (Complex.reProdIm (Icc a b) (Icc c d))
      (Complex.reProdIm (Icc a b) (Icc c d)))
    (hgmap : ∀ p ∈ S, MapsTo (fun z ↦ g (p, z)) (Complex.reProdIm (Icc a b) (Icc c d))
      (Complex.reProdIm (Icc a b) (Icc c d)))
    (hleft : ∀ p ∈ S, ∀ z ∈ Complex.reProdIm (Icc a b) (Icc c d), g (p, f (p, z)) = z)
    (hright : ∀ p ∈ S, ∀ z ∈ Complex.reProdIm (Icc a b) (Icc c d), f (p, g (p, z)) = z)
    (hfixed : ∀ p ∈ S, ∀ z ∈ Complex.reProdIm (Icc a b) (Icc c d),
      z.re ≤ a + ε ∨ b - ε ≤ z.re ∨ z.im ≤ c + ε ∨ d - ε ≤ z.im →
        f (p, z) = z ∧ g (p, z) = z) :
    ∃ D : P → Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞,
      ContDiffOn ℝ ∞ (fun q : P × ℂ ↦ D q.1 q.2) (S ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun q : P × ℂ ↦ (D q.1).symm q.2) (S ×ˢ univ) ∧
      ∀ p ∈ S,
        (∀ z, D p z = extendRectangleById a b c d f (p, z)) ∧
        (∀ z, (D p).symm z = extendRectangleById a b c d g (p, z)) ∧
        HasCompactSupport (fun z ↦ D p z - z) ∧
        HasCompactSupport (fun z ↦ (D p).symm z - z) ∧
        ∀ z : ℂ, z.re ≤ a + ε ∨ b - ε ≤ z.re ∨ z.im ≤ c + ε ∨ d - ε ≤ z.im →
          D p z = z ∧ (D p).symm z = z := by
  classical
  let e : ℂ ≃L[ℝ] (Fin 2 → ℝ) :=
    Complex.equivRealProdCLM.trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  let l : Fin 2 → ℝ := ![a, c]
  let u : Fin 2 → ℝ := ![b, d]
  let Q := Complex.reProdIm (Icc a b) (Icc c d)
  let f' : P → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p x => e (f (p, e.symm x))
  let g' : P → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p x => e (g (p, e.symm x))
  have hmem (x : Fin 2 → ℝ) : x ∈ Icc l u ↔ e.symm x ∈ Q := by
    simp only [Set.mem_Icc, Pi.le_def, Q, Complex.mem_reProdIm]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by simpa [l, e] using h1 0, by simpa [u, e] using h2 0⟩,
        ⟨by simpa [l, e] using h1 1, by simpa [u, e] using h2 1⟩⟩
    · rintro ⟨⟨h10, h20⟩, ⟨h11, h21⟩⟩
      exact ⟨fun i => by
          fin_cases i
          · simpa [l, e] using h10
          · simpa [l, e] using h11,
        fun i => by
          fin_cases i
          · simpa [u, e] using h20
          · simpa [u, e] using h21⟩
  have hf' : ContDiffOn ℝ ∞ (fun q : P × (Fin 2 → ℝ) => f' q.1 q.2)
      (S ×ˢ Icc l u) := by
    have hcomp : ContDiffOn ℝ ∞ (fun q : P × (Fin 2 → ℝ) => f (q.1, e.symm q.2))
        (S ×ˢ Icc l u) := by
      apply hf.comp (contDiff_fst.prodMk (e.symm.contDiff.comp contDiff_snd)).contDiffOn
      intro q hq
      exact ⟨hq.1, (hmem q.2).mp hq.2⟩
    exact e.contDiff.comp_contDiffOn hcomp
  have hg' : ContDiffOn ℝ ∞ (fun q : P × (Fin 2 → ℝ) => g' q.1 q.2)
      (S ×ˢ Icc l u) := by
    have hcomp : ContDiffOn ℝ ∞ (fun q : P × (Fin 2 → ℝ) => g (q.1, e.symm q.2))
        (S ×ˢ Icc l u) := by
      apply hg.comp (contDiff_fst.prodMk (e.symm.contDiff.comp contDiff_snd)).contDiffOn
      intro q hq
      exact ⟨hq.1, (hmem q.2).mp hq.2⟩
    exact e.contDiff.comp_contDiffOn hcomp
  have hfmap' : ∀ p ∈ S, MapsTo (f' p) (Icc l u) (Icc l u) := by
    intro p hp x hx
    rw [hmem] at hx ⊢
    simpa [f'] using hfmap p hp hx
  have hgmap' : ∀ p ∈ S, MapsTo (g' p) (Icc l u) (Icc l u) := by
    intro p hp x hx
    rw [hmem] at hx ⊢
    simpa [g'] using hgmap p hp hx
  have hleft' : ∀ p ∈ S, ∀ x ∈ Icc l u, g' p (f' p x) = x := by
    intro p hp x hx
    rw [hmem] at hx
    calc
      g' p (f' p x) = e (g (p, f (p, e.symm x))) := by simp [f', g']
      _ = e (e.symm x) := by rw [hleft p hp (e.symm x) hx]
      _ = x := by simp
  have hright' : ∀ p ∈ S, ∀ x ∈ Icc l u, f' p (g' p x) = x := by
    intro p hp x hx
    rw [hmem] at hx
    calc
      f' p (g' p x) = e (f (p, g (p, e.symm x))) := by simp [f', g']
      _ = e (e.symm x) := by rw [hright p hp (e.symm x) hx]
      _ = x := by simp
  have hfixed' : ∀ p ∈ S, ∀ x ∈ Icc l u,
      (∃ i, x i ≤ l i + ε ∨ u i - ε ≤ x i) → f' p x = x ∧ g' p x = x := by
    intro p hp x hx hcol
    have hxQ : e.symm x ∈ Q := (hmem x).mp hx
    have hcol' : (e.symm x).re ≤ a + ε ∨ b - ε ≤ (e.symm x).re ∨
        (e.symm x).im ≤ c + ε ∨ d - ε ≤ (e.symm x).im := by
      obtain ⟨i, hi⟩ := hcol
      fin_cases i
      · rcases hi with hi | hi
        · exact Or.inl (by simpa [l, e] using hi)
        · exact Or.inr (Or.inl (by simpa [u, e] using hi))
      · rcases hi with hi | hi
        · exact Or.inr (Or.inr (Or.inl (by simpa [l, e] using hi)))
        · exact Or.inr (Or.inr (Or.inr (by simpa [u, e] using hi)))
    have hfix := hfixed p hp (e.symm x) hxQ hcol'
    constructor
    · calc
        f' p x = e (f (p, e.symm x)) := rfl
        _ = e (e.symm x) := by rw [hfix.1]
        _ = x := by simp
    · calc
        g' p x = e (g (p, e.symm x)) := rfl
        _ = e (e.symm x) := by rw [hfix.2]
        _ = x := by simp
  obtain ⟨F, G, hF, hG, hinv, hagree, hout, hsupp⟩ :=
    exists_diffeomorph_extension_of_box_family (ι := Fin 2) hε hf' hg' hfmap' hgmap'
      hleft' hright' hfixed'
  let F₁ : P → ℂ → ℂ := fun p z => e.symm (F p (e z))
  let G₁ : P → ℂ → ℂ := fun p z => e.symm (G p (e z))
  have hF₁ : ContDiffOn ℝ ∞ (fun q : P × ℂ => F₁ q.1 q.2) (S ×ˢ univ) := by
    have hcomp : ContDiffOn ℝ ∞ (fun q : P × ℂ => F q.1 (e q.2)) (S ×ˢ univ) := by
      apply hF.comp (contDiff_fst.prodMk (e.contDiff.comp contDiff_snd)).contDiffOn
      intro q hq
      exact ⟨hq.1, mem_univ _⟩
    exact e.symm.contDiff.comp_contDiffOn hcomp
  have hG₁ : ContDiffOn ℝ ∞ (fun q : P × ℂ => G₁ q.1 q.2) (S ×ˢ univ) := by
    have hcomp : ContDiffOn ℝ ∞ (fun q : P × ℂ => G q.1 (e q.2)) (S ×ˢ univ) := by
      apply hG.comp (contDiff_fst.prodMk (e.contDiff.comp contDiff_snd)).contDiffOn
      intro q hq
      exact ⟨hq.1, mem_univ _⟩
    exact e.symm.contDiff.comp_contDiffOn hcomp
  have hF₁p (p : P) (hp : p ∈ S) : ContDiff ℝ ∞ (fun z => F₁ p z) :=
    contDiffOn_univ.mp (hF₁.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨hp, mem_univ _⟩))
  have hG₁p (p : P) (hp : p ∈ S) : ContDiff ℝ ∞ (fun z => G₁ p z) :=
    contDiffOn_univ.mp (hG₁.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨hp, mem_univ _⟩))
  have hGF₁ (p : P) (hp : p ∈ S) : Function.LeftInverse (G₁ p) (F₁ p) := by
    intro z
    calc
      G₁ p (F₁ p z) = e.symm (G p (F p (e z))) := by simp [F₁, G₁]
      _ = e.symm (e z) := by rw [(hinv p hp).1]
      _ = z := by simp
  have hFG₁ (p : P) (hp : p ∈ S) : Function.RightInverse (G₁ p) (F₁ p) := by
    intro z
    calc
      F₁ p (G₁ p z) = e.symm (F p (G p (e z))) := by simp [F₁, G₁]
      _ = e.symm (e z) := by rw [(hinv p hp).2]
      _ = z := by simp
  have hF₁_eq (p : P) (hp : p ∈ S) (z : ℂ) :
      F₁ p z = extendRectangleById a b c d f (p, z) := by
    by_cases hz : z ∈ Q
    · have hz' : z ∈ Complex.reProdIm (Icc a b) (Icc c d) := hz
      have hx : e z ∈ Icc l u := (hmem (e z)).mpr (by simpa [Q] using hz)
      have hFval : F p (e z) = f' p (e z) := (hagree p hp (e z) hx).1
      calc
        F₁ p z = e.symm (F p (e z)) := rfl
        _ = e.symm (f' p (e z)) := by rw [hFval]
        _ = f (p, z) := by simp [f']
        _ = extendRectangleById a b c d f (p, z) := by
          simp only [extendRectangleById, ite_eq_left hz']
    · have hz' : z ∉ Complex.reProdIm (Icc a b) (Icc c d) := hz
      have hx : e z ∉ Icc l u := by
        intro h
        exact hz ((hmem (e z)).mp h)
      calc
        F₁ p z = e.symm (F p (e z)) := rfl
        _ = e.symm (e z) := by rw [(hout p hp (e z) hx).1]
        _ = z := by simp
        _ = extendRectangleById a b c d f (p, z) := by
          simp only [extendRectangleById, ite_eq_right hz']
  have hG₁_eq (p : P) (hp : p ∈ S) (z : ℂ) :
      G₁ p z = extendRectangleById a b c d g (p, z) := by
    by_cases hz : z ∈ Q
    · have hz' : z ∈ Complex.reProdIm (Icc a b) (Icc c d) := hz
      have hx : e z ∈ Icc l u := (hmem (e z)).mpr (by simpa [Q] using hz)
      have hGval : G p (e z) = g' p (e z) := (hagree p hp (e z) hx).2
      calc
        G₁ p z = e.symm (G p (e z)) := rfl
        _ = e.symm (g' p (e z)) := by rw [hGval]
        _ = g (p, z) := by simp [g']
        _ = extendRectangleById a b c d g (p, z) := by
          simp only [extendRectangleById, ite_eq_left hz']
    · have hz' : z ∉ Complex.reProdIm (Icc a b) (Icc c d) := hz
      have hx : e z ∉ Icc l u := by
        intro h
        exact hz ((hmem (e z)).mp h)
      calc
        G₁ p z = e.symm (G p (e z)) := rfl
        _ = e.symm (e z) := by rw [(hout p hp (e z) hx).2]
        _ = z := by simp
        _ = extendRectangleById a b c d g (p, z) := by
          simp only [extendRectangleById, ite_eq_right hz']
  let D (p : P) : Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ := if hp : p ∈ S then
    { toEquiv :=
        { toFun := F₁ p
          invFun := G₁ p
          left_inv := hGF₁ p hp
          right_inv := hFG₁ p hp }
      contMDiff_toFun := (hF₁p p hp).contMDiff
      contMDiff_invFun := (hG₁p p hp).contMDiff }
    else Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞
  have hD (p : P) (hp : p ∈ S) (z : ℂ) : D p z = F₁ p z := by
    simp only [D, dite_eq_left hp]; rfl
  have hDi (p : P) (hp : p ∈ S) (z : ℂ) : (D p).symm z = G₁ p z := by
    simp only [D, dite_eq_left hp]; rfl
  have hD_ext (p : P) (hp : p ∈ S) (z : ℂ) :
      D p z = extendRectangleById a b c d f (p, z) :=
    (hD p hp z).trans (hF₁_eq p hp z)
  have hDi_ext (p : P) (hp : p ∈ S) (z : ℂ) :
      (D p).symm z = extendRectangleById a b c d g (p, z) :=
    (hDi p hp z).trans (hG₁_eq p hp z)
  have hcompact (H : P × ℂ → ℂ) (p : P) :
      HasCompactSupport (fun z ↦ extendRectangleById a b c d H (p, z) - z) := by
    apply HasCompactSupport.intro (K := Q) (isCompact_Icc.reProdIm isCompact_Icc)
    intro z hz
    have he : extendRectangleById a b c d H (p, z) = z := ite_eq_right hz
    exact sub_eq_zero.mpr he
  refine ⟨D, hF₁.congr (fun q hq ↦ hD q.1 hq.1 q.2),
    hG₁.congr (fun q hq ↦ hDi q.1 hq.1 q.2), fun p hp ↦ ⟨hD_ext p hp, hDi_ext p hp, ?_, ?_, ?_⟩⟩
  · rw [show (fun z ↦ D p z - z) = fun z ↦ extendRectangleById a b c d f (p, z) - z by
      funext z; rw [hD_ext p hp]]
    exact hcompact f p
  · rw [show (fun z ↦ (D p).symm z - z) =
        fun z ↦ extendRectangleById a b c d g (p, z) - z by
      funext z; rw [hDi_ext p hp]]
    exact hcompact g p
  · intro z he
    rw [hD_ext p hp, hDi_ext p hp]
    by_cases hz : z ∈ Q
    · have hz' : z ∈ Complex.reProdIm (Icc a b) (Icc c d) := hz
      rw [show extendRectangleById a b c d f (p, z) = f (p, z) from ite_eq_left hz',
        show extendRectangleById a b c d g (p, z) = g (p, z) from ite_eq_left hz']
      exact hfixed p hp z hz he
    · have hz' : z ∉ Complex.reProdIm (Icc a b) (Icc c d) := hz
      rw [show extendRectangleById a b c d f (p, z) = z from ite_eq_right hz',
        show extendRectangleById a b c d g (p, z) = z from ite_eq_right hz']
      exact ⟨rfl, rfl⟩

end DifferentialGeometry.Analysis
end
end RelativeRectangleDiffeomorph

module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import DifferentialGeometry.Analysis.Calculus.Inverse.IntervalInverseDerivative
public import DifferentialGeometry.Analysis.Calculus.Interpolation.RelativeBox
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Order.Basic

@[expose] public section

noncomputable section
open Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Analysis

open Set Filter _root_.Topology
open scoped ContDiff

def extendIntervalById {P : Type*} (a b : ℝ) (f : P × ℝ → ℝ) (q : P × ℝ) : ℝ :=
  if q.2 ∈ Icc a b then f q else q.2

theorem contDiffOn_extendIntervalById
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {a b ε : ℝ} {f : P × ℝ → ℝ} {S : Set P} (hε : 0 < ε)
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ Icc a b))
    (hfixed : ∀ p ∈ S, ∀ y ∈ Icc a b, y ≤ a + ε ∨ b - ε ≤ y → f (p, y) = y) :
    ContDiffOn ℝ ∞ (extendIntervalById a b f) (S ×ˢ univ) := by
  intro q hq
  by_cases hqint : q.2 ∈ Ioo a b
  · have hmem : S ×ˢ Icc a b ∈ 𝓝[S ×ˢ univ] q := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((isOpen_Ioo.preimage continuous_snd).mem_nhds hqint)] with r hr hri
      exact ⟨hr.1, ⟨hri.1.le, hri.2.le⟩⟩
    apply ((hf q ⟨hq.1, ⟨hqint.1.le, hqint.2.le⟩⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq_of_mem _ hq
    filter_upwards [hmem] with r hr
    simp only [extendIntervalById, ite_eq_left hr.2]
  · let U : Set (P × ℝ) := {r | r.2 < a + ε ∨ b - ε < r.2}
    have hU : IsOpen U :=
      (isOpen_lt continuous_snd continuous_const).union (isOpen_lt continuous_const continuous_snd)
    have hUq : q ∈ U := by
      simp only [mem_Ioo, not_and_or, not_lt] at hqint
      rcases hqint with hqint | hqint
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    apply contDiffWithinAt_snd.congr_of_eventuallyEq_of_mem _ hq
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hUq)] with r hr hUr
    by_cases hri : r.2 ∈ Icc a b
    · simp only [extendIntervalById, ite_eq_left hri]
      exact hfixed r.1 hr.1 r.2 hri (hUr.imp le_of_lt le_of_lt)
    · simp only [extendIntervalById, ite_eq_right hri]

theorem leftInverse_extendIntervalById
    {P : Type*} {a b : ℝ} {f g : P × ℝ → ℝ} {p : P}
    (hf : MapsTo (fun y ↦ f (p, y)) (Icc a b) (Icc a b))
    (hinv : ∀ y ∈ Icc a b, g (p, f (p, y)) = y) :
    Function.LeftInverse (fun y ↦ extendIntervalById a b g (p, y))
      (fun y ↦ extendIntervalById a b f (p, y)) := by
  intro y
  by_cases hy : y ∈ Icc a b
  · simp only [extendIntervalById, ite_eq_left hy, ite_eq_left (hf hy)]
    exact hinv y hy
  · simp only [extendIntervalById, ite_eq_right hy]

theorem exists_diffeomorph_extension_of_interval_family
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {a b ε : ℝ} (hab : a < b) (hε : 0 < ε)
    {f g : P × ℝ → ℝ} {S : Set P}
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ Icc a b)) (hg : ContDiffOn ℝ ∞ g (S ×ˢ Icc a b))
    (hfmap : ∀ p ∈ S, MapsTo (fun y ↦ f (p, y)) (Icc a b) (Icc a b))
    (hgmap : ∀ p ∈ S, MapsTo (fun y ↦ g (p, y)) (Icc a b) (Icc a b))
    (hleft : ∀ p ∈ S, ∀ y ∈ Icc a b, g (p, f (p, y)) = y)
    (hright : ∀ p ∈ S, ∀ y ∈ Icc a b, f (p, g (p, y)) = y)
    (hfixed : ∀ p ∈ S, ∀ y ∈ Icc a b, y ≤ a + ε ∨ b - ε ≤ y →
      f (p, y) = y ∧ g (p, y) = y) :
    ∃ D : P → Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞,
      ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ D q.1 q.2) (S ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ (D q.1).symm q.2) (S ×ˢ univ) ∧
      ∀ p ∈ S,
        (∀ y, D p y = extendIntervalById a b f (p, y)) ∧
        (∀ y, (D p).symm y = extendIntervalById a b g (p, y)) ∧
        BijOn (D p) (Icc a b) (Icc a b) ∧ ∀ y, 0 < deriv (D p) y := by
  classical
  let e : (Unit → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique Unit ℝ ℝ
  let l : Unit → ℝ := fun _ => a
  let u : Unit → ℝ := fun _ => b
  let f' : P → (Unit → ℝ) → (Unit → ℝ) := fun p x => e.symm (f (p, e x))
  let g' : P → (Unit → ℝ) → (Unit → ℝ) := fun p x => e.symm (g (p, e x))
  have hmem (x : Unit → ℝ) : x ∈ Icc l u ↔ e x ∈ Icc a b := by
    simp only [Set.mem_Icc, Pi.le_def]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa [l, e] using h1 (), by simpa [u, e] using h2 ()⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => by cases i; simpa [l, e] using h1,
        fun i => by cases i; simpa [u, e] using h2⟩
  have hf' : ContDiffOn ℝ ∞ (fun q : P × (Unit → ℝ) => f' q.1 q.2) (S ×ˢ Icc l u) := by
    have hcomp : ContDiffOn ℝ ∞ (fun q : P × (Unit → ℝ) => f (q.1, e q.2))
        (S ×ˢ Icc l u) := by
      apply hf.comp (contDiff_fst.prodMk (e.contDiff.comp contDiff_snd)).contDiffOn
      intro q hq
      exact ⟨hq.1, (hmem q.2).mp hq.2⟩
    exact e.symm.contDiff.comp_contDiffOn hcomp
  have hg' : ContDiffOn ℝ ∞ (fun q : P × (Unit → ℝ) => g' q.1 q.2) (S ×ˢ Icc l u) := by
    have hcomp : ContDiffOn ℝ ∞ (fun q : P × (Unit → ℝ) => g (q.1, e q.2))
        (S ×ˢ Icc l u) := by
      apply hg.comp (contDiff_fst.prodMk (e.contDiff.comp contDiff_snd)).contDiffOn
      intro q hq
      exact ⟨hq.1, (hmem q.2).mp hq.2⟩
    exact e.symm.contDiff.comp_contDiffOn hcomp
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
      g' p (f' p x) = e.symm (g (p, f (p, e x))) := by simp [f', g']
      _ = e.symm (e x) := by rw [hleft p hp (e x) hx]
      _ = x := by simp
  have hright' : ∀ p ∈ S, ∀ x ∈ Icc l u, f' p (g' p x) = x := by
    intro p hp x hx
    rw [hmem] at hx
    calc
      f' p (g' p x) = e.symm (f (p, g (p, e x))) := by simp [f', g']
      _ = e.symm (e x) := by rw [hright p hp (e x) hx]
      _ = x := by simp
  have hfixed' : ∀ p ∈ S, ∀ x ∈ Icc l u,
      (∃ i, x i ≤ l i + ε ∨ u i - ε ≤ x i) → f' p x = x ∧ g' p x = x := by
    intro p hp x hx hcol
    rw [hmem] at hx
    have hcol' : e x ≤ a + ε ∨ b - ε ≤ e x := by
      obtain ⟨i, hi⟩ := hcol
      simpa [l, u, e] using hi
    have hfix := hfixed p hp (e x) hx hcol'
    constructor
    · calc
        f' p x = e.symm (f (p, e x)) := rfl
        _ = e.symm (e x) := by rw [hfix.1]
        _ = x := by simp
    · calc
        g' p x = e.symm (g (p, e x)) := rfl
        _ = e.symm (e x) := by rw [hfix.2]
        _ = x := by simp
  obtain ⟨F, G, hF, hG, hinv, hagree, hout, hsupp⟩ :=
    exists_diffeomorph_extension_of_box_family (ι := Unit) hε hf' hg' hfmap' hgmap'
      hleft' hright' hfixed'
  let F₁ : P → ℝ → ℝ := fun p y => e (F p (e.symm y))
  let G₁ : P → ℝ → ℝ := fun p y => e (G p (e.symm y))
  have hF₁ : ContDiffOn ℝ ∞ (fun q : P × ℝ => F₁ q.1 q.2) (S ×ˢ univ) := by
    have hcomp : ContDiffOn ℝ ∞ (fun q : P × ℝ => F q.1 (e.symm q.2)) (S ×ˢ univ) := by
      apply hF.comp (contDiff_fst.prodMk (e.symm.contDiff.comp contDiff_snd)).contDiffOn
      intro q hq
      exact ⟨hq.1, mem_univ _⟩
    exact e.contDiff.comp_contDiffOn hcomp
  have hG₁ : ContDiffOn ℝ ∞ (fun q : P × ℝ => G₁ q.1 q.2) (S ×ˢ univ) := by
    have hcomp : ContDiffOn ℝ ∞ (fun q : P × ℝ => G q.1 (e.symm q.2)) (S ×ˢ univ) := by
      apply hG.comp (contDiff_fst.prodMk (e.symm.contDiff.comp contDiff_snd)).contDiffOn
      intro q hq
      exact ⟨hq.1, mem_univ _⟩
    exact e.contDiff.comp_contDiffOn hcomp
  have hF₁p (p : P) (hp : p ∈ S) : ContDiff ℝ ∞ (fun y => F₁ p y) :=
    contDiffOn_univ.mp (hF₁.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨hp, mem_univ _⟩))
  have hG₁p (p : P) (hp : p ∈ S) : ContDiff ℝ ∞ (fun y => G₁ p y) :=
    contDiffOn_univ.mp (hG₁.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨hp, mem_univ _⟩))
  have hGF₁ (p : P) (hp : p ∈ S) : Function.LeftInverse (G₁ p) (F₁ p) := by
    intro y
    calc
      G₁ p (F₁ p y) = e (G p (F p (e.symm y))) := by simp [F₁, G₁]
      _ = e (e.symm y) := by rw [(hinv p hp).1]
      _ = y := by simp
  have hFG₁ (p : P) (hp : p ∈ S) : Function.RightInverse (G₁ p) (F₁ p) := by
    intro y
    calc
      F₁ p (G₁ p y) = e (F p (G p (e.symm y))) := by simp [F₁, G₁]
      _ = e (e.symm y) := by rw [(hinv p hp).2]
      _ = y := by simp
  have hF₁_eq (p : P) (hp : p ∈ S) (y : ℝ) :
      F₁ p y = extendIntervalById a b f (p, y) := by
    by_cases hy : y ∈ Icc a b
    · have hx : e.symm y ∈ Icc l u := (hmem (e.symm y)).mpr (by simpa using hy)
      have hFval : F p (e.symm y) = f' p (e.symm y) := (hagree p hp (e.symm y) hx).1
      calc
        F₁ p y = e (F p (e.symm y)) := rfl
        _ = e (f' p (e.symm y)) := by rw [hFval]
        _ = f (p, y) := by simp [f']
        _ = extendIntervalById a b f (p, y) := by
          simp only [extendIntervalById, ite_eq_left hy]
    · have hx : e.symm y ∉ Icc l u := by
        intro h
        exact hy ((hmem (e.symm y)).mp h)
      calc
        F₁ p y = e (F p (e.symm y)) := rfl
        _ = e (e.symm y) := by rw [(hout p hp (e.symm y) hx).1]
        _ = y := by simp
        _ = extendIntervalById a b f (p, y) := by
          simp only [extendIntervalById, ite_eq_right hy]
  have hG₁_eq (p : P) (hp : p ∈ S) (y : ℝ) :
      G₁ p y = extendIntervalById a b g (p, y) := by
    by_cases hy : y ∈ Icc a b
    · have hx : e.symm y ∈ Icc l u := (hmem (e.symm y)).mpr (by simpa using hy)
      have hGval : G p (e.symm y) = g' p (e.symm y) := (hagree p hp (e.symm y) hx).2
      calc
        G₁ p y = e (G p (e.symm y)) := rfl
        _ = e (g' p (e.symm y)) := by rw [hGval]
        _ = g (p, y) := by simp [g']
        _ = extendIntervalById a b g (p, y) := by
          simp only [extendIntervalById, ite_eq_left hy]
    · have hx : e.symm y ∉ Icc l u := by
        intro h
        exact hy ((hmem (e.symm y)).mp h)
      calc
        G₁ p y = e (G p (e.symm y)) := rfl
        _ = e (e.symm y) := by rw [(hout p hp (e.symm y) hx).2]
        _ = y := by simp
        _ = extendIntervalById a b g (p, y) := by
          simp only [extendIntervalById, ite_eq_right hy]
  let D (p : P) : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞ := if hp : p ∈ S then
    { toEquiv :=
        { toFun := F₁ p
          invFun := G₁ p
          left_inv := hGF₁ p hp
          right_inv := hFG₁ p hp }
      contMDiff_toFun := (hF₁p p hp).contMDiff
      contMDiff_invFun := (hG₁p p hp).contMDiff }
    else Diffeomorph.refl 𝓘(ℝ) ℝ ∞
  have hD (p : P) (hp : p ∈ S) (y : ℝ) : D p y = F₁ p y := by
    simp only [D, dite_eq_left hp]; rfl
  have hDi (p : P) (hp : p ∈ S) (y : ℝ) : (D p).symm y = G₁ p y := by
    simp only [D, dite_eq_left hp]; rfl
  have hD_ext (p : P) (hp : p ∈ S) (y : ℝ) :
      D p y = extendIntervalById a b f (p, y) :=
    (hD p hp y).trans (hF₁_eq p hp y)
  have hDi_ext (p : P) (hp : p ∈ S) (y : ℝ) :
      (D p).symm y = extendIntervalById a b g (p, y) :=
    (hDi p hp y).trans (hG₁_eq p hp y)
  refine ⟨D, hF₁.congr (fun q hq ↦ hD q.1 hq.1 q.2),
    hG₁.congr (fun q hq ↦ hDi q.1 hq.1 q.2), fun p hp ↦ ⟨hD_ext p hp, hDi_ext p hp, ?_, ?_⟩⟩
  · have hDf (y : ℝ) (hy : y ∈ Icc a b) : D p y = f (p, y) := by
      rw [hD p hp, hF₁_eq p hp]
      exact ite_eq_left hy
    refine ⟨fun y hy ↦ (hDf y hy).symm ▸ hfmap p hp hy, (D p).injective.injOn, ?_⟩
    intro y hy
    exact ⟨g (p, y), hgmap p hp hy, (hDf _ (hgmap p hp hy)).trans (hright p hp y hy)⟩
  · have hend : F₁ p a = a ∧ F₁ p b = b := by
      constructor
      · rw [hF₁_eq p hp]
        simpa only [extendIntervalById, ite_eq_left (left_mem_Icc.mpr hab.le)] using
          (hfixed p hp a (left_mem_Icc.mpr hab.le) (Or.inl (by linarith))).1
      · rw [hF₁_eq p hp]
        simpa only [extendIntervalById, ite_eq_left (right_mem_Icc.mpr hab.le)] using
          (hfixed p hp b (right_mem_Icc.mpr hab.le) (Or.inr (by linarith))).1
    have hmono : StrictMono (fun y ↦ F₁ p y) := by
      rcases (hF₁p p hp).continuous.strictMono_of_inj (hGF₁ p hp).injective with hm | hm
      · exact hm
      · have h := hm hab
        change F₁ p b < F₁ p a at h
        rw [hend.1, hend.2] at h
        exact (hab.asymm h).elim
    intro y
    have hfun : (D p : ℝ → ℝ) = fun y => F₁ p y := funext (hD p hp)
    rw [hfun]
    exact deriv_pos_of_monotone_left_inverse ((hF₁p p hp).differentiable (by simp))
      ((hG₁p p hp).differentiable (by simp)) (hGF₁ p hp) hmono.monotone y

end DifferentialGeometry.Analysis

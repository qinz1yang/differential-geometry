import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleLevels
import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.CoordSubmersion
import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.Def
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.TietzeExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter
open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm morseNormalForm negPart posPart
  recombine)
open scoped Manifold ContDiff _root_.Topology

noncomputable section

namespace DifferentialGeometry.Topology

namespace GradientLikeStrip
variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {f : M → ℝ} {a b : ℝ} {crit : Finset M}

theorem whitneyChart_of_frame (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {p q : M} (hp : p ∈ crit) (hq : q ∈ crit) {ℓ : ℕ} (hkp : (D.chart p hp).k = ℓ)
    (hkq : (D.chart q hq).k = ℓ + 1) (h6 : 6 ≤ n) (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n)
    {ε c : ℝ} (hv : D.sardValid ε p hq hp) (hc₁ : f p + ε < c) (hc₂ : c < f q - ε)
    (hrm : ∀ x hx, D.rm x hx ^ 2 < 2 * |f x - c|) {x₁ x₂ : M}
    (Wd : D.WhitneyDisc c hp hq ε x₁ x₂) (Ys : Fin (n - 3) → LevelField I f)
    (hframe : ∀ y ∈ whitneyHalf, Function.Injective (fun v : Fin (n - 1) → ℝ =>
        mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y (fun i => coordN v i) +
          ∑ j : Fin (n - 3), coordN v (2 + j) • (Ys j).Y (Wd.ψ y)))
    (hA : ∀ y ∈ Wd.W, y 1 = 0 → ∃ N ∈ 𝓝 (Wd.ψ y), ∀ z ∈ N, ∀ j : Fin (n - 3), (j : ℕ) + 1 < ℓ →
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε) z
          ((Ys j).Y z) = 0)
    (hB : ∀ y ∈ Wd.W, y 0 ^ 2 + y 1 ^ 2 = 1 → ∃ N ∈ 𝓝 (Wd.ψ y), ∀ z ∈ N, ∀ j : Fin (n - 3),
        ℓ ≤ (j : ℕ) + 1 →
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε) z
          ((Ys j).Y z) = 0) :
    ∃ η κ : ℝ, 0 < η ∧ ∃ Ch : D.CollarChart c κ, Ch.U = whitneyDom (n - 1) η ∧
      (∀ y ∈ whitneyDom (n - 1) η, Ch.φ y ∈ D.leftSphere q hq ε c ↔ y ∈ whitneyA (n - 1) ℓ) ∧
      (∀ y ∈ whitneyDom (n - 1) η, Ch.φ y ∈ D.rightSphere p hp ε c ↔ y ∈ whitneyB (n - 1) ℓ) ∧
      Ch.φ (whitneyPt (n - 1) (-1)) = x₁ ∧ Ch.φ (whitneyPt (n - 1) 1) = x₂ := by
  classical
  have hcoordF : ∀ (y : Fin (n - 1) → ℝ) (k : Fin (n - 1)), coordN y k = y k := by
    intro y k
    simp [coordN, k.isLt]
  have habs : ∀ x b : ℝ, x ∈ uIcc 0 b → |x| ≤ |b| := by
    intro x b h
    rcases mem_uIcc.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]
      exact h2
    · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]
      linarith
  have hcoordc : ∀ j, Continuous (fun y : Fin (n - 1) → ℝ => coordN y j) := by
    intro j
    unfold coordN
    split_ifs with h
    · exact continuous_apply _
    · exact continuous_const
  obtain ⟨emb, hemb⟩ : ∃ emb : (Fin 2 → ℝ) → (Fin (n - 1) → ℝ), ∀ u (i : Fin (n - 1)),
      emb u i = if (i : ℕ) = 0 then u 0 else if (i : ℕ) = 1 then u 1 else 0 :=
    ⟨fun u i => if (i : ℕ) = 0 then u 0 else if (i : ℕ) = 1 then u 1 else 0, fun _ _ => rfl⟩
  have hemb0 : ∀ u, coordN (emb u) 0 = u 0 := by
    intro u; simp [coordN, hemb, show 0 < n - 1 by omega]
  have hemb1 : ∀ u, coordN (emb u) 1 = u 1 := by
    intro u; simp [coordN, hemb, show 1 < n - 1 by omega]
  have hembj : ∀ u (j : ℕ), 2 ≤ j → coordN (emb u) j = 0 := by
    intro u j hj
    unfold coordN
    split_ifs with h
    · rw [hemb]; simp only [show j ≠ 0 by omega, show j ≠ 1 by omega, ↓reduceIte]
    · rfl
  have hembb : ∀ u, (fun i : Fin 2 => coordN (emb u) i) = u := by
    intro u
    funext i
    fin_cases i
    · exact hemb0 u
    · exact hemb1 u
  have hembc : Continuous emb := by
    apply continuous_pi
    intro i
    have : (fun u => emb u i) = fun u : Fin 2 → ℝ =>
        if (i : ℕ) = 0 then u 0 else if (i : ℕ) = 1 then u 1 else 0 := funext fun u => hemb u i
    rw [this]
    split_ifs
    · exact continuous_apply _
    · exact continuous_apply _
    · exact continuous_const
  have hHc : IsCompact whitneyHalf := by
    apply Metric.isCompact_of_isClosed_isBounded
    · change IsClosed {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≤ 1 ∧ 0 ≤ y 1}
      exact (isClosed_le (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))
        continuous_const).inter (isClosed_le continuous_const (continuous_apply 1))
    · refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset ?_
      intro y hy
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      have h := hy.1
      have h0 := sq_nonneg (y 0)
      have h1 := sq_nonneg (y 1)
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one] <;>
        linarith only [h, h0, h1]
  have hcN : ∀ (z : Fin (n - 1) → ℝ) (k : ℕ) (hk : k < n - 1), coordN z k = z ⟨k, hk⟩ := by
    intro z k hk
    simp [coordN, hk]
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin (n - 1), (i0 : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨i1, hi1⟩ : ∃ i1 : Fin (n - 1), (i1 : ℕ) = 1 := ⟨⟨1, by omega⟩, rfl⟩
  have hc0 : ∀ z : Fin (n - 1) → ℝ, coordN z 0 = z i0 := fun z => by
    rw [hcN z 0 (by omega)]; congr 1; exact Fin.ext hi0.symm
  have hc1 : ∀ z : Fin (n - 1) → ℝ, coordN z 1 = z i1 := fun z => by
    rw [hcN z 1 (by omega)]; congr 1; exact Fin.ext hi1.symm
  have hcases : ∀ i : Fin (n - 1), i = i0 ∨ i = i1 ∨ 2 ≤ (i : ℕ) := by
    intro i
    rcases Nat.lt_or_ge (i : ℕ) 2 with h | h
    · rcases Nat.lt_or_ge (i : ℕ) 1 with h' | h'
      · exact Or.inl (Fin.ext (by omega))
      · exact Or.inr (Or.inl (Fin.ext (by omega)))
    · exact Or.inr (Or.inr h)
  have hwp : ∀ σ : ℝ, whitneyPt (n - 1) σ = emb ![σ, 0] := by
    intro σ
    funext i
    rw [hemb]
    simp only [whitneyPt]
    by_cases h0 : (i : ℕ) = 0
    · simp only [h0, ↓reduceIte, Matrix.cons_val_zero]
    · by_cases h1 : (i : ℕ) = 1
      · simp only [h1, one_ne_zero, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
      · simp only [h0, h1, ↓reduceIte]
  have happrox : ∀ η : ℝ, 0 < η → ∀ y ∈ whitneyDom (n - 1) η, ∃ u ∈ whitneyHalf, dist y (emb u) < η ∧
      (coordN y 1 = 0 → u 1 = 0) := by
    intro η hη y hy
    obtain ⟨hy01, hy1, hyj⟩ := hy
    have hr0 : 0 < 1 + η := by linarith only [hη]
    have hy0a : |coordN y 0| < 1 + η :=
      abs_lt_of_sq_lt_sq (by linarith only [hy01, sq_nonneg (coordN y 1)]) hr0.le
    have hy1a : |coordN y 1| < 1 + η :=
      abs_lt_of_sq_lt_sq (by linarith only [hy01, sq_nonneg (coordN y 0)]) hr0.le
    have hshrink : ∀ x : ℝ, |x| < 1 + η → |x - x / (1 + η)| < η := by
      intro x hx
      have e1 : x - x / (1 + η) = x * (η / (1 + η)) := by field_simp; ring
      have hq : 0 < η / (1 + η) := div_pos hη hr0
      rw [e1, abs_mul, abs_of_pos hq]
      calc |x| * (η / (1 + η)) < (1 + η) * (η / (1 + η)) := mul_lt_mul_of_pos_right hx hq
        _ = η := by field_simp
    refine ⟨![coordN y 0 / (1 + η), max (coordN y 1) 0 / (1 + η)], ?_, ?_, ?_⟩
    · change (coordN y 0 / (1 + η)) ^ 2 + (max (coordN y 1) 0 / (1 + η)) ^ 2 ≤ 1 ∧
        0 ≤ max (coordN y 1) 0 / (1 + η)
      have hm : max (coordN y 1) 0 ^ 2 ≤ coordN y 1 ^ 2 := by
        rcases le_total (coordN y 1) 0 with h | h
        · rw [max_eq_right h, zero_pow two_ne_zero]; exact sq_nonneg _
        · rw [max_eq_left h]
      constructor
      · rw [div_pow, div_pow, ← add_div, div_le_one (by positivity)]
        linarith only [hm, hy01]
      · exact div_nonneg (le_max_right _ _) hr0.le
    · rw [dist_pi_lt_iff hη]
      intro i
      rw [hemb, Real.dist_eq]
      rcases hcases i with rfl | rfl | hi
      · simp only [hi0, ↓reduceIte, Matrix.cons_val_zero]
        rw [← hc0 y]
        exact hshrink _ hy0a
      · simp only [hi1, one_ne_zero, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [← hc1 y]
        rcases le_total (coordN y 1) 0 with h | h
        · rw [max_eq_right h, zero_div, sub_zero, abs_of_nonpos h]
          linarith only [hy1]
        · rw [max_eq_left h]
          exact hshrink _ hy1a
      · simp only [show (i : ℕ) ≠ 0 by omega, show (i : ℕ) ≠ 1 by omega, ↓reduceIte, sub_zero]
        rw [← hcoordF y i]
        exact hyj i hi
    · intro h
      change max (coordN y 1) 0 / (1 + η) = 0
      rw [h, max_self, zero_div]
  have happroxB : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ y ∈ whitneyDom (n - 1) η, y ∈ whitneyB (n - 1) ℓ →
      ∃ u ∈ whitneyHalf, u 0 ^ 2 + u 1 ^ 2 = 1 ∧ dist y (emb u) < η := by
    intro η hη hη1 y hy hyB
    obtain ⟨hy01, hy1, hyj⟩ := hy
    have hcirc : coordN y 0 ^ 2 + coordN y 1 ^ 2 = 1 := hyB.1
    have hfar : ∀ i : Fin (n - 1), 2 ≤ (i : ℕ) → |y i - emb ![0, 0] i| < η := by
      intro i hi
      rw [hemb]
      simp only [show (i : ℕ) ≠ 0 by omega, show (i : ℕ) ≠ 1 by omega, ↓reduceIte, sub_zero]
      rw [← hcoordF y i]
      exact hyj i hi
    have hfar' : ∀ u : Fin 2 → ℝ, ∀ i : Fin (n - 1), 2 ≤ (i : ℕ) → |y i - emb u i| < η := by
      intro u i hi
      have h := hfar i hi
      rw [hemb] at h ⊢
      simp only [show (i : ℕ) ≠ 0 by omega, show (i : ℕ) ≠ 1 by omega, ↓reduceIte] at h ⊢
      exact h
    rcases le_total 0 (coordN y 1) with h1 | h1
    · refine ⟨![coordN y 0, coordN y 1], (by change _ ≤ _ ∧ _; exact ⟨hcirc.le, h1⟩), hcirc, ?_⟩
      rw [dist_pi_lt_iff hη]
      intro i
      rw [Real.dist_eq]
      rcases hcases i with rfl | rfl | hi
      · rw [hemb]; simp only [hi0, ↓reduceIte, Matrix.cons_val_zero]
        rw [← hc0 y, sub_self, abs_zero]; exact hη
      · rw [hemb]; simp only [hi1, one_ne_zero, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [← hc1 y, sub_self, abs_zero]; exact hη
      · exact hfar' _ i hi
    · have hy1sq : coordN y 1 ^ 2 < η := by
        have h2 : coordN y 1 ^ 2 < η ^ 2 := by
          rw [sq_lt_sq, abs_of_pos hη, abs_lt]; exact ⟨hy1, by linarith only [h1, hη]⟩
        have h3 : η ^ 2 ≤ η := by rw [sq]; exact mul_le_of_le_one_right hη.le hη1
        linarith only [h2, h3]
      have hy0le : |coordN y 0| ≤ 1 :=
        (sq_le_one_iff_abs_le_one _).1 (by linarith only [hcirc, sq_nonneg (coordN y 1)])
      have hy0sq : coordN y 0 ^ 2 ≤ |coordN y 0| := by
        rw [← sq_abs]
        have := mul_le_mul_of_nonneg_left hy0le (abs_nonneg (coordN y 0))
        rw [mul_one] at this
        rw [sq]; exact this
      set σ : ℝ := if 0 ≤ coordN y 0 then 1 else -1 with hσ
      have hσ1 : σ ^ 2 = 1 := by rw [hσ]; split_ifs <;> norm_num
      have hσd : |coordN y 0 - σ| < η := by
        rw [hσ]
        split_ifs with h0
        · rw [abs_of_nonneg h0] at hy0sq hy0le
          rw [abs_of_nonpos (by linarith only [hy0le])]
          linarith only [hy0sq, hcirc, hy1sq]
        · rw [abs_of_neg (not_le.1 h0)] at hy0sq hy0le
          rw [abs_of_nonneg (by linarith only [hy0le])]
          linarith only [hy0sq, hcirc, hy1sq]
      refine ⟨![σ, 0], (by change σ ^ 2 + (0 : ℝ) ^ 2 ≤ 1 ∧ (0 : ℝ) ≤ 0; constructor <;> linarith only [hσ1]),
        by change σ ^ 2 + (0 : ℝ) ^ 2 = 1; linarith only [hσ1], ?_⟩
      rw [dist_pi_lt_iff hη]
      intro i
      rw [Real.dist_eq]
      rcases hcases i with rfl | rfl | hi
      · rw [hemb]; simp only [hi0, ↓reduceIte, Matrix.cons_val_zero]
        rw [← hc0 y]; exact hσd
      · rw [hemb]; simp only [hi1, one_ne_zero, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [← hc1 y, sub_zero, abs_of_nonpos h1]; linarith only [hy1]
      · exact hfar' _ i hi
  have hdomo : ∀ η : ℝ, 0 < η → IsOpen (whitneyDom (n - 1) η) := by
    intro η hη
    have e1 : whitneyDom (n - 1) η =
        {y | coordN y 0 ^ 2 + coordN y 1 ^ 2 < (1 + η) ^ 2} ∩ {y | -η < coordN y 1} ∩
          ⋂ i : Fin (n - 1), {y | 2 ≤ (i : ℕ) → |y i| < η} := by
      ext y
      simp only [whitneyDom, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      constructor
      · rintro ⟨h0, h1, hj⟩
        exact ⟨⟨h0, h1⟩, fun i hi => by rw [← hcoordF y i]; exact hj i hi⟩
      · rintro ⟨⟨h0, h1⟩, hi⟩
        refine ⟨h0, h1, fun j hj => ?_⟩
        by_cases h : j < n - 1
        · rw [hcN y j h]; exact hi ⟨j, h⟩ hj
        · simp only [coordN, h, ↓reduceDIte, abs_zero]; exact hη
    rw [e1]
    refine ((isOpen_lt (((hcoordc 0).pow 2).add ((hcoordc 1).pow 2)) continuous_const).inter
      (isOpen_lt continuous_const (hcoordc 1))).inter (isOpen_iInter_of_finite fun i => ?_)
    by_cases hi : 2 ≤ (i : ℕ)
    · simp only [hi, true_implies]
      exact isOpen_lt (continuous_abs.comp (continuous_apply i)) continuous_const
    · simp only [hi, false_implies, ofPred_true]
      exact isOpen_univ
  have hε : 0 < ε := hv.1
  have hrmp : 2 * ε < D.rm p hp ^ 2 := by linarith only [hv.2.2.2.1, hε]
  have hrmq : 2 * ε < D.rm q hq ^ 2 := by linarith only [hv.2.2.2.2.1, hε]
  have hUall := hv.2.2.2.2.2.2
  have hpS : f p ∈ Ioo a b :=
    D.inStrip p hp ⟨0, (D.chart p hp).zero_mem_ball, (D.chart p hp).hχ0⟩
  have hqS : f q ∈ Ioo a b :=
    D.inStrip q hq ⟨0, (D.chart q hq).zero_mem_ball, (D.chart q hq).hχ0⟩
  have hac : a ≤ c := by linarith only [hpS.1, hc₁, hε]
  have hcb : c ≤ b := by linarith only [hqS.2, hc₂, hε]
  have hcq : c ≤ f q - ε := hc₂.le
  have hpc : f p + ε ≤ c := hc₁.le
  have hUL : ∀ y, f y ∈ Icc c (f q - ε) → ∀ x hx, y ∉ D.smallBall x hx := fun y hy =>
    hUall y ⟨by linarith only [hy.1, hc₁], hy.2⟩
  have hUR : ∀ y, f y ∈ Icc (f p + ε) c → ∀ x hx, y ∉ D.smallBall x hx := fun y hy =>
    hUall y ⟨hy.1, by linarith only [hy.2, hc₂]⟩
  obtain ⟨κ, hκ, hκa, hκb, hκrm⟩ : ∃ κ : ℝ, 0 < κ ∧ a ≤ c - κ ∧ c + κ ≤ b ∧
      ∀ x (hx : x ∈ crit), D.rm x hx ^ 2 / 2 + κ < |f x - c| := by
    have h1 : ∀ x ∈ crit, ∀ᶠ κ in 𝓝 (0 : ℝ), ∀ hx : x ∈ crit,
        D.rm x hx ^ 2 / 2 + κ < |f x - c| := by
      intro x hx
      have h0 : D.rm x hx ^ 2 / 2 + 0 < |f x - c| := by linarith only [hrm x hx]
      have hc : Continuous (fun κ : ℝ => D.rm x hx ^ 2 / 2 + κ) := by fun_prop
      filter_upwards [(hc.tendsto 0).eventually (gt_mem_nhds h0)] with κ hκ _
      exact hκ
    have h2 := (Filter.eventually_all_finset crit).2 h1
    have h3 : ∀ᶠ κ in 𝓝 (0 : ℝ), κ < c - a ∧ κ < b - c :=
      (gt_mem_nhds (by linarith only [hpS.1, hc₁, hε] : (0 : ℝ) < c - a)).and
        (gt_mem_nhds (by linarith only [hqS.2, hc₂, hε] : (0 : ℝ) < b - c))
    obtain ⟨κ, ⟨hκ2, hκ3⟩, hκ0⟩ :=
      (((h2.and h3).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin :
        ∀ᶠ κ in 𝓝[>] (0 : ℝ), _ ∧ κ ∈ Ioi 0).exists
    exact ⟨κ, hκ0, by linarith only [hκ3.1], by linarith only [hκ3.2], fun x hx => hκ2 x hx hx⟩
  have hstrip : a ≤ c - κ ∧ c + κ ≤ b := ⟨hκa, hκb⟩
  have hmodel : ∀ x (hx : x ∈ crit), ∀ z ∈ (D.chart x hx).χ '' {w | morseNorm n w < D.rm x hx},
      f z ∉ Icc (c - κ) (c + κ) := by
    rintro x hx _ ⟨w, hw, rfl⟩ hz
    have hwR : morseNorm n w ≤ (D.chart x hx).R := (show morseNorm n w < D.rm x hx from hw).le.trans
      (D.hrm x hx).2
    have hfz := (D.chart x hx).hnorm w hwR
    rw [DifferentialGeometry.Topology.Morse.CellAttachment.morseNormalForm_split] at hfz
    have hsq := DifferentialGeometry.Topology.Morse.CellAttachment.morseNorm_sq_eq_negPart_add_posPart
      (D.chart x hx).hk w
    have hw0 : 0 ≤ morseNorm n w := ModelField.morseNorm_nonneg w
    have hwlt : morseNorm n w ^ 2 < D.rm x hx ^ 2 :=
      pow_lt_pow_left₀ (show morseNorm n w < D.rm x hx from hw) hw0 two_ne_zero
    have hdiff : |f ((D.chart x hx).χ w) - f x| < D.rm x hx ^ 2 / 2 := by
      have hP0 := sq_nonneg ‖negPart (D.chart x hx).hk w‖
      have hN0 := sq_nonneg ‖posPart (D.chart x hx).hk w‖
      rw [hfz, abs_lt]
      constructor <;> linarith only [hsq, hwlt, hP0, hN0]
    have h1 := hκrm x hx
    have h2 : |f x - c| ≤ |f x - f ((D.chart x hx).χ w)| + |f ((D.chart x hx).χ w) - c| :=
      abs_sub_le _ _ _
    rw [abs_sub_comm (f x) (f ((D.chart x hx).χ w))] at h2
    have h3 : |f ((D.chart x hx).χ w) - c| ≤ κ := abs_le.2 ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    linarith only [h1, h2, h3, hdiff]
  have hflow0 : ∀ (Z : LevelField I f) (x : M), Z.flow 0 x = x := fun Z x =>
    DifferentialGeometry.Analysis.ODE.curveAt_zero _ _ x
  have hflowC : ∀ (Z : LevelField I f) (x : M), IsMIntegralCurve (fun t => Z.flow t x) Z.Y :=
    fun Z x => DifferentialGeometry.Analysis.ODE.curveAt_integralCurve _ _ x
  have hFL : ∀ (s : ℕ) (G : M → EuclideanSpace ℝ (Fin s)) (R : Set M),
      (∀ z ∈ R, MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G z) →
      ∀ (r : ℕ) (Z : Fin r → LevelField I f) (t : ℕ → ℝ) (x : M),
      (∀ s' : ℕ → ℝ, (∀ j, s' j ∈ uIcc 0 (t j)) →
        (List.finRange r).foldl (fun x j => (Z j).flow (s' j) x) x ∈ R) →
      (∀ j : Fin r, t j ≠ 0 → ∀ z ∈ R,
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G z ((Z j).Y z) = 0) →
      G ((List.finRange r).foldl (fun x j => (Z j).flow (t j) x) x) = G x := by
    intro s G R hGR r
    have : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin s)) := IsBoundedSMul.continuousSMul
    induction r with
    | zero => intro Z t x _ _; simp
    | succ r ih =>
      intro Z t x hreg htan
      have hdec : ∀ t' : ℕ → ℝ,
          (List.finRange (r + 1)).foldl (fun x j => (Z j).flow (t' j) x) x =
            (Z (Fin.last r)).flow (t' r) ((List.finRange r).foldl
              (fun x j => (Z (Fin.castSucc j)).flow (t' j) x) x) := by
        intro t'
        rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
        simp
      have hcongr : ∀ t' t'' : ℕ → ℝ, (∀ j, j < r → t' j = t'' j) →
          (List.finRange r).foldl (fun x j => (Z (Fin.castSucc j)).flow (t' j) x) x =
          (List.finRange r).foldl (fun x j => (Z (Fin.castSucc j)).flow (t'' j) x) x := by
        intro t' t'' h
        apply List.foldl_ext
        intro a j _
        rw [h j j.isLt]
      set z := (List.finRange r).foldl (fun x j => (Z (Fin.castSucc j)).flow (t j) x) x with hz
      have hIH : G z = G x := by
        apply ih (fun j => Z (Fin.castSucc j)) t x
        · intro s' hs'
          have h1 := hreg (Function.update s' r 0) (by
            intro j
            by_cases hj : j = r
            · subst hj; simp
            · rw [Function.update_of_ne hj]; exact hs' j)
          rw [hdec, Function.update_self, hflow0] at h1
          rwa [hcongr (Function.update s' r 0) s'
            (fun j hj => Function.update_of_ne (ne_of_lt hj) _ _)] at h1
        · intro j hj z hz
          exact htan (Fin.castSucc j) (by simpa using hj) z hz
      rw [hdec, ← hz, ← hIH]
      by_cases ht : t r = 0
      · rw [ht, hflow0]
      have htanL := htan (Fin.last r) (by simpa using ht)
      set c : ℝ → M := fun u => (Z (Fin.last r)).flow u z with hc
      have hcR : ∀ u ∈ uIcc 0 (t r), c u ∈ R := by
        intro u hu
        have h1 := hreg (Function.update t r u) (by
          intro j
          by_cases hj : j = r
          · subst hj; simpa using hu
          · rw [Function.update_of_ne hj]; exact right_mem_uIcc)
        rw [hdec, Function.update_self, hcongr (Function.update t r u) t
          (fun j hj => Function.update_of_ne (ne_of_lt hj) _ _)] at h1
        exact h1
      have hderiv : ∀ u ∈ uIcc 0 (t r), HasDerivAt (G ∘ c) 0 u := by
        intro u hu
        have hGd := (hGR _ (hcR u hu)).hasMFDerivAt
        have hcomp := hGd.comp u (hflowC (Z (Fin.last r)) z u)
        have h2 := hasMFDerivAt_iff_hasFDerivAt.mp hcomp
        rw [hasDerivAt_iff_hasFDerivAt]
        refine h2.congr_fderiv ?_
        apply ContinuousLinearMap.ext
        intro w
        have h0 := htanL _ (hcR u hu)
        change mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (c u) ((show ℝ from w) • (Z (Fin.last r)).Y (c u)) =
          (ContinuousLinearMap.toSpanSingleton ℝ (0 : EuclideanSpace ℝ (Fin s))) w
        rw [map_smul, h0, smul_zero]
        exact (smul_zero (show ℝ from w)).symm
      have hconst : ∀ u ∈ Icc (0 ⊓ t r) (0 ⊔ t r), (G ∘ c) u = (G ∘ c) (0 ⊓ t r) := by
        apply constant_of_has_deriv_right_zero
        · intro u hu; exact (hderiv u hu).continuousAt.continuousWithinAt
        · intro u hu; exact (hderiv u (Ico_subset_Icc_self hu)).hasDerivWithinAt
      have h0 := hconst 0 left_mem_uIcc
      have h1 := hconst (t r) right_mem_uIcc
      have h3 : (G ∘ c) (t r) = (G ∘ c) 0 := h1.trans h0.symm
      simpa [hc, hflow0] using h3
  have hLA : ∀ (s : ℕ) (A : (Fin (n - 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (dg : (Fin n → ℝ) →ₗ[ℝ] ℝ)
      (dG : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin s)), Function.Injective A →
      (∀ u, dg (A u) = 0) → dg ≠ 0 → (∀ w, ∃ v, dg v = 0 ∧ dG v = w) →
      ∀ e : Fin s → Fin (n - 1), Function.Injective e →
      (∀ q, q ∉ Set.range e → dG (A (fun j => if q = j then 1 else 0)) = 0) →
      ∀ v : Fin (n - 1) → ℝ, (∀ q, q ∉ Finset.univ.image e → v q = 0) → dG (A v) = 0 → v = 0 := by
    intro s A dg dG hA hdgA hdg0 hsurj e he hoff v hv hAv
    have hn1 : 1 ≤ n := by omega
    have hle : LinearMap.range A ≤ LinearMap.ker dg := by
      rintro _ ⟨u, rfl⟩
      exact hdgA u
    have hrA : Module.finrank ℝ (LinearMap.range A) = n - 1 := by
      rw [LinearMap.finrank_range_of_inj hA, Module.finrank_fin_fun]
    obtain ⟨v₀, hv₀⟩ : ∃ v₀, dg v₀ ≠ 0 := by
      by_contra h
      exact hdg0 (LinearMap.ext fun v => not_not.1 fun hv => h ⟨v, hv⟩)
    have hdgs : LinearMap.range dg = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro r
      refine ⟨(r / dg v₀) • v₀, ?_⟩
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv₀]
    have hrk := LinearMap.finrank_range_add_finrank_ker dg
    rw [hdgs, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
    have heq : LinearMap.range A = LinearMap.ker dg :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [hrA]; omega)
    have hLs : ∀ w, ∃ u, dG (A u) = w := by
      intro w
      obtain ⟨v, hv1, hv2⟩ := hsurj w
      have : v ∈ LinearMap.range A := by rw [heq]; exact hv1
      obtain ⟨u, rfl⟩ := this
      exact ⟨u, hv2⟩
    let Lm : (Fin (n - 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) := dG ∘ₗ A
    let M' : (Fin s → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) :=
      { toFun := fun u => ∑ i, u i • Lm (fun j => if e i = j then 1 else 0)
        map_add' := by
          intro u u'
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := by
          intro c u
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
    have hLmv : ∀ v, Lm v = M' (fun i => v (e i)) := by
      intro v
      rw [LinearMap.pi_apply_eq_sum_univ Lm v]
      change _ = ∑ i, v (e i) • Lm (fun j => if e i = j then 1 else 0)
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)), Finset.sum_image]
      · intro i _ i' _ h
        exact he h
      · intro q _ hq
        have : q ∉ Set.range e := by
          rintro ⟨i, rfl⟩
          exact hq (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        change v q • dG (A _) = 0
        rw [hoff q this, smul_zero]
    have hMs : Function.Surjective M' := by
      intro w
      obtain ⟨u, hu⟩ := hLs w
      exact ⟨fun i => u (e i), by rw [← hLmv]; exact hu⟩
    have hMi : Function.Injective M' :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2 hMs
    have hz : (fun i => v (e i)) = 0 := by
      apply hMi
      rw [← hLmv, map_zero]
      exact hAv
    funext q
    by_cases hq : q ∈ Finset.univ.image e
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
      exact congr_fun hz i
    · exact hv q hq
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin (n - 1) → ℝ) → M, Φ = flowChart 2 (n - 3) Ys Wd.ψ := ⟨_, rfl⟩
  obtain ⟨hsm, hlev, hder⟩ := flowChart_spec (m := n - 1) hf (show n - 1 = 2 + (n - 3) by omega)
    Ys Wd.ψ Wd.isOpen_W Wd.smooth
  set W' : Set (Fin (n - 1) → ℝ) := {y | (fun i : Fin 2 => coordN y i) ∈ Wd.W} with hW'
  have hbasec : Continuous (fun y : Fin (n - 1) → ℝ => fun i : Fin 2 => coordN y i) :=
    continuous_pi fun i => hcoordc i
  have hW'o : IsOpen W' := Wd.isOpen_W.preimage hbasec
  have hΦsm : ContMDiffOn 𝓘(ℝ, Fin (n - 1) → ℝ) I ∞ Φ W' := by rw [hΦ]; exact hsm
  have hΦcont : ContinuousOn Φ W' := hΦsm.continuousOn
  have hΦlevW : ∀ y ∈ W', f (Φ y) = c := fun y hy => by rw [hΦ, hlev]; exact Wd.level _ hy
  have hΦfold : ∀ y, Φ y = (List.finRange (n - 3)).foldl
      (fun x j => (Ys j).flow (coordN y (2 + j)) x) (Wd.ψ fun i => coordN y i) := fun y => by
    rw [hΦ]; rfl
  have hfold0 : ∀ (l : List (Fin (n - 3))) (x : M), l.foldl (fun x j => (Ys j).flow 0 x) x = x := by
    intro l
    induction l with
    | nil => intro x; rfl
    | cons j l ih => intro x; rw [List.foldl_cons, hflow0]; exact ih x
  have hΦemb : ∀ u, Φ (emb u) = Wd.ψ u := by
    intro u
    rw [hΦfold, hembb]
    have : (fun x (j : Fin (n - 3)) => (Ys j).flow (coordN (emb u) (2 + j)) x) =
        fun x j => (Ys j).flow 0 x := by
      funext x j; rw [hembj u _ (by omega)]
    rw [this, hfold0]
  have hembW' : ∀ u ∈ Wd.W, emb u ∈ W' := fun u hu => by
    change (fun i : Fin 2 => coordN (emb u) i) ∈ Wd.W
    rw [hembb]; exact hu
  have hΦd : ∀ u ∈ Wd.W, ∀ v, mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I Φ (emb u) v =
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ u (fun i => coordN v i) +
        ∑ j : Fin (n - 3), coordN v (2 + j) • (Ys j).Y (Wd.ψ u) := by
    intro u hu v
    have h := hder (emb u) (hembW' u hu) (fun j hj => hembj u j hj) v
    rw [hembb] at h
    rw [hΦ]
    exact h
  have hΦimm : ∀ u ∈ whitneyHalf,
      Function.Injective (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I Φ (emb u)) := by
    intro u hu v w hvw
    apply hframe u hu
    have h1 := hΦd u (Wd.half_subset hu) v
    have h2 := hΦd u (Wd.half_subset hu) w
    simp only
    rw [← h1, ← h2]
    exact hvw
  have hK₀c : IsCompact (emb '' whitneyHalf) := hHc.image hembc
  have hK₀W' : emb '' whitneyHalf ⊆ W' := by
    rintro _ ⟨u, hu, rfl⟩; exact hembW' u (Wd.half_subset hu)
  obtain ⟨U₀, hU₀o, hK₀U₀, hU₀W', hU₀ch⟩ := D.exists_collarChart_of_injOn hf hκ hstrip hmodel Φ
    hW'o hΦsm hΦlevW hK₀c hK₀W' (by rintro _ ⟨u, hu, rfl⟩; exact hΦimm u hu)
    (by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩ h
      rw [hΦemb, hΦemb] at h
      rw [Wd.inj (Wd.half_subset hu) (Wd.half_subset hu') h])
  obtain ⟨δU, hδU, hUsub⟩ := hK₀c.exists_thickening_subset_open hU₀o hK₀U₀
  clear hsm hlev hder hΦ hmodel hκrm hframe
  have hblock : ∀ (s : ℕ) (G : M → EuclideanSpace ℝ (Fin s)) (O : Set M), IsOpen O →
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) ∞ G O →
      ∀ (P : (Fin (n - 1) → ℝ) → (Fin (n - 1) → ℝ)) (z₀ : Fin (n - 1) → ℝ) (u₀ : Fin 2 → ℝ),
      Continuous P → ContDiffAt ℝ 1 P z₀ → Function.Injective (fderiv ℝ P z₀) →
      P z₀ = emb u₀ → u₀ ∈ whitneyHalf → Wd.ψ u₀ ∈ O →
      mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ u₀) ≠ 0 →
      (∀ w : EuclideanSpace ℝ (Fin s), ∃ v : TangentSpace I (Wd.ψ u₀),
        mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ u₀) v = 0 ∧
          mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (Wd.ψ u₀) v = w) →
      ∀ (T : Fin (n - 3) → Prop),
      (∃ N ∈ 𝓝 (Wd.ψ u₀), ∀ z ∈ N, ∀ j, T j →
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G z ((Ys j).Y z) = 0) →
      ∀ e : Fin s → Fin (n - 1), Function.Injective e →
      (∀ᶠ z in 𝓝 z₀, (∀ i, z (e i) = z₀ (e i)) →
        (fun i : Fin 2 => coordN (P z) i) ∈ Wd.W ∧
          G (Wd.ψ (fun i : Fin 2 => coordN (P z) i)) = 0 ∧
          ∀ j : Fin (n - 3), coordN (P z) (2 + j) ≠ 0 → T j) →
      ∀ᶠ z in 𝓝 z₀, (G (Φ (P z)) = 0 ↔ ∀ i, z (e i) = z₀ (e i)) := by
    intro s G O hO hGs P z₀ u₀ hPc hPd hPinj hPz₀ hu₀ hψO hdg hsurj T hN e he hPlane
    have : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin s)) := IsBoundedSMul.continuousSMul
    have : ContinuousSMul ℝ (Fin (n - 1) → ℝ) := IsBoundedSMul.continuousSMul
    obtain ⟨N, hNn, hNt⟩ := hN
    have hu₀W : u₀ ∈ Wd.W := Wd.half_subset hu₀
    have hy0W' : emb u₀ ∈ W' := hembW' u₀ hu₀W
    have hΦp : Φ (emb u₀) = Wd.ψ u₀ := hΦemb u₀
    have hRo : IsOpen (O ∩ interior N) := hO.inter isOpen_interior
    have hψR : Wd.ψ u₀ ∈ O ∩ interior N := ⟨hψO, mem_interior_iff_mem_nhds.2 hNn⟩
    have hGR : ∀ z ∈ O ∩ interior N, MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G z :=
      fun z hz => ((hGs z hz.1).contMDiffAt (hO.mem_nhds hz.1)).mdifferentiableAt (by simp)
    have hΦca : ContinuousAt Φ (emb u₀) := hΦcont.continuousAt (hW'o.mem_nhds hy0W')
    have hpre : Φ ⁻¹' (O ∩ interior N) ∩ W' ∈ 𝓝 (emb u₀) :=
      Filter.inter_mem (hΦca.preimage_mem_nhds (by rw [hΦp]; exact hRo.mem_nhds hψR))
        (hW'o.mem_nhds hy0W')
    obtain ⟨ρ₀, hρ₀, hρ₀R⟩ := Metric.mem_nhds_iff.1 hpre
    have hy0j : ∀ i : Fin (n - 1), 2 ≤ (i : ℕ) → emb u₀ i = 0 := by
      intro i hi
      rw [hemb]
      simp only [show (i : ℕ) ≠ 0 by omega, show (i : ℕ) ≠ 1 by omega, ↓reduceIte]
    set F : (Fin (n - 1) → ℝ) → EuclideanSpace ℝ (Fin s) := fun z => G (Φ (P z)) with hFdef
    have hP : ∀ᶠ z in 𝓝 z₀, (∀ j ∈ Finset.univ.image e, z j = z₀ j) → F z = 0 := by
      filter_upwards [hPlane, hPc.continuousAt.preimage_mem_nhds (by rw [hPz₀]; exact Metric.ball_mem_nhds (emb u₀) hρ₀)]
        with z hz hzb hplane'
      have hplane : ∀ i, z (e i) = z₀ (e i) := fun i =>
        hplane' (e i) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      obtain ⟨hbW, hG0, hT⟩ := hz hplane
      change G (Φ (P z)) = 0
      rw [hΦfold]
      refine (hFL s G (O ∩ interior N) hGR (n - 3) Ys (fun k => coordN (P z) (2 + k))
        (Wd.ψ fun i => coordN (P z) i) ?_ ?_).trans hG0
      · intro s' hs'
        let y' : Fin (n - 1) → ℝ := fun i => if (i : ℕ) < 2 then P z i else s' ((i : ℕ) - 2)
        have hy'b : ∀ i : ℕ, i < 2 → coordN y' i = coordN (P z) i := by
          intro i hi
          simp [y', coordN, show i ≤ 1 by omega]
        have hy'j : ∀ k : ℕ, k < n - 3 → coordN y' (2 + k) = s' k := by
          intro k hk
          simp [y', coordN, show 2 + k < n - 1 by omega, show ¬ 2 + k ≤ 1 by omega]
        have hmem : y' ∈ Φ ⁻¹' (O ∩ interior N) ∩ W' := hρ₀R (by
          rw [Metric.mem_ball, dist_pi_lt_iff hρ₀]
          intro i
          have h3 := (dist_pi_lt_iff hρ₀).1 (Metric.mem_ball.1 hzb) i
          simp only [y']
          split_ifs with hi
          · exact h3
          · rw [hy0j i (by omega), Real.dist_eq, sub_zero]
            rw [hy0j i (by omega), Real.dist_eq, sub_zero] at h3
            have h1 := habs _ _ (hs' ((i : ℕ) - 2))
            have h2 : coordN (P z) (2 + ((i : ℕ) - 2)) = P z i := by
              rw [show 2 + ((i : ℕ) - 2) = (i : ℕ) by omega, hcoordF]
            simp only [h2] at h1
            linarith only [h1, h3])
        have hb' : (fun i : Fin 2 => coordN y' i) = fun i : Fin 2 => coordN (P z) i := by
          funext i; exact hy'b i i.isLt
        have h1 := hmem.1
        rw [mem_preimage, hΦfold, hb'] at h1
        have hfun : (fun x (j : Fin (n - 3)) => (Ys j).flow (coordN y' (2 + j)) x) =
            fun x j => (Ys j).flow (s' j) x := by
          funext x j
          rw [hy'j j j.isLt]
        rw [hfun] at h1
        exact h1
      · intro j hj z' hz'
        exact hNt z' (interior_subset hz'.2) j (hT j hj)
    have hΦdiff : MDifferentiableAt 𝓘(ℝ, Fin (n - 1) → ℝ) I Φ (emb u₀) :=
      ((hΦsm _ hy0W').contMDiffAt (hW'o.mem_nhds hy0W')).mdifferentiableAt (by simp)
    have hGd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (Φ (emb u₀)) := by
      rw [hΦp]; exact hGR _ hψR
    have hGΦ : ContMDiffAt 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) ∞ (G ∘ Φ)
        (emb u₀) := by
      have h1 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) ∞ G (Φ (emb u₀)) := by
        rw [hΦp]; exact (hGs _ hψO).contMDiffAt (hO.mem_nhds hψO)
      exact h1.comp (emb u₀) ((hΦsm _ hy0W').contMDiffAt (hW'o.mem_nhds hy0W'))
    have hGΦd : ContDiffAt ℝ 1 (G ∘ Φ) (P z₀) := by
      rw [hPz₀]; exact (contMDiffAt_iff_contDiffAt.1 hGΦ).of_le (by simp)
    have hF : ContDiffAt ℝ 1 F z₀ := hGΦd.comp z₀ hPd
    have hFdiff : DifferentiableAt ℝ ((G ∘ Φ) ∘ P) z₀ := (hGΦd.comp z₀ hPd).differentiableAt one_ne_zero
    have hvan : ∀ u : Fin (n - 1) → ℝ, (∀ i, u (e i) = 0) → fderiv ℝ F z₀ u = 0 := by
      intro u hu
      have hline : HasDerivAt (fun t : ℝ => z₀ + t • u) u 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z₀
      have h1 : HasDerivAt (fun t : ℝ => F (z₀ + t • u)) (fderiv ℝ F z₀ u) 0 := by
        have hFd : HasFDerivAt F (fderiv ℝ F z₀) (z₀ + (0 : ℝ) • u) := by
          rw [zero_smul, add_zero]; exact hFdiff.hasFDerivAt
        exact hFd.comp_hasDerivAt 0 hline
      have hc0 : Tendsto (fun t : ℝ => z₀ + t • u) (𝓝 0) (𝓝 z₀) :=
        (by fun_prop : Continuous fun t : ℝ => z₀ + t • u).tendsto' 0 z₀ (by simp)
      have h2 : (fun t : ℝ => F (z₀ + t • u)) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [hc0.eventually hP] with t ht
        apply ht
        intro j hj
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
        simp [hu i]
      exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin s))).congr_of_eventuallyEq h2)
    have hchain : ∀ v, fderiv ℝ F z₀ v = mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (Φ (emb u₀))
        (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I Φ (emb u₀) (fderiv ℝ P z₀ v)) := by
      intro v
      have hGΦdiff : DifferentiableAt ℝ (G ∘ Φ) (P z₀) := hGΦd.differentiableAt one_ne_zero
      have e1 : F = (G ∘ Φ) ∘ P := rfl
      rw [e1, fderiv_comp z₀ hGΦdiff (hPd.differentiableAt one_ne_zero)]
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
      rw [hPz₀]
      have hc := mfderiv_comp (emb u₀) hGd hΦdiff
      rw [mfderiv_eq_fderiv] at hc
      exact DFunLike.congr_fun hc (fderiv ℝ P z₀ v)
    have hgd : MDifferentiableAt I 𝓘(ℝ, ℝ) f (Φ (emb u₀)) := (hf _).mdifferentiableAt (by simp)
    have hloc : (f ∘ Φ) =ᶠ[𝓝 (emb u₀)] fun _ => c := by
      filter_upwards [hW'o.mem_nhds hy0W'] with y hy using hΦlevW y hy
    have hdgA : ∀ u, mfderiv I 𝓘(ℝ, ℝ) f (Φ (emb u₀))
        (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I Φ (emb u₀) u) = 0 := by
      intro u
      have h1 := mfderiv_comp (emb u₀) hgd hΦdiff
      rw [hloc.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero] at h1
      have h2 := DFunLike.congr_fun h1 u
      exact h2.symm
    have hinj : ∀ v : Fin (n - 1) → ℝ, (∀ j, j ∉ Finset.univ.image e → v j = 0) →
        fderiv ℝ F z₀ v = 0 → v = 0 := by
      intro v hv hFv
      have hdg' : mfderiv I 𝓘(ℝ, ℝ) f (Φ (emb u₀)) ≠ 0 := by rw [hΦp]; exact hdg
      have hsurj' : ∀ w : EuclideanSpace ℝ (Fin s), ∃ v' : TangentSpace I (Φ (emb u₀)),
          mfderiv I 𝓘(ℝ, ℝ) f (Φ (emb u₀)) v' = 0 ∧
            mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (Φ (emb u₀)) v' = w := by
        rw [hΦp]; exact hsurj
      have hAinj : Function.Injective
          ((mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I Φ (emb u₀)).toLinearMap ∘ₗ
            (fderiv ℝ P z₀).toLinearMap) :=
        (hΦimm u₀ hu₀).comp hPinj
      refine hLA s ((mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I Φ (emb u₀)).toLinearMap ∘ₗ
            (fderiv ℝ P z₀).toLinearMap)
        (mfderiv I 𝓘(ℝ, ℝ) f (Φ (emb u₀))).toLinearMap
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (Φ (emb u₀))).toLinearMap
        hAinj (fun u => hdgA _) ?_ hsurj' e he ?_ v hv ?_
      · intro h
        apply hdg'
        exact ContinuousLinearMap.coe_injective h
      · intro q hq
        change mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (Φ (emb u₀))
          (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I Φ (emb u₀)
            (fderiv ℝ P z₀ (fun j => if q = j then 1 else 0))) = 0
        rw [← hchain]
        apply hvan
        intro i
        rw [ite_eq_right_iff]
        rintro rfl
        exact absurd ⟨i, rfl⟩ hq
      · change mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (Φ (emb u₀))
          (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I Φ (emb u₀) (fderiv ℝ P z₀ v)) = 0
        rw [← hchain]
        exact hFv
    filter_upwards [zero_set_eq_of_fderiv F z₀ hF (Finset.univ.image e) hP hinj] with z hz
    change F z = 0 ↔ _
    rw [hz]
    simp
  clear hFL hLA hΦfold
  have hLnear : ∀ t ∈ Icc (-1 : ℝ) 1, ∃ ρ > 0, ∀ y, dist y (emb ![t, 0]) < ρ →
      (Φ y ∈ D.leftSphere q hq ε c ↔ y ∈ whitneyA (n - 1) ℓ) := by
    intro t ht
    set u₀ : Fin 2 → ℝ := ![t, 0] with hu₀def
    have hu₀1 : u₀ 1 = 0 := rfl
    have hu₀ : u₀ ∈ whitneyHalf := by
      change t ^ 2 + (0 : ℝ) ^ 2 ≤ 1 ∧ (0 : ℝ) ≤ 0
      have := (sq_le_one_iff_abs_le_one t).2 (abs_le.2 ⟨ht.1, ht.2⟩)
      constructor
      · linarith only [this]
      · exact le_rfl
    have hu₀W := Wd.half_subset hu₀
    have hψL : Wd.ψ u₀ ∈ D.leftSphere q hq ε c := (Wd.memA u₀ hu₀W).2 hu₀1
    obtain ⟨O, hO, hSO, hGs, hsub⟩ := leftCoord_submersion hf D hq hε hrmq hac hcq hUL
    obtain ⟨-, hLball⟩ :=
      (mem_leftSphere_iff_coord hf D hq hε hrmq hac hcq hUL (Wd.level u₀ hu₀W)).1 hψL
    let e : Fin (n - (D.chart q hq).k) → Fin (n - 1) :=
      fun i => ⟨if (i : ℕ) = 0 then 1 else i + ℓ, by have := i.isLt; split_ifs <;> omega⟩
    have he : Function.Injective e := by
      intro i i' h
      have h' := congrArg Fin.val h
      simp only [e] at h'
      apply Fin.ext
      split_ifs at h' <;> omega
    have he0 : ∀ i : Fin (n - (D.chart q hq).k), (i : ℕ) = 0 → ((e i : Fin (n - 1)) : ℕ) = 1 := by
      intro i hi; simp [e, hi]
    have he1 : ∀ i : Fin (n - (D.chart q hq).k), (i : ℕ) ≠ 0 →
        ((e i : Fin (n - 1)) : ℕ) = i + ℓ := by
      intro i hi; simp [e, hi]
    have hembe : ∀ i, emb u₀ (e i) = 0 := by
      intro i
      rw [hemb]
      by_cases hi : (i : ℕ) = 0
      · simp only [he0 i hi, one_ne_zero, ↓reduceIte]
        exact hu₀1
      · simp only [he1 i hi, show (i : ℕ) + ℓ ≠ 0 by omega, show (i : ℕ) + ℓ ≠ 1 by omega,
          ↓reduceIte]
    have hy0W' := hembW' u₀ hu₀W
    have hPlane : ∀ᶠ z in 𝓝 (emb u₀), (∀ i, z (e i) = emb u₀ (e i)) →
        (fun i : Fin 2 => coordN (id z) i) ∈ Wd.W ∧
          D.leftCoord q hq ε (Wd.ψ (fun i : Fin 2 => coordN (id z) i)) = 0 ∧
          ∀ j : Fin (n - 3), coordN (id z) (2 + j) ≠ 0 → (j : ℕ) + 1 < ℓ := by
      filter_upwards [hW'o.mem_nhds hy0W'] with z hz hpl
      simp only [hembe] at hpl
      simp only [id]
      have hz1 : coordN z 1 = 0 := by
        have h := hpl ⟨0, by omega⟩
        rw [hcN z 1 (by omega)]
        have h2 : e ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (he0 _ rfl)
        rw [h2] at h
        exact h
      have hbW : (fun i : Fin 2 => coordN z i) ∈ Wd.W := hz
      refine ⟨hbW, ?_, ?_⟩
      · have hmem : Wd.ψ (fun i : Fin 2 => coordN z i) ∈ D.leftSphere q hq ε c :=
          (Wd.memA _ hbW).2 hz1
        exact ((mem_leftSphere_iff_coord hf D hq hε hrmq hac hcq hUL (Wd.level _ hbW)).1 hmem).1
      · intro j hj
        by_contra hjl
        apply hj
        have := j.isLt
        have h := hpl ⟨2 + j - ℓ, by omega⟩
        have h2 : e ⟨2 + j - ℓ, by omega⟩ = ⟨2 + j, by omega⟩ :=
          Fin.ext (by rw [he1 _ (by change 2 + (j : ℕ) - ℓ ≠ 0; omega)]; change 2 + (j : ℕ) - ℓ + ℓ = 2 + j; omega)
        rw [h2] at h
        rw [hcN z _ (by omega)]
        exact h
    have hblk := hblock _ (D.leftCoord q hq ε) O hO hGs id (emb u₀) u₀ continuous_id contDiffAt_id
      (by rw [fderiv_id]; exact fun a b h => h) rfl hu₀ (hSO hψL) (hsub _ hψL).1 (hsub _ hψL).2
      (fun j => (j : ℕ) + 1 < ℓ) (hA u₀ hu₀W hu₀1) e he hPlane
    have hball : ∀ᶠ z in 𝓝 (emb u₀), D.flow (c - (f q - ε)) (Φ z) ∈
        (D.chart q hq).χ '' {w | morseNorm n w < D.rm q hq} := by
      have hopen := (D.chart q hq).isOpen_image_of_lt (D.rm_lt_R' q hq).le
      have hca : ContinuousAt (fun z => D.flow (c - (f q - ε)) (Φ z)) (emb u₀) :=
        (D.continuous_flow _).continuousAt.comp (hΦcont.continuousAt (hW'o.mem_nhds hy0W'))
      exact hca.preimage_mem_nhds (hopen.mem_nhds (by simp only [hΦemb]; exact hLball))
    have hlev0 : ∀ᶠ z in 𝓝 (emb u₀), f (Φ z) = c := by
      filter_upwards [hW'o.mem_nhds hy0W'] with z hz using hΦlevW z hz
    have hev : ∀ᶠ z in 𝓝 (emb u₀),
        (Φ z ∈ D.leftSphere q hq ε c ↔ z ∈ whitneyA (n - 1) ℓ) := by
      filter_upwards [hblk, hball, hlev0] with z hz1 hz2 hz3
      rw [mem_leftSphere_iff_coord hf D hq hε hrmq hac hcq hUL hz3, and_iff_left hz2]
      simp only [id] at hz1
      rw [hz1]
      simp only [hembe]
      change (∀ i, z (e i) = 0) ↔ coordN z 1 = 0 ∧ ∀ j, ℓ + 1 ≤ j → coordN z j = 0
      constructor
      · intro h
        refine ⟨?_, fun j hj => ?_⟩
        · have h1 := h ⟨0, by omega⟩
          rw [hcN z 1 (by omega)]
          have h2 : e ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (he0 _ rfl)
          rw [h2] at h1
          exact h1
        · by_cases hjn : j < n - 1
          · have h1 := h ⟨j - ℓ, by omega⟩
            have h2 : e ⟨j - ℓ, by omega⟩ = ⟨j, hjn⟩ :=
              Fin.ext (by rw [he1 _ (by change j - ℓ ≠ 0; omega)]; change j - ℓ + ℓ = j; omega)
            rw [h2] at h1
            rw [hcN z j hjn]
            exact h1
          · simp [coordN, hjn]
      · rintro ⟨h1, hj⟩ i
        by_cases hi : (i : ℕ) = 0
        · have h2 : e i = ⟨1, by omega⟩ := Fin.ext (he0 i hi)
          rw [h2, ← hcN z 1]
          exact h1
        · have h2 : e i = ⟨i + ℓ, by have := i.isLt; omega⟩ := Fin.ext (he1 i hi)
          rw [h2, ← hcN z]
          exact hj _ (by omega)
    obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨ρ, hρ, fun y hy => hρs hy⟩
  have hRnear : ∀ u₀ ∈ whitneyHalf, u₀ 0 ^ 2 + u₀ 1 ^ 2 = 1 → ∃ ρ > 0, ∀ y,
      dist y (emb u₀) < ρ → (Φ y ∈ D.rightSphere p hp ε c ↔ y ∈ whitneyB (n - 1) ℓ) := by
    intro u₀ hu₀ hcirc
    have hu₀W := Wd.half_subset hu₀
    have hy0W' := hembW' u₀ hu₀W
    have hψR : Wd.ψ u₀ ∈ D.rightSphere p hp ε c := (Wd.memB u₀ hu₀W).2 hcirc
    obtain ⟨O, hO, hSO, hGs, hsub⟩ := rightCoord_submersion hf D hp hε hrmp hpc hcb hUR
    obtain ⟨-, hRball⟩ :=
      (mem_rightSphere_iff_coord hf D hp hε hrmp hpc hcb hUR (Wd.level u₀ hu₀W)).1 hψR
    obtain ⟨P, hP⟩ : ∃ P : (Fin (n - 1) → ℝ) → (Fin (n - 1) → ℝ), ∀ z i, P z i =
        if (i : ℕ) = 0 then u₀ 0 * (z i0 + √(1 - z i1 ^ 2)) - u₀ 1 * z i1
        else if (i : ℕ) = 1 then u₀ 1 * (z i0 + √(1 - z i1 ^ 2)) + u₀ 0 * z i1 else z i :=
      ⟨_, fun _ _ => rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q : (Fin (n - 1) → ℝ) → (Fin (n - 1) → ℝ), ∀ y i, Q y i =
        if (i : ℕ) = 0 then (u₀ 0 * y i0 + u₀ 1 * y i1) - √(1 - (-u₀ 1 * y i0 + u₀ 0 * y i1) ^ 2)
        else if (i : ℕ) = 1 then -u₀ 1 * y i0 + u₀ 0 * y i1 else y i :=
      ⟨_, fun _ _ => rfl⟩
    have hP0 : ∀ z, P z i0 = u₀ 0 * (z i0 + √(1 - z i1 ^ 2)) - u₀ 1 * z i1 := fun z => by
      rw [hP]; simp only [hi0, ↓reduceIte]
    have hP1 : ∀ z, P z i1 = u₀ 1 * (z i0 + √(1 - z i1 ^ 2)) + u₀ 0 * z i1 := fun z => by
      rw [hP]; simp only [hi1, one_ne_zero, ↓reduceIte]
    have hPj : ∀ z (i : Fin (n - 1)), 2 ≤ (i : ℕ) → P z i = z i := fun z i hi => by
      rw [hP]; simp only [show (i : ℕ) ≠ 0 by omega, show (i : ℕ) ≠ 1 by omega, ↓reduceIte]
    have hQ0 : ∀ y, Q y i0 = (u₀ 0 * y i0 + u₀ 1 * y i1) -
        √(1 - (-u₀ 1 * y i0 + u₀ 0 * y i1) ^ 2) := fun y => by
      rw [hQ]; simp only [hi0, ↓reduceIte]
    have hQ1 : ∀ y, Q y i1 = -u₀ 1 * y i0 + u₀ 0 * y i1 := fun y => by
      rw [hQ]; simp only [hi1, one_ne_zero, ↓reduceIte]
    have hQj : ∀ y (i : Fin (n - 1)), 2 ≤ (i : ℕ) → Q y i = y i := fun y i hi => by
      rw [hQ]; simp only [show (i : ℕ) ≠ 0 by omega, show (i : ℕ) ≠ 1 by omega, ↓reduceIte]
    have hQP : ∀ z, Q (P z) = z := by
      intro z
      have h1 : u₀ 0 * P z i0 + u₀ 1 * P z i1 = z i0 + √(1 - z i1 ^ 2) := by
        rw [hP0, hP1]; linear_combination (z i0 + √(1 - z i1 ^ 2)) * hcirc
      have h2 : -u₀ 1 * P z i0 + u₀ 0 * P z i1 = z i1 := by
        rw [hP0, hP1]; linear_combination (z i1) * hcirc
      funext i
      rcases hcases i with rfl | rfl | hi
      · rw [hQ0, h1, h2]; ring
      · rw [hQ1, h2]
      · rw [hQj _ _ hi, hPj _ _ hi]
    have hPQ : ∀ y, P (Q y) = y := by
      intro y
      have h1 : Q y i0 + √(1 - Q y i1 ^ 2) = u₀ 0 * y i0 + u₀ 1 * y i1 := by
        rw [hQ0, hQ1]; ring
      funext i
      rcases hcases i with rfl | rfl | hi
      · rw [hP0, h1, hQ1]; linear_combination (y i) * hcirc
      · rw [hP1, h1, hQ1]; linear_combination (y i) * hcirc
      · rw [hPj _ _ hi, hQj _ _ hi]
    have hPz : P 0 = emb u₀ := by
      funext i
      rw [hemb]
      rcases hcases i with rfl | rfl | hi
      · rw [hP0]; simp [hi0]
      · rw [hP1]; simp [hi1]
      · rw [hPj _ _ hi]
        simp only [show (i : ℕ) ≠ 0 by omega, show (i : ℕ) ≠ 1 by omega, ↓reduceIte, Pi.zero_apply]
    have hQz : Q (emb u₀) = 0 := by rw [← hPz, hQP]
    have hPc : Continuous P := by
      apply continuous_pi
      intro i
      rcases hcases i with rfl | rfl | hi
      · simp only [hP0]; fun_prop
      · simp only [hP1]; fun_prop
      · simp only [hPj _ _ hi]; fun_prop
    have hQc : Continuous Q := by
      apply continuous_pi
      intro i
      rcases hcases i with rfl | rfl | hi
      · simp only [hQ0]; fun_prop
      · simp only [hQ1]; fun_prop
      · simp only [hQj _ _ hi]; fun_prop
    have ha0 : ∀ x : Fin (n - 1) → ℝ, ContDiffAt ℝ 1 (fun z : Fin (n - 1) → ℝ => z i0) x :=
      fun x => (contDiff_apply ℝ ℝ i0).contDiffAt
    have ha1 : ∀ x : Fin (n - 1) → ℝ, ContDiffAt ℝ 1 (fun z : Fin (n - 1) → ℝ => z i1) x :=
      fun x => (contDiff_apply ℝ ℝ i1).contDiffAt
    have hsqd : ContDiffAt ℝ 1 (fun z : Fin (n - 1) → ℝ => √(1 - z i1 ^ 2)) 0 :=
      (contDiffAt_const.sub ((ha1 0).pow 2)).sqrt (by simp)
    have hPd : ContDiffAt ℝ 1 P 0 := by
      apply contDiffAt_pi.2
      intro i
      rcases hcases i with rfl | rfl | hi
      · simp only [hP0]
        exact (contDiffAt_const.mul ((ha0 0).add hsqd)).sub (contDiffAt_const.mul (ha1 0))
      · simp only [hP1]
        exact (contDiffAt_const.mul ((ha0 0).add hsqd)).add (contDiffAt_const.mul (ha1 0))
      · simp only [hPj _ _ hi]
        exact (contDiff_apply ℝ ℝ i).contDiffAt
    have hQd : DifferentiableAt ℝ Q (P 0) := by
      have hw1 : ContDiffAt ℝ 1 (fun y : Fin (n - 1) → ℝ => -u₀ 1 * y i0 + u₀ 0 * y i1) (P 0) :=
        (contDiffAt_const.mul (ha0 _)).add (contDiffAt_const.mul (ha1 _))
      have hs : ContDiffAt ℝ 1 (fun y : Fin (n - 1) → ℝ =>
          √(1 - (-u₀ 1 * y i0 + u₀ 0 * y i1) ^ 2)) (P 0) := by
        refine (contDiffAt_const.sub (hw1.pow 2)).sqrt ?_
        have e1 : -u₀ 1 * P 0 i0 + u₀ 0 * P 0 i1 = 0 := by
          have := congrArg (fun y => y i1) (hQP 0)
          simp only [hQ1] at this
          rw [this]; rfl
        rw [e1]; norm_num
      apply differentiableAt_pi.2
      intro i
      rcases hcases i with rfl | rfl | hi
      · simp only [hQ0]
        exact (((contDiffAt_const.mul (ha0 _)).add (contDiffAt_const.mul (ha1 _))).sub
          hs).differentiableAt one_ne_zero
      · simp only [hQ1]
        exact hw1.differentiableAt one_ne_zero
      · simp only [hQj _ _ hi]
        exact ((contDiff_apply ℝ ℝ i).contDiffAt (x := P 0) (n := 1)).differentiableAt one_ne_zero
    have hPinj : Function.Injective (fderiv ℝ P 0) := by
      have hcomp := fderiv_comp (0 : Fin (n - 1) → ℝ) hQd (hPd.differentiableAt one_ne_zero)
      have hid : Q ∘ P = id := funext hQP
      rw [hid, fderiv_id] at hcomp
      intro v w hvw
      have h3 := congrArg (fderiv ℝ Q (P 0)) hvw
      have h1 := DFunLike.congr_fun hcomp v
      have h2 := DFunLike.congr_fun hcomp w
      simp only [ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.coe_comp,
        Function.comp_apply] at h1 h2
      rw [h1, h2]
      exact h3
    let e : Fin (D.chart p hp).k → Fin (n - 1) :=
      fun i => ⟨if (i : ℕ) = 0 then 0 else i + 1, by have := i.isLt; split_ifs <;> omega⟩
    have he : Function.Injective e := by
      intro i i' h
      have h' := congrArg Fin.val h
      simp only [e] at h'
      apply Fin.ext
      split_ifs at h' <;> omega
    have he0 : ∀ i : Fin (D.chart p hp).k, (i : ℕ) = 0 → e i = i0 := fun i hi =>
      Fin.ext (by simp [e, hi, hi0])
    have he1 : ∀ i : Fin (D.chart p hp).k, (i : ℕ) ≠ 0 → ((e i : Fin (n - 1)) : ℕ) = i + 1 := by
      intro i hi; simp [e, hi]
    have hPlane : ∀ᶠ z in 𝓝 (0 : Fin (n - 1) → ℝ),
        (∀ i, z (e i) = (0 : Fin (n - 1) → ℝ) (e i)) →
        (fun i : Fin 2 => coordN (P z) i) ∈ Wd.W ∧
          D.rightCoord p hp ε (Wd.ψ (fun i : Fin 2 => coordN (P z) i)) = 0 ∧
          ∀ j : Fin (n - 3), coordN (P z) (2 + j) ≠ 0 → ℓ ≤ (j : ℕ) + 1 := by
      have hPt : Tendsto P (𝓝 0) (𝓝 (emb u₀)) := hPc.tendsto' 0 _ hPz
      have hit : Tendsto (fun z : Fin (n - 1) → ℝ => z i1) (𝓝 0) (𝓝 0) :=
        (continuous_apply i1).tendsto' 0 0 rfl
      filter_upwards [hPt.eventually (hW'o.mem_nhds hy0W'),
        hit.eventually (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))]
        with z hzW hz1 hpl
      have hz0 : z i0 = 0 := by
        have h := hpl ⟨0, by omega⟩
        rw [he0 _ rfl] at h
        exact h
      have hbW : (fun i : Fin 2 => coordN (P z) i) ∈ Wd.W := hzW
      have hz1' : 0 ≤ 1 - z i1 ^ 2 := by
        have := (sq_le_one_iff_abs_le_one (z i1)).2 (abs_le.2 ⟨hz1.1.le, hz1.2.le⟩)
        linarith only [this]
      have hcircz : (fun i : Fin 2 => coordN (P z) i) 0 ^ 2 +
          (fun i : Fin 2 => coordN (P z) i) 1 ^ 2 = 1 := by
        change coordN (P z) 0 ^ 2 + coordN (P z) 1 ^ 2 = 1
        rw [hc0, hc1, hP0, hP1, hz0, zero_add]
        have hs := Real.sq_sqrt hz1'
        linear_combination (√(1 - z i1 ^ 2) ^ 2 + z i1 ^ 2) * hcirc + hs
      refine ⟨hbW, ?_, ?_⟩
      · have hmem := (Wd.memB _ hbW).2 hcircz
        exact ((mem_rightSphere_iff_coord hf D hp hε hrmp hpc hcb hUR (Wd.level _ hbW)).1 hmem).1
      · intro j hj
        by_contra hjl
        apply hj
        have := j.isLt
        have h := hpl ⟨1 + j, by omega⟩
        have h2 : e ⟨1 + j, by omega⟩ = ⟨2 + j, by omega⟩ :=
          Fin.ext (by rw [he1 _ (by change 1 + (j : ℕ) ≠ 0; omega)]; change 1 + (j : ℕ) + 1 = 2 + j; omega)
        rw [h2] at h
        rw [hcN (P z) _ (by omega), hPj _ _ (by change 2 ≤ 2 + (j : ℕ); omega)]
        exact h
    have hblk := hblock _ (D.rightCoord p hp ε) O hO hGs P 0 u₀ hPc hPd hPinj hPz hu₀ (hSO hψR)
      (hsub _ hψR).1 (hsub _ hψR).2 (fun j => ℓ ≤ (j : ℕ) + 1) (hB u₀ hu₀W hcirc) e he hPlane
    have hQt : Tendsto Q (𝓝 (emb u₀)) (𝓝 0) := hQc.tendsto' _ _ hQz
    have hembi0 : emb u₀ i0 = u₀ 0 := by rw [hemb]; simp [hi0]
    have hembi1 : emb u₀ i1 = u₀ 1 := by rw [hemb]; simp [hi1]
    have hw0 : ∀ᶠ y in 𝓝 (emb u₀), 0 < u₀ 0 * y i0 + u₀ 1 * y i1 := by
      have hcont : Continuous (fun y : Fin (n - 1) → ℝ => u₀ 0 * y i0 + u₀ 1 * y i1) := by fun_prop
      have hval : u₀ 0 * emb u₀ i0 + u₀ 1 * emb u₀ i1 = 1 := by
        rw [hembi0, hembi1]; linear_combination hcirc
      exact (hcont.tendsto' _ 1 hval).eventually (lt_mem_nhds zero_lt_one)
    have hw1 : ∀ᶠ y in 𝓝 (emb u₀), (-u₀ 1 * y i0 + u₀ 0 * y i1) ^ 2 < 1 := by
      have hcont : Continuous (fun y : Fin (n - 1) → ℝ => (-u₀ 1 * y i0 + u₀ 0 * y i1) ^ 2) := by
        fun_prop
      have hval : (-u₀ 1 * emb u₀ i0 + u₀ 0 * emb u₀ i1) ^ 2 = 0 := by
        rw [hembi0, hembi1]; ring
      exact (hcont.tendsto' _ 0 hval).eventually (gt_mem_nhds zero_lt_one)
    have hball : ∀ᶠ z in 𝓝 (emb u₀), D.flow (c - (f p + ε)) (Φ z) ∈
        (D.chart p hp).χ '' {w | morseNorm n w < D.rm p hp} := by
      have hopen := (D.chart p hp).isOpen_image_of_lt (D.rm_lt_R' p hp).le
      have hca : ContinuousAt (fun z => D.flow (c - (f p + ε)) (Φ z)) (emb u₀) :=
        (D.continuous_flow _).continuousAt.comp (hΦcont.continuousAt (hW'o.mem_nhds hy0W'))
      exact hca.preimage_mem_nhds (hopen.mem_nhds (by simp only [hΦemb]; exact hRball))
    have hlev0 : ∀ᶠ z in 𝓝 (emb u₀), f (Φ z) = c := by
      filter_upwards [hW'o.mem_nhds hy0W'] with z hz using hΦlevW z hz
    have hev : ∀ᶠ y in 𝓝 (emb u₀),
        (Φ y ∈ D.rightSphere p hp ε c ↔ y ∈ whitneyB (n - 1) ℓ) := by
      filter_upwards [hQt.eventually hblk, hw0, hw1, hball, hlev0] with y h1 h2 h3 h4 h5
      rw [hPQ y] at h1
      rw [mem_rightSphere_iff_coord hf D hp hε hrmp hpc hcb hUR h5, and_iff_left h4, h1]
      simp only [Pi.zero_apply]
      change _ ↔ coordN y 0 ^ 2 + coordN y 1 ^ 2 = 1 ∧ ∀ j, 2 ≤ j → j ≤ ℓ → coordN y j = 0
      rw [hc0, hc1]
      have hkey : Q y i0 = 0 ↔ y i0 ^ 2 + y i1 ^ 2 = 1 := by
        rw [hQ0, sub_eq_zero]
        have hww : (u₀ 0 * y i0 + u₀ 1 * y i1) ^ 2 + (-u₀ 1 * y i0 + u₀ 0 * y i1) ^ 2 =
            y i0 ^ 2 + y i1 ^ 2 := by
          linear_combination (y i0 ^ 2 + y i1 ^ 2) * hcirc
        constructor
        · intro h
          rw [← hww, h, Real.sq_sqrt (by linarith only [h3])]
          ring
        · intro h
          rw [show 1 - (-u₀ 1 * y i0 + u₀ 0 * y i1) ^ 2 = (u₀ 0 * y i0 + u₀ 1 * y i1) ^ 2 by
            linarith only [hww, h], Real.sqrt_sq h2.le]
      constructor
      · intro h
        refine ⟨hkey.1 (by have h' := h ⟨0, by omega⟩; rwa [he0 _ rfl] at h'), fun j hj2 hjl => ?_⟩
        have h' := h ⟨j - 1, by omega⟩
        have he' : e ⟨j - 1, by omega⟩ = ⟨j, by omega⟩ :=
          Fin.ext (by rw [he1 _ (by change j - 1 ≠ 0; omega)]; change j - 1 + 1 = j; omega)
        rw [he', hQj _ _ (by change 2 ≤ j; omega)] at h'
        rw [hcN y j (by omega)]
        exact h'
      · rintro ⟨h0, hj⟩ i
        by_cases hi : (i : ℕ) = 0
        · rw [he0 i hi]
          exact hkey.2 h0
        · have he' : e i = ⟨i + 1, by have := i.isLt; omega⟩ := Fin.ext (he1 i hi)
          rw [he', hQj _ _ (by change 2 ≤ (i : ℕ) + 1; omega), ← hcN y]
          exact hj _ (by omega) (by have := i.isLt; omega)
    obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨ρ, hρ, fun y hy => hρs hy⟩
  clear hblock hA hB hΦd hΦimm hUL hUR hUall hflow0 hflowC hfold0 hcN hcases hc0 hc1 hemb0 hemb1 hembj hembb habs
  have hSLc : IsClosed (D.leftSphere q hq ε c) :=
    (D.isCompact_leftSphere q hq (hrmq.le.trans (pow_le_pow_left₀ (D.rm_pos q hq).le (D.hrm q hq).2 2)) c).isClosed
  have hSRc : IsClosed (D.rightSphere p hp ε c) :=
    (D.isCompact_rightSphere p hp (hrmp.le.trans (pow_le_pow_left₀ (D.rm_pos p hp).le (D.hrm p hp).2 2)) c).isClosed
  have hu2 : ∀ u : Fin 2 → ℝ, u = ![u 0, u 1] := by
    intro u; funext i; fin_cases i <;> rfl
  set KA := emb '' (whitneyHalf ∩ {u | u 1 = 0}) with hKA
  set KB := emb '' (whitneyHalf ∩ {u | u 0 ^ 2 + u 1 ^ 2 = 1}) with hKB
  have hKAc : IsCompact KA :=
    (hHc.inter_right (isClosed_eq (continuous_apply 1) continuous_const)).image hembc
  have hKBc : IsCompact KB :=
    (hHc.inter_right (isClosed_eq (by fun_prop) continuous_const)).image hembc
  have hKAi : KA ⊆ interior {y | Φ y ∈ D.leftSphere q hq ε c ↔ y ∈ whitneyA (n - 1) ℓ} := by
    rintro _ ⟨u, ⟨hu, hu1⟩, rfl⟩
    have ht : u 0 ∈ Icc (-1 : ℝ) 1 := by
      have h := hu.1
      have h1 : u 1 = 0 := hu1
      rw [h1] at h
      have := (sq_le_one_iff_abs_le_one (u 0)).1 (by linarith only [h])
      exact abs_le.1 this
    obtain ⟨ρ, hρ, hρs⟩ := hLnear (u 0) ht
    have hue : emb ![u 0, 0] = emb u := by rw [← (show u 1 = 0 from hu1), ← hu2]
    rw [hue] at hρs
    exact mem_interior_iff_mem_nhds.2 (Metric.eventually_nhds_iff.2 ⟨ρ, hρ, fun y hy => hρs y hy⟩)
  have hKBi : KB ⊆ interior {y | Φ y ∈ D.rightSphere p hp ε c ↔ y ∈ whitneyB (n - 1) ℓ} := by
    rintro _ ⟨u, ⟨hu, hu1⟩, rfl⟩
    obtain ⟨ρ, hρ, hρs⟩ := hRnear u hu hu1
    exact mem_interior_iff_mem_nhds.2 (Metric.eventually_nhds_iff.2 ⟨ρ, hρ, fun y hy => hρs y hy⟩)
  obtain ⟨δA, hδA, hAsub⟩ := hKAc.exists_thickening_subset_open isOpen_interior hKAi
  obtain ⟨δB, hδB, hBsub⟩ := hKBc.exists_thickening_subset_open isOpen_interior hKBi
  clear hLnear hRnear hKAi hKBi
  have hVAo : IsOpen (W' ∩ Φ ⁻¹' (D.leftSphere q hq ε c)ᶜ) :=
    hΦcont.isOpen_inter_preimage hW'o hSLc.isOpen_compl
  have hVBo : IsOpen (W' ∩ Φ ⁻¹' (D.rightSphere p hp ε c)ᶜ) :=
    hΦcont.isOpen_inter_preimage hW'o hSRc.isOpen_compl
  have hFA : emb '' whitneyHalf \ Metric.thickening (δA / 2) KA ⊆
      W' ∩ Φ ⁻¹' (D.leftSphere q hq ε c)ᶜ := by
    rintro _ ⟨⟨u, hu, rfl⟩, hnot⟩
    refine ⟨hK₀W' ⟨u, hu, rfl⟩, fun hmem => hnot ?_⟩
    rw [hΦemb] at hmem
    have hu1 := (Wd.memA u (Wd.half_subset hu)).1 hmem
    exact Metric.self_subset_thickening (by positivity) _ ⟨u, ⟨hu, hu1⟩, rfl⟩
  have hFB : emb '' whitneyHalf \ Metric.thickening (δB / 2) KB ⊆
      W' ∩ Φ ⁻¹' (D.rightSphere p hp ε c)ᶜ := by
    rintro _ ⟨⟨u, hu, rfl⟩, hnot⟩
    refine ⟨hK₀W' ⟨u, hu, rfl⟩, fun hmem => hnot ?_⟩
    rw [hΦemb] at hmem
    have hu1 := (Wd.memB u (Wd.half_subset hu)).1 hmem
    exact Metric.self_subset_thickening (by positivity) _ ⟨u, ⟨hu, hu1⟩, rfl⟩
  obtain ⟨δA', hδA', hA'sub⟩ :=
    (hK₀c.diff Metric.isOpen_thickening).exists_thickening_subset_open hVAo hFA
  obtain ⟨δB', hδB', hB'sub⟩ :=
    (hK₀c.diff Metric.isOpen_thickening).exists_thickening_subset_open hVBo hFB
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min δU (min (δA / 2) (min (δB / 2) (min δA' (min δB' 1)))) :=
    ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηdef]
    exact lt_min hδU (lt_min (half_pos hδA) (lt_min (half_pos hδB) (lt_min hδA' (lt_min hδB' one_pos))))
  obtain ⟨hηU, h'⟩ := le_min_iff.1 (hηdef.le)
  obtain ⟨hηA, h'⟩ := le_min_iff.1 h'
  obtain ⟨hηB, h'⟩ := le_min_iff.1 h'
  obtain ⟨hηA', h'⟩ := le_min_iff.1 h'
  obtain ⟨hηB', hη1⟩ := le_min_iff.1 h'
  have hdomU : whitneyDom (n - 1) η ⊆ U₀ := fun y hy => by
    obtain ⟨u, hu, hdist, -⟩ := happrox η hη y hy
    exact hUsub (Metric.mem_thickening_iff.2 ⟨emb u, ⟨u, hu, rfl⟩, hdist.trans_le hηU⟩)
  obtain ⟨Ch, hChU, hChφ⟩ := hU₀ch _ hdomU (hdomo η hη)
  refine ⟨η, κ, hη, Ch, hChU, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [hChφ]
    by_cases hyA : y ∈ Metric.thickening δA KA
    · have h := interior_subset (hAsub hyA)
      exact h
    · obtain ⟨u, hu, hdist, hu1⟩ := happrox η hη y hy
      have hnotA : y ∉ whitneyA (n - 1) ℓ := by
        intro hA'
        exact hyA (Metric.mem_thickening_iff.2
          ⟨emb u, ⟨u, ⟨hu, hu1 hA'.1⟩, rfl⟩, hdist.trans_le (by linarith only [hηA, hδA])⟩)
      have hz : emb u ∉ Metric.thickening (δA / 2) KA := by
        intro hz
        obtain ⟨a', ha', hda⟩ := Metric.mem_thickening_iff.1 hz
        exact hyA (Metric.mem_thickening_iff.2
          ⟨a', ha', by linarith only [dist_triangle y (emb u) a', hdist, hda, hηA]⟩)
      have hnotS : Φ y ∉ D.leftSphere q hq ε c :=
        (hA'sub (Metric.mem_thickening_iff.2
          ⟨emb u, ⟨⟨u, hu, rfl⟩, hz⟩, hdist.trans_le hηA'⟩)).2
      exact iff_of_false hnotS hnotA
  · intro y hy
    rw [hChφ]
    by_cases hyB : y ∈ Metric.thickening δB KB
    · have h := interior_subset (hBsub hyB)
      exact h
    · obtain ⟨u, hu, hdist, -⟩ := happrox η hη y hy
      have hnotB : y ∉ whitneyB (n - 1) ℓ := by
        intro hB'
        obtain ⟨u', hu', hc', hd'⟩ := happroxB η hη hη1 y hy hB'
        exact hyB (Metric.mem_thickening_iff.2
          ⟨emb u', ⟨u', ⟨hu', hc'⟩, rfl⟩, hd'.trans_le (by linarith only [hηB, hδB])⟩)
      have hz : emb u ∉ Metric.thickening (δB / 2) KB := by
        intro hz
        obtain ⟨a', ha', hda⟩ := Metric.mem_thickening_iff.1 hz
        exact hyB (Metric.mem_thickening_iff.2
          ⟨a', ha', by linarith only [dist_triangle y (emb u) a', hdist, hda, hηB]⟩)
      have hnotS : Φ y ∉ D.rightSphere p hp ε c :=
        (hB'sub (Metric.mem_thickening_iff.2
          ⟨emb u, ⟨⟨u, hu, rfl⟩, hz⟩, hdist.trans_le hηB'⟩)).2
      exact iff_of_false hnotS hnotB
  · rw [hChφ, hwp, hΦemb, Wd.corner₁]
  · rw [hChφ, hwp, hΦemb, Wd.corner₂]


end GradientLikeStrip

end DifferentialGeometry.Topology
end

import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleLevels
import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.CoordSubmersion
import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.CornerFrames
import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.Def
import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.LevelFieldArc
import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.NormalFrame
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

theorem levelFields_of_normalFrame (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {p q : M} (hp : p ∈ crit) (hq : q ∈ crit) {ℓ : ℕ} (hkp : (D.chart p hp).k = ℓ)
    (hkq : (D.chart q hq).k = ℓ + 1) (h6 : 6 ≤ n) (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n)
    {ε c : ℝ} (hv : D.sardValid ε p hq hp) (hc₁ : f p + ε < c) (hc₂ : c < f q - ε)
    {x₁ x₂ : M} (Wd : D.WhitneyDisc c hp hq ε x₁ x₂)
    (Fr : (Fin 2 → ℝ) → Fin (n - 3) → (Fin n → ℝ))
    (hFc : ∀ j, ContinuousOn (fun y => (⟨Wd.ψ y, Fr y j⟩ : TangentBundle I M)) whitneyHalf)
    (hFf : ∀ y ∈ whitneyHalf, ∀ j, mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y) (Fr y j) = 0)
    (hFr : ∀ y ∈ whitneyHalf, Function.Injective (fun v : Fin (n - 1) → ℝ =>
        mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y (fun i => coordN v i) +
          ∑ j : Fin (n - 3), coordN v (2 + j) • (id (Fr y j) : TangentSpace I (Wd.ψ y))))
    (hFA : ∀ y ∈ whitneyHalf, y 1 = 0 → ∀ j : Fin (n - 3), (j : ℕ) + 1 < ℓ →
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε) (Wd.ψ y)
        (Fr y j) = 0)
    (hFB : ∀ y ∈ whitneyHalf, y 0 ^ 2 + y 1 ^ 2 = 1 → ∀ j : Fin (n - 3), ℓ ≤ (j : ℕ) + 1 →
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε) (Wd.ψ y)
        (Fr y j) = 0) :
    ∃ Ys : Fin (n - 3) → LevelField I f,
      (∀ y ∈ whitneyHalf, Function.Injective (fun v : Fin (n - 1) → ℝ =>
        mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y (fun i => coordN v i) +
          ∑ j : Fin (n - 3), coordN v (2 + j) • (Ys j).Y (Wd.ψ y))) ∧
      (∀ y ∈ Wd.W, y 1 = 0 → ∃ N ∈ 𝓝 (Wd.ψ y), ∀ z ∈ N, ∀ j : Fin (n - 3), (j : ℕ) + 1 < ℓ →
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε) z
          ((Ys j).Y z) = 0) ∧
      ∀ y ∈ Wd.W, y 0 ^ 2 + y 1 ^ 2 = 1 → ∃ N ∈ 𝓝 (Wd.ψ y), ∀ z ∈ N, ∀ j : Fin (n - 3),
        ℓ ≤ (j : ℕ) + 1 →
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε) z
          ((Ys j).Y z) = 0 := by
  classical
  have _hidx : (D.chart p hp).k = ℓ ∧ 2 ≤ ℓ ∧ ℓ + 3 ≤ n := ⟨hkp, hℓ, hℓn⟩
  have hn3 : 3 ≤ n := by omega
  have hKW : whitneyHalf ⊆ Wd.W := Wd.half_subset
  have hK : IsCompact whitneyHalf := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · change IsClosed ({y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≤ 1} ∩ {y | 0 ≤ y 1})
      exact (isClosed_le (f := fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2) (by fun_prop)
        continuous_const).inter (isClosed_le (f := fun _ : Fin 2 → ℝ => (0 : ℝ))
        (g := fun y : Fin 2 → ℝ => y 1) continuous_const (by fun_prop))
    · refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset ?_
      intro y hy
      obtain ⟨h1, h2⟩ := hy
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      rw [Fin.forall_fin_two, Real.norm_eq_abs, Real.norm_eq_abs]
      constructor
      · exact abs_le.2 ⟨by nlinarith [sq_nonneg (y 1)], by nlinarith [sq_nonneg (y 1)]⟩
      · exact abs_le.2 ⟨by nlinarith [sq_nonneg (y 0)], by nlinarith [sq_nonneg (y 0)]⟩
  have hKc : Convex ℝ whitneyHalf := by
    intro x hx y hy s t hs ht hst
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have ht' : t = 1 - s := by linarith
      subst ht'
      nlinarith [mul_nonneg hs ht, sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      positivity
  have hψK : ContinuousOn Wd.ψ whitneyHalf := Wd.smooth.continuousOn.mono hKW
  obtain ⟨hε, -, -, hrmp, hrmq, -, hU⟩ := hv
  have hfp : f p ∈ Ioo a b := D.inStrip p hp (D.chart p hp).p_mem_image_ball
  have hfq : f q ∈ Ioo a b := D.inStrip q hq (D.chart q hq).p_mem_image_ball
  have hreg : ∀ y ∈ whitneyHalf, mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y) ≠ 0 := by
    intro y hy h0
    have hc : f (Wd.ψ y) = c := Wd.level y (hKW hy)
    have hu := D.unit (Wd.ψ y) (by
        simp only [mem_preimage, mem_Icc, hc]
        constructor <;> linarith [hfp.1, hfq.2])
      (fun x hx => hU (Wd.ψ y) ⟨by rw [hc]; linarith, by rw [hc]; linarith⟩ x hx)
    rw [h0] at hu
    simp at hu
  obtain ⟨E, hEc, hE⟩ := exists_levelFrame_along (I := I) hf hK hKc hψK hreg
  have hEf : ∀ y ∈ whitneyHalf, ∀ j, mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y) (E y j) = 0 :=
    fun y hy => (hE y hy).1
  have hEi : ∀ y ∈ whitneyHalf, LinearIndependent ℝ (E y) := fun y hy => (hE y hy).2
  have hEs : ∀ y ∈ whitneyHalf, ∀ v : TangentSpace I (Wd.ψ y),
      mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y) v = 0 → v ∈ Submodule.span ℝ (Set.range (E y)) := by
    intro y hy v hv
    let Lc : (Fin n → ℝ) →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y)
    let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := Lc.toLinearMap
    have hle : Submodule.span ℝ (Set.range (E y)) ≤ LinearMap.ker L := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact LinearMap.mem_ker.2 (hEf y hy k)
    have hL0 : L ≠ 0 := by
      intro h0
      apply hreg y hy
      have h1 : Lc = 0 :=
        ContinuousLinearMap.coe_injective (h0.trans ContinuousLinearMap.toLinearMap_zero.symm)
      exact h1
    have hr1 : Module.finrank ℝ (LinearMap.range L) = 1 := by
      have h1 : Module.finrank ℝ (LinearMap.range L) ≤ 1 :=
        (Submodule.finrank_le _).trans (Module.finrank_self ℝ).le
      have h2 : Module.finrank ℝ (LinearMap.range L) ≠ 0 := by
        rw [Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
        exact hL0
      omega
    have hker : Module.finrank ℝ (LinearMap.ker L) = n - 1 := by
      have := LinearMap.finrank_range_add_finrank_ker L
      rw [Module.finrank_fin_fun, hr1] at this
      omega
    have hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range (E y))) = n - 1 := by
      rw [finrank_span_eq_card (hEi y hy), Fintype.card_fin]
    have heq := Submodule.eq_of_le_of_finrank_eq hle (hspan.trans hker.symm)
    have hv' : (show Fin n → ℝ from v) ∈ LinearMap.ker L := LinearMap.mem_ker.2 hv
    rw [← heq] at hv'
    exact hv'
  have hcoefF : ∀ j : Fin (n - 3), ∃ cf : (Fin 2 → ℝ) → Fin (n - 1) → ℝ,
      ContinuousOn cf whitneyHalf ∧ ∀ y ∈ whitneyHalf, ∑ k, cf y k • E y k = Fr y j := fun j =>
    exists_continuousOn_frameCoeff hψK hEc hEi (hFc j) (fun y hy => hEs y hy _ (hFf y hy j))
  choose cF hcFc hcFe using hcoefF
  have hdψc : ∀ i : Fin 2, ContinuousOn (fun y => (⟨Wd.ψ y,
      (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y (Pi.single i 1) : Fin n → ℝ)⟩ : TangentBundle I M))
      whitneyHalf := by
    intro i
    have hT := Wd.smooth.continuousOn_tangentMapWithin (by simp) Wd.isOpen_W.uniqueMDiffOn
    have hin : ContinuousOn (fun y : Fin 2 → ℝ =>
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin 2 → ℝ)).symm (y, Pi.single i 1) :
          TangentBundle 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ))) Wd.W :=
      ((tangentBundleModelSpaceHomeomorph _).symm.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn
    have hcomp := hT.comp hin (fun y hy => hy)
    refine (hcomp.congr fun y hy => ?_).mono hKW
    change _ = (⟨Wd.ψ y, mfderivWithin 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ Wd.W y (Pi.single i 1)⟩ :
      TangentBundle I M)
    rw [mfderivWithin_of_isOpen Wd.isOpen_W hy]
  have hdψf : ∀ y ∈ whitneyHalf, ∀ w : Fin 2 → ℝ,
      mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y) (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y w) = 0 := by
    intro y hy w
    have hyW := hKW hy
    have hψd : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y :=
      ((Wd.smooth y hyW).contMDiffAt (Wd.isOpen_W.mem_nhds hyW)).mdifferentiableAt (by simp)
    have hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) f (Wd.ψ y) := (hf (Wd.ψ y)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp y hfd hψd
    have hev : (f ∘ Wd.ψ) =ᶠ[𝓝 y] fun _ => c := by
      filter_upwards [Wd.isOpen_W.mem_nhds hyW] with z hz using Wd.level z hz
    have h0 : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ) (f ∘ Wd.ψ) y = 0 := by
      rw [hev.mfderiv_eq]
      simp
    have := congrArg (fun L => L w) (hcomp.symm.trans h0)
    exact this
  have hcoefT : ∀ i : Fin 2, ∃ cf : (Fin 2 → ℝ) → Fin (n - 1) → ℝ,
      ContinuousOn cf whitneyHalf ∧ ∀ y ∈ whitneyHalf, ∑ k, cf y k • E y k =
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y (Pi.single i 1) : Fin n → ℝ) := fun i =>
    exists_continuousOn_frameCoeff hψK hEc hEi (hdψc i) (fun y hy => hEs y hy _ (hdψf y hy _))
  choose cT hcTc hcTe using hcoefT
  let Φ : (Fin 2 → Fin (n - 1) → ℝ) × (Fin (n - 3) → Fin (n - 1) → ℝ) →
      (Fin (n - 1) → ℝ) → (Fin (n - 1) → ℝ) := fun P v =>
    ∑ i : Fin 2, coordN v i • P.1 i + ∑ j : Fin (n - 3), coordN v (2 + j) • P.2 j
  have hcoord : ∀ (v : Fin (n - 1) → ℝ) (m : ℕ),
      coordN v m = ∑ t, v t * coordN (Pi.single t (1 : ℝ)) m := by
    intro v m
    unfold coordN
    split_ifs with h
    · simp [Pi.single_apply]
    · simp
  have hΦlin : ∀ P (v : Fin (n - 1) → ℝ), Φ P v = ∑ t, v t • Φ P (Pi.single t 1) := by
    intro P v
    simp only [Φ, hcoord v, Finset.sum_smul, smul_add, Finset.smul_sum, smul_smul,
      Finset.sum_add_distrib]
    congr 1 <;> exact Finset.sum_comm
  have hΦ0 : ∀ P, Φ P 0 = 0 := by
    intro P
    simp [Φ, coordN]
  have hinjiff : ∀ P, Function.Injective (Φ P) ↔
      LinearIndependent ℝ (fun t : Fin (n - 1) => Φ P (Pi.single t 1)) := by
    intro P
    rw [Fintype.linearIndependent_iff]
    constructor
    · intro hP g hg
      have : Φ P g = Φ P 0 := by rw [hΦlin, hg, hΦ0]
      intro t
      exact congrFun (hP this) t
    · intro hP v w hvw
      have h1 : ∑ t, (v t - w t) • Φ P (Pi.single t 1) = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, ← hΦlin, hvw, sub_self]
      funext t
      exact sub_eq_zero.1 (hP _ h1 t)
  let U := {P : (Fin 2 → Fin (n - 1) → ℝ) × (Fin (n - 3) → Fin (n - 1) → ℝ) |
    Function.Injective (Φ P)}
  have hUo : IsOpen U := by
    have hc : Continuous fun P : (Fin 2 → Fin (n - 1) → ℝ) × (Fin (n - 3) → Fin (n - 1) → ℝ) =>
        fun t : Fin (n - 1) => Φ P (Pi.single t 1) := by
      refine continuous_pi fun t => ?_
      simp only [Φ]
      fun_prop
    have : U = (fun P => fun t : Fin (n - 1) => Φ P (Pi.single t 1)) ⁻¹'
        {g | LinearIndependent ℝ g} := by
      ext P
      exact hinjiff P
    rw [this]
    exact isOpen_setOfPred_linearIndependent.preimage hc
  have hfv : ∀ y, frameVec E y = Fintype.linearCombination ℝ (E y) := by
    intro y
    funext cc
    simp [frameVec, Fintype.linearCombination_apply]
  have hfvinj : ∀ y ∈ whitneyHalf, Function.Injective (frameVec E y) := by
    intro y hy a' b' hab
    have h1 : ∑ k, (a' k - b' k) • E y k = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 hab
    funext k
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 (hEi y hy) _ h1 k)
  have hmap : ∀ y ∈ whitneyHalf, ∀ (C : Fin (n - 3) → Fin (n - 1) → ℝ)
      (Z : Fin (n - 3) → TangentSpace I (Wd.ψ y)), (∀ j, Z j = frameVec E y (C j)) →
      ∀ v : Fin (n - 1) → ℝ,
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y (fun i => coordN v i) +
        ∑ j : Fin (n - 3), coordN v (2 + (j : ℕ)) • Z j =
        frameVec E y (Φ (fun i => cT i y, C) v) := by
    intro y hy C Z hZ v
    have he : (fun i : Fin 2 => coordN v i) =
        ∑ i : Fin 2, coordN v i • (Pi.single i (1 : ℝ) : Fin 2 → ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    let Dψ : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ) := mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y
    let Z' : Fin (n - 3) → Fin n → ℝ := Z
    change Dψ (fun i => coordN v i) + ∑ j : Fin (n - 3), coordN v (2 + (j : ℕ)) • Z' j = _
    rw [he, map_sum]
    simp only [map_smul]
    rw [hfv y]
    simp only [Φ, map_add, map_sum, map_smul]
    rw [← hfv y]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      exact (hcTe i y hy).symm
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      exact hZ j
  let Pm : (Fin 2 → ℝ) → (Fin 2 → Fin (n - 1) → ℝ) × (Fin (n - 3) → Fin (n - 1) → ℝ) :=
    fun y => (fun i => cT i y, fun j => cF j y)
  have hPc : ContinuousOn Pm whitneyHalf :=
    (continuousOn_pi.2 hcTc).prodMk (continuousOn_pi.2 hcFc)
  have hPU : Pm '' whitneyHalf ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    have hZ : ∀ j, (id (Fr y j) : TangentSpace I (Wd.ψ y)) = frameVec E y (cF j y) :=
      fun j => (hcFe j y hy).symm
    have h2 : Function.Injective (frameVec E y ∘ Φ (Pm y)) := by
      intro v w hvw
      apply hFr y hy
      exact (hmap y hy (fun j => cF j y) _ hZ v).trans
        (hvw.trans (hmap y hy (fun j => cF j y) _ hZ w).symm)
    exact h2.of_comp
  obtain ⟨δ, hδ, hδU⟩ := (hK.image_of_continuousOn hPc).exists_thickening_subset_open hUo hPU
  have hRq : 2 * ε ≤ (D.chart q hq).R ^ 2 := by
    nlinarith [(D.hrm q hq).2, D.rm_pos q hq]
  have hac : a ≤ c := by linarith [hfp.1]
  have hcb : c ≤ b := by linarith [hfq.2]
  have hRp : 2 * ε ≤ (D.chart p hp).R ^ 2 := by
    nlinarith [(D.hrm p hp).2, D.rm_pos p hp]
  obtain ⟨OL, hOL, hSOL, hGL, hsubL⟩ := leftCoord_submersion hf D hq hε (by linarith) hac hc₂.le
    (fun z hz x hx => hU z ⟨by linarith [hz.1], hz.2⟩ x hx)
  obtain ⟨OR, hOR, hSOR, hGR, hsubR⟩ := rightCoord_submersion hf D hp hε (by linarith) hc₁.le hcb
    (fun z hz x hx => hU z ⟨hz.1, by linarith [hz.2]⟩ x hx)
  have hYex : ∀ j : Fin (n - 3), ∃ Y : LevelField I f,
      (∀ y ∈ whitneyHalf, ∃ c' : Fin (n - 1) → ℝ, Y.Y (Wd.ψ y) = frameVec E y c' ∧
        ∀ k, |c' k - cF j y k| < δ) ∧
      ((j : ℕ) + 1 < ℓ → ∀ z ∈ D.leftSphere q hq ε c, ∃ N ∈ 𝓝 z, ∀ z' ∈ N,
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε) z'
          (Y.Y z') = 0) ∧
      (ℓ ≤ (j : ℕ) + 1 → ∀ z ∈ D.rightSphere p hp ε c, ∃ N ∈ 𝓝 z, ∀ z' ∈ N,
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε) z'
          (Y.Y z') = 0) := by
    intro j
    by_cases hj : (j : ℕ) + 1 < ℓ
    · obtain ⟨Y, hYt, hYa⟩ := exists_levelField_approx hf hOL hGL
        (D.isCompact_leftSphere q hq hRq c).isClosed hSOL (fun z hz => (hsubL z hz).2) hK hψK
        (Wd.inj.mono hKW) hreg hEc hEf hEi hEs (hcFc j) (fun y hy hS => by
          rw [show frameVec E y (cF j y) = Fr y j from hcFe j y hy]
          exact hFA y hy ((Wd.memA y (hKW hy)).1 hS) j hj) hδ
      exact ⟨Y, hYa, fun _ => hYt, fun h => absurd h (by omega)⟩
    · obtain ⟨Y, hYt, hYa⟩ := exists_levelField_approx hf hOR hGR
        (D.isCompact_rightSphere p hp hRp c).isClosed hSOR (fun z hz => (hsubR z hz).2) hK hψK
        (Wd.inj.mono hKW) hreg hEc hEf hEi hEs (hcFc j) (fun y hy hS => by
          rw [show frameVec E y (cF j y) = Fr y j from hcFe j y hy]
          exact hFB y hy ((Wd.memB y (hKW hy)).1 hS) j (by omega)) hδ
      exact ⟨Y, hYa, fun h => absurd h hj, fun _ => hYt⟩
  choose Ys hYa hYL hYR using hYex
  refine ⟨Ys, ?_, ?_, ?_⟩
  · intro y hy
    choose c' hc'e hc'c using fun j => hYa j y hy
    have hin : ((fun i => cT i y, c') :
        (Fin 2 → Fin (n - 1) → ℝ) × (Fin (n - 3) → Fin (n - 1) → ℝ)) ∈ U := by
      apply hδU
      rw [Metric.mem_thickening_iff]
      refine ⟨Pm y, mem_image_of_mem Pm hy, ?_⟩
      rw [Prod.dist_eq, dist_self, max_lt_iff]
      refine ⟨hδ, ?_⟩
      rw [dist_pi_lt_iff hδ]
      intro j
      rw [dist_pi_lt_iff hδ]
      intro k
      rw [Real.dist_eq]
      exact hc'c j k
    have h2 : Function.Injective (frameVec E y ∘ Φ (fun i => cT i y, c')) :=
      (hfvinj y hy).comp hin
    intro v w hvw
    apply h2
    exact (hmap y hy c' (fun j => (Ys j).Y (Wd.ψ y)) hc'e v).symm.trans
      (hvw.trans (hmap y hy c' _ hc'e w))
  · intro y hy h1
    have hmem := (Wd.memA y hy).2 h1
    have hev : ∀ j : Fin (n - 3), ∀ᶠ z in 𝓝 (Wd.ψ y), (j : ℕ) + 1 < ℓ →
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε) z
          ((Ys j).Y z) = 0 := by
      intro j
      by_cases hj : (j : ℕ) + 1 < ℓ
      · obtain ⟨N, hN, hNz⟩ := hYL j hj _ hmem
        filter_upwards [hN] with z hz _ using hNz z hz
      · exact Filter.Eventually.of_forall fun z h => absurd h hj
    exact ⟨_, Filter.eventually_all.2 hev, fun z hz j hj => hz j hj⟩
  · intro y hy h1
    have hmem := (Wd.memB y hy).2 h1
    have hev : ∀ j : Fin (n - 3), ∀ᶠ z in 𝓝 (Wd.ψ y), ℓ ≤ (j : ℕ) + 1 →
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε) z
          ((Ys j).Y z) = 0 := by
      intro j
      by_cases hj : ℓ ≤ (j : ℕ) + 1
      · obtain ⟨N, hN, hNz⟩ := hYR j hj _ hmem
        filter_upwards [hN] with z hz _ using hNz z hz
      · exact Filter.Eventually.of_forall fun z h => absurd h hj
    exact ⟨_, Filter.eventually_all.2 hev, fun z hz j hj => hz j hj⟩


theorem exists_whitneyFrame (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {p q : M} (hp : p ∈ crit) (hq : q ∈ crit) {ℓ : ℕ} (hkp : (D.chart p hp).k = ℓ)
    (hkq : (D.chart q hq).k = ℓ + 1) (h6 : 6 ≤ n) (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n)
    {ε c : ℝ} (hv : D.sardValid ε p hq hp) (hc₁ : f p + ε < c) (hc₂ : c < f q - ε)
    {w₁ w₂ : Fin (D.chart q hq).k → ℝ} (hw₁ : w₁ ∈ D.sardZeros p hq ε c hp)
    (hw₂ : w₂ ∈ D.sardZeros p hq ε c hp) (hs₁ : D.sardSign p hq ε c hp w₁ = 1)
    (hs₂ : D.sardSign p hq ε c hp w₂ = -1)
    (Wd : D.WhitneyDisc c hp hq ε
      (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w₁)))
      (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w₂)))) :
    ∃ Ys : Fin (n - 3) → LevelField I f,
      (∀ y ∈ whitneyHalf, Function.Injective (fun v : Fin (n - 1) → ℝ =>
        mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y (fun i => coordN v i) +
          ∑ j : Fin (n - 3), coordN v (2 + j) • (Ys j).Y (Wd.ψ y))) ∧
      (∀ y ∈ Wd.W, y 1 = 0 → ∃ N ∈ 𝓝 (Wd.ψ y), ∀ z ∈ N, ∀ j : Fin (n - 3), (j : ℕ) + 1 < ℓ →
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε) z
          ((Ys j).Y z) = 0) ∧
      ∀ y ∈ Wd.W, y 0 ^ 2 + y 1 ^ 2 = 1 → ∃ N ∈ 𝓝 (Wd.ψ y), ∀ z ∈ N, ∀ j : Fin (n - 3),
        ℓ ≤ (j : ℕ) + 1 →
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε) z
          ((Ys j).Y z) = 0 := by
  classical
  have hHc : IsCompact whitneyHalf := by
    have hcl : IsClosed whitneyHalf := by
      have h1 : IsClosed {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≤ 1} :=
        isClosed_le (by fun_prop) continuous_const
      have h2 : IsClosed {y : Fin 2 → ℝ | 0 ≤ y 1} :=
        isClosed_le continuous_const (continuous_apply 1)
      exact h1.inter h2
    refine (isCompact_closedBall (0 : Fin 2 → ℝ) 1).of_isClosed_subset hcl ?_
    intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · change |y 0| ≤ 1
      have h0 : y 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (y 1)]
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    · change |y 1| ≤ 1
      have h0 : y 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (y 0)]
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hHconv : Convex ℝ whitneyHalf := by
    intro x hx y hy s t hs ht hst
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have ht' : t = 1 - s := by linarith
      subst ht'
      nlinarith [mul_nonneg hs ht, sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1),
        mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x 0 - y 0)),
        mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x 1 - y 1))]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      positivity
  have hψc : ContinuousOn Wd.ψ whitneyHalf := Wd.smooth.continuousOn.mono Wd.half_subset
  have hfp : f p ∈ Ioo a b := D.inStrip p hp (D.chart p hp).p_mem_image_ball
  have hfq : f q ∈ Ioo a b := D.inStrip q hq (D.chart q hq).p_mem_image_ball
  have hreg : ∀ y ∈ whitneyHalf, mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y) ≠ 0 := by
    intro y hy h0
    have hlev : f (Wd.ψ y) = c := Wd.level y (Wd.half_subset hy)
    have hcIcc : c ∈ Icc a b := ⟨by linarith [hfp.1, hv.1], by linarith [hfq.2, hv.1]⟩
    have hcU : ∀ x hx, ∀ z ∈ D.smallBall x hx, f z ≠ c := by
      intro x hx z hz hzc
      exact hv.2.2.2.2.2.2 z (by rw [hzc]; exact ⟨hc₁.le, hc₂.le⟩) x hx hz
    have h1 := D.dfV_eq_neg_one_of_level hcIcc hcU hlev
    rw [dfV, h0] at h1
    simp at h1
  obtain ⟨E, hEc, hE⟩ := exists_levelFrame_along (I := I) hf hHc hHconv hψc hreg
  have hEf : ∀ y ∈ whitneyHalf, ∀ j, mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y) (E y j) = 0 :=
    fun y hy => (hE y hy).1
  have hEi : ∀ y ∈ whitneyHalf, LinearIndependent ℝ (E y) := fun y hy => (hE y hy).2
  obtain ⟨T, SL, SR, hW, hT, hSL, hSR⟩ := whitney_corner_frames hf D hp hq hkp hkq h6 hℓ hℓn hv
    hc₁ hc₂ hw₁ hw₂ hs₁ hs₂ Wd E hEc hEf hEi
  obtain ⟨Fb, hFbc, hFbi, hFbL, hFbR⟩ := exists_normalFrame_boundary hℓ (by omega) hW
  obtain ⟨Fr', hFr'c, hFr'i, hFr'L, hFr'R⟩ := exists_normalFrame_euclid hℓ (by omega)
    (by omega) hW.contT hW.indT Fb hFbc hFbi
  let Fr : (Fin 2 → ℝ) → Fin (n - 3) → (Fin n → ℝ) := fun y j => frameVec E y (Fr' y j)
  have hFc : ∀ j, ContinuousOn (fun y => (⟨Wd.ψ y, Fr y j⟩ : TangentBundle I M)) whitneyHalf := by
    intro j
    have hcj : ContinuousOn (fun y => Fr' y j) whitneyHalf :=
      (continuous_apply j).comp_continuousOn hFr'c
    exact continuousOn_frameVec_tangentBundle hψc hEc hcj
  have hFf : ∀ y ∈ whitneyHalf, ∀ j, mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y) (Fr y j) = 0 := by
    intro y hy j
    refine (map_sum (mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y)).toLinearMap (fun k => Fr' y j k • E y k)
      Finset.univ).trans (Finset.sum_eq_zero fun k _ => ?_)
    refine (map_smul (mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y)).toLinearMap (Fr' y j k) (E y k)).trans ?_
    have h0 := hEf y hy k
    change Fr' y j k • mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y) (E y k) = 0
    rw [h0, smul_zero]
  have hFA : ∀ y ∈ whitneyHalf, y 1 = 0 → ∀ j : Fin (n - 3), (j : ℕ) + 1 < ℓ →
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε) (Wd.ψ y)
        (Fr y j) = 0 := by
    intro y hy hy1 j hj
    change mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε)
      (Wd.ψ y) (frameVec E y (Fr' y j)) = 0
    rw [hFr'L y hy hy1 j hj, hFbL y hy hy1 j hj]
    exact hSL y hy hy1 _
  have hFB : ∀ y ∈ whitneyHalf, y 0 ^ 2 + y 1 ^ 2 = 1 → ∀ j : Fin (n - 3), ℓ ≤ (j : ℕ) + 1 →
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε) (Wd.ψ y)
        (Fr y j) = 0 := by
    intro y hy hy1 j hj
    change mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε)
      (Wd.ψ y) (frameVec E y (Fr' y j)) = 0
    rw [hFr'R y hy hy1 j hj, hFbR y hy hy1 j hj]
    exact hSR y hy hy1 _
  have hFr : ∀ y ∈ whitneyHalf, Function.Injective (fun v : Fin (n - 1) → ℝ =>
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y (fun i => coordN v i) +
        ∑ j : Fin (n - 3), coordN v (2 + j) • (id (Fr y j) : TangentSpace I (Wd.ψ y))) := by
    intro y hy
    set L := mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y with hLdef
    have hL : ∀ v : Fin (n - 1) → ℝ, (id (L (fun i => coordN v i)) : Fin n → ℝ) =
        ∑ i : Fin 2, coordN v i • frameVec E y (T y i) := by
      intro v
      have h1 : (fun i : Fin 2 => coordN v i) =
          ∑ i : Fin 2, coordN v i • (Pi.single i 1 : Fin 2 → ℝ) := by
        ext t
        fin_cases t <;> simp [Fin.sum_univ_two]
      rw [h1]
      refine (map_sum L.toLinearMap _ Finset.univ).trans (Finset.sum_congr rfl fun i _ => ?_)
      refine (map_smul L.toLinearMap _ _).trans ?_
      rw [hT y hy i]
      rfl
    have hexp : ∀ v : Fin (n - 1) → ℝ,
        (id (L (fun i => coordN v i)) : Fin n → ℝ) +
          ∑ j : Fin (n - 3), coordN v (2 + j) • frameVec E y (Fr' y j) =
        ∑ k, (∑ i : Fin 2, coordN v i * T y i k +
          ∑ j : Fin (n - 3), coordN v (2 + j) * Fr' y j k) • E y k := by
      intro v
      rw [hL v]
      simp only [frameVec, Finset.smul_sum, smul_smul, add_smul, Finset.sum_smul,
        Finset.sum_add_distrib]
      congr 1 <;> exact Finset.sum_comm
    intro v w hvw
    have h1 : ∑ k, (∑ i : Fin 2, coordN v i * T y i k +
          ∑ j : Fin (n - 3), coordN v (2 + j) * Fr' y j k) • E y k =
        ∑ k, (∑ i : Fin 2, coordN w i * T y i k +
          ∑ j : Fin (n - 3), coordN w (2 + j) * Fr' y j k) • E y k := by
      rw [← hexp v, ← hexp w]
      exact hvw
    have hc := Fintype.linearIndependent_iff.1 (hEi y hy)
      (fun k => (∑ i : Fin 2, coordN v i * T y i k +
          ∑ j : Fin (n - 3), coordN v (2 + j) * Fr' y j k) -
        (∑ i : Fin 2, coordN w i * T y i k +
          ∑ j : Fin (n - 3), coordN w (2 + j) * Fr' y j k))
      (by simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self])
    let g : Fin (2 + (n - 1 - 2)) → ℝ :=
      Fin.append (fun i : Fin 2 => coordN v i - coordN w i)
        (fun j : Fin (n - 1 - 2) => coordN v (2 + j) - coordN w (2 + j))
    have hg : ∑ i, g i • Fin.append (T y) (Fr' y) i = 0 := by
      rw [Fin.sum_univ_add]
      simp only [g, Fin.append_left, Fin.append_right]
      ext t
      have ht : (∑ i : Fin 2, coordN v i * T y i t +
          ∑ j : Fin (n - 1 - 2), coordN v (2 + j) * Fr' y j t) -
        (∑ i : Fin 2, coordN w i * T y i t +
          ∑ j : Fin (n - 1 - 2), coordN w (2 + j) * Fr' y j t) = 0 := hc t
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        sub_mul, Finset.sum_sub_distrib]
      linarith
    have hg0 := Fintype.linearIndependent_iff.1 (hFr'i y hy) g hg
    funext k
    have hvk : coordN v k = v k := by simp [coordN]
    have hwk : coordN w k = w k := by simp [coordN]
    by_cases hk : (k : ℕ) < 2
    · have h2 := hg0 (Fin.castAdd (n - 1 - 2) ⟨k, hk⟩)
      simp only [g, Fin.append_left] at h2
      linarith
    · have h2 := hg0 (Fin.natAdd 2 ⟨(k : ℕ) - 2, by have := k.isLt; omega⟩)
      simp only [g, Fin.append_right] at h2
      have e : 2 + ((k : ℕ) - 2) = k := by omega
      rw [e] at h2
      linarith
  exact levelFields_of_normalFrame hf D hp hq hkp hkq h6 hℓ hℓn hv hc₁ hc₂ Wd Fr hFc hFf hFr
    hFA hFB


end GradientLikeStrip

end DifferentialGeometry.Topology
end

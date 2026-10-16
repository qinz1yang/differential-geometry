import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleLevels
import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.AngleEstimates
import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.CollarCriterion
import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.CoordSubmersion
import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.Def
import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.FlowStrip
import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.LevelFieldCalculus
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

theorem diameterStrip_middle (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {p q : M} (hp : p ∈ crit) (hq : q ∈ crit) {ε c : ℝ} (hv : D.sardValid ε p hq hp)
    (hc₁ : f p + ε < c) (hc₂ : c < f q - ε) {γA : ℝ → M} (hγA : ContMDiff 𝓘(ℝ, ℝ) I ∞ γA)
    (hmemA : ∀ t ∈ Icc (-1 : ℝ) 1, γA t ∈ D.leftSphere q hq ε c ∧
      (γA t ∈ D.rightSphere p hp ε c ↔ t = -1 ∨ t = 1))
    (X : LevelField I f)
    (htr : ∀ t ∈ Icc (-1 : ℝ) 1,
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε) (γA t)
        (X.Y (γA t)) ≠ 0)
    {Ω : Set (Fin 2 → ℝ)} (hΩ : IsOpen Ω) {σ τ : (Fin 2 → ℝ) → ℝ}
    (hψ : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ (fun y => X.flow (τ y) (γA (σ y))) Ω)
    (hτ0 : ∀ y ∈ Ω, τ y = 0 ↔ y 1 = 0)
    (hbd : ∀ y ∈ Ω, |σ y - y 0| ≤ |y 1| ∧ |τ y| ≤ 2 * |y 1|)
    (hτd : ∀ y ∈ Ω, y 1 = 0 → fderiv ℝ τ y (Pi.single 1 1) ≠ 0)
    (hder : ∀ y ∈ Ω, τ y = 0 → ∀ v : Fin 2 → ℝ,
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) I (fun y' => X.flow (τ y') (γA (σ y'))) y v =
        fderiv ℝ σ y v • (mfderiv 𝓘(ℝ, ℝ) I γA (σ y) 1 : TangentSpace I (γA (σ y))) +
          fderiv ℝ τ y v • X.Y (γA (σ y)))
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ r > 0, ∀ y ∈ Ω, |y 0| ≤ 1 - κ → |y 1| < r →
      (X.flow (τ y) (γA (σ y)) ∈ D.leftSphere q hq ε c ↔ y 1 = 0) ∧
      X.flow (τ y) (γA (σ y)) ∉ D.rightSphere p hp ε c ∧ y 0 ^ 2 + y 1 ^ 2 ≠ 1 ∧
      (y 1 = 0 → fderiv ℝ (fun y' => D.leftCoord q hq ε (X.flow (τ y') (γA (σ y')))) y
        (Pi.single 1 1) ≠ 0) := by
  obtain ⟨hε, -, -, hrmp, hrmq, -, hUv⟩ := hv
  have hp0 : f p ∈ Ioo a b :=
    D.inStrip p hp ⟨0, (D.chart p hp).zero_mem_ball, (D.chart p hp).hχ0⟩
  have hq0 : f q ∈ Ioo a b :=
    D.inStrip q hq ⟨0, (D.chart q hq).zero_mem_ball, (D.chart q hq).hχ0⟩
  have hac : a ≤ c := by linarith [hp0.1]
  have hcb : c ≤ b := by linarith [hq0.2]
  have hrmq2 : 2 * ε < D.rm q hq ^ 2 := by linarith
  have hU : ∀ y, f y ∈ Icc c (f q - ε) → ∀ x hx, y ∉ D.smallBall x hx := fun y hy =>
    hUv y ⟨by linarith [hy.1], hy.2⟩
  have hRq : 2 * ε ≤ (D.chart q hq).R ^ 2 := by
    have h1 : D.rm q hq ≤ (D.chart q hq).R := (D.hrm q hq).2
    have h0 : 0 < D.rm q hq := D.rm_pos q hq
    nlinarith
  have hRp : 2 * ε ≤ (D.chart p hp).R ^ 2 := by
    have h1 : D.rm p hp ≤ (D.chart p hp).R := (D.hrm p hp).2
    have h0 : 0 < D.rm p hp := D.rm_pos p hp
    nlinarith
  have hSLlev : D.leftSphere q hq ε c ⊆ f ⁻¹' {c} :=
    D.leftSphere_subset_level hf q hq hRq ⟨hac, hcb⟩ (fun y hy x hx =>
      hU y (by rwa [uIcc_of_ge hc₂.le] at hy) x hx)
  obtain ⟨O, hO, hSO, hG, -⟩ := D.leftCoord_submersion hf hq hε hrmq2 hac hc₂.le hU
  have hG0 : ∀ t ∈ Icc (-1 : ℝ) 1, D.leftCoord q hq ε (γA t) = 0 := fun t ht =>
    ((D.mem_leftSphere_iff_coord hf hq hε hrmq2 hac hc₂.le hU (hSLlev (hmemA t ht).1)).1
      (hmemA t ht).1).1
  have hγO : ∀ t ∈ Icc (-1 : ℝ) 1, γA t ∈ O := fun t ht => hSO (hmemA t ht).1
  obtain ⟨η₁, hη₁, hK5⟩ := exists_flowStrip_zero_iff X hγA.continuous hO hγO hG hG0 htr
  have hSRc : IsClosed (D.rightSphere p hp ε c) := (D.isCompact_rightSphere p hp hRp c).isClosed
  obtain ⟨η₂, hη₂, hK8⟩ := X.exists_flow_mem hγA.continuous
    (isCompact_Icc (a := -1 + κ) (b := 1 - κ)) hSRc.isOpen_compl (fun t ht => by
      have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      intro hmem
      rcases ((hmemA t ht').2).1 hmem with h | h <;> linarith [ht.1, ht.2])
  have hflow0 : ∀ x, X.flow 0 x = x := fun x => by
    unfold LevelField.flow
    exact DifferentialGeometry.Analysis.ODE.curveAt_zero _ _ x
  refine ⟨min (κ / 2) (min (η₁ / 2) (η₂ / 2)), by positivity, ?_⟩
  intro y hy hy0 hy1
  have hr1 : |y 1| < κ / 2 := lt_of_lt_of_le hy1 (min_le_left _ _)
  have hr2 : |y 1| < η₁ / 2 :=
    lt_of_lt_of_le hy1 ((min_le_right _ _).trans (min_le_left _ _))
  have hr3 : |y 1| < η₂ / 2 :=
    lt_of_lt_of_le hy1 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hbσ, hbτ⟩ := hbd y hy
  have hσ1 := abs_le.1 hbσ
  have hy0' := abs_le.1 hy0
  have hy1' := abs_lt.1 hr1
  have hσo : σ y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hσ : σ y ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hσo
  have hτ : τ y ∈ Ioo (-η₁) η₁ := by
    have := abs_lt.1 (lt_of_le_of_lt hbτ (by linarith : 2 * |y 1| < η₁))
    exact ⟨this.1, this.2⟩
  obtain ⟨hzO, hzG⟩ := hK5 (σ y) hσ (τ y) hτ
  have hfz : f (X.flow (τ y) (γA (σ y))) = c := by
    rw [X.comp_flow hf]
    exact hSLlev (hmemA _ hσ).1
  refine ⟨⟨fun hmem => ?_, fun h1 => ?_⟩, ?_, ?_, fun h1 => ?_⟩
  · have h := ((D.mem_leftSphere_iff_coord hf hq hε hrmq2 hac hc₂.le hU hfz).1 hmem).1
    exact (hτ0 y hy).1 (hzG.1 h)
  · rw [(hτ0 y hy).2 h1, hflow0]
    exact (hmemA _ hσ).1
  · exact hK8 (σ y) (y 0) ⟨by linarith, by linarith⟩ (lt_of_le_of_lt hbσ (by linarith))
      (τ y) (lt_of_le_of_lt hbτ (by linarith))
  · intro hsq
    have h0 : y 0 ^ 2 ≤ (1 - κ) ^ 2 := by nlinarith
    have h1 : y 1 ^ 2 < (κ / 2) ^ 2 := by nlinarith
    nlinarith
  · have hτ0' : τ y = 0 := (hτ0 y hy).2 h1
    have hψy : X.flow (τ y) (γA (σ y)) = γA (σ y) := by rw [hτ0', hflow0]
    have hψd : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℝ) I
        (fun y' => X.flow (τ y') (γA (σ y'))) y :=
      (hψ.mdifferentiableOn (by simp)).mdifferentiableAt (hΩ.mem_nhds hy)
    have hGd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k)))
        (D.leftCoord q hq ε) (X.flow (τ y) (γA (σ y))) :=
      (hG.mdifferentiableOn (by simp)).mdifferentiableAt (hO.mem_nhds hzO)
    have hcomp := mfderiv_comp y hGd hψd
    rw [mfderiv_eq_fderiv] at hcomp
    have hval : fderiv ℝ (fun y' => D.leftCoord q hq ε (X.flow (τ y') (γA (σ y')))) y
        (Pi.single 1 1) =
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε)
          (X.flow (τ y) (γA (σ y)))
          (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I (fun y' => X.flow (τ y') (γA (σ y'))) y
            (Pi.single 1 1)) := by
      have := congrArg (fun L => L (Pi.single 1 1)) hcomp
      exact this
    have hγz : mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k)))
        (D.leftCoord q hq ε) (γA (σ y))
        (mfderiv 𝓘(ℝ, ℝ) I γA (σ y) 1 : TangentSpace I (γA (σ y))) = 0 := by
      have hGd' : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k)))
          (D.leftCoord q hq ε) (γA (σ y)) :=
        (hG.mdifferentiableOn (by simp)).mdifferentiableAt (hO.mem_nhds (hγO _ hσ))
      have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γA (σ y) := hγA.mdifferentiableAt (by simp)
      have hc := mfderiv_comp (σ y) hGd' hγd
      rw [mfderiv_eq_fderiv] at hc
      have hev : (D.leftCoord q hq ε ∘ γA) =ᶠ[𝓝 (σ y)] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhds hσo.1 hσo.2] with t ht
        exact hG0 t (Ioo_subset_Icc_self ht)
      have h0 : fderiv ℝ (D.leftCoord q hq ε ∘ γA) (σ y) = 0 := by
        rw [hev.fderiv_eq]
        exact fderiv_const_apply 0
      have h2 : (fderiv ℝ (D.leftCoord q hq ε ∘ γA) (σ y)) 1 = 0 := by
        rw [h0]
        rfl
      exact (DFunLike.congr_fun hc 1).symm.trans h2
    rw [hval]
    rw [hψy]
    have key : ∀ w : TangentSpace I (γA (σ y)),
        w = fderiv ℝ σ y (Pi.single 1 1) •
            (mfderiv 𝓘(ℝ, ℝ) I γA (σ y) 1 : TangentSpace I (γA (σ y))) +
          fderiv ℝ τ y (Pi.single 1 1) • X.Y (γA (σ y)) →
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε)
          (γA (σ y)) w ≠ 0 := by
      rintro w rfl
      rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
        ContinuousLinearMap.map_smul, hγz, smul_zero, zero_add]
      exact smul_ne_zero (hτd y hy h1) (htr _ hσ)
    exact key _ (hder y hy hτ0' (Pi.single 1 1))


theorem exists_diameterStrip (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {p q : M} (hp : p ∈ crit) (hq : q ∈ crit) {ℓ : ℕ} (hkp : (D.chart p hp).k = ℓ)
    (hkq : (D.chart q hq).k = ℓ + 1) (h6 : 6 ≤ n) (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n)
    {ε c : ℝ} (hv : D.sardValid ε p hq hp) (hc₁ : f p + ε < c) (hc₂ : c < f q - ε)
    {x₁ x₂ : M} {U₁ U₂ : Set (Fin (n - 1) → ℝ)}
    {φ₁ φ₂ : (Fin (n - 1) → ℝ) → M} (hφ₁ : D.IsCornerChart c hp hq ε ℓ x₁ U₁ φ₁)
    (hφ₂ : D.IsCornerChart c hp hq ε ℓ x₂ U₂ φ₂) {γA γB : ℝ → M} {a₁ a₂ b₁ b₂ : Fin (n - 1) → ℝ}
    {δ : ℝ} (harcs : D.IsWhitneyArcs c hp hq ε ℓ φ₁ φ₂ U₁ U₂ γA γB a₁ a₂ b₁ b₂ δ)
    (X : LevelField I f) {V₁ V₂ : Set (Fin (n - 1) → ℝ)} (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (h0V₁ : (0 : Fin (n - 1) → ℝ) ∈ V₁) (h0V₂ : (0 : Fin (n - 1) → ℝ) ∈ V₂) (hV₁U : V₁ ⊆ U₁)
    (hV₂U : V₂ ⊆ U₂)
    (hX₁ : ∀ z ∈ V₁, X.Y (φ₁ z) = mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I φ₁ z b₁)
    (hX₂ : ∀ z ∈ V₂, X.Y (φ₂ z) = mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I φ₂ z b₂)
    (htr : ∀ t ∈ Icc (-1 : ℝ) 1,
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε) (γA t)
        (X.Y (γA t)) ≠ 0) :
    ∃ ρ r₁ : ℝ, 0 < ρ ∧ 0 < r₁ ∧ ∃ (N : Set (Fin 2 → ℝ)) (ψ : (Fin 2 → ℝ) → M),
      {y | y ∈ whitneyHalf ∧ y 1 ≤ r₁} ⊆ N ∧ D.IsWhitneyCollar c hp hq ε x₁ x₂ N ψ ∧
      (∀ y ∈ N, dist y ![-1, 0] < ρ →
        ψ y = φ₁ ((1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₁ + (Real.pi - whitneyAngle y) • b₁)) ∧
      (∀ y ∈ N, dist y ![1, 0] < ρ →
        ψ y = φ₂ ((1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₂ + whitneyAngle y • b₂)) ∧
      ∀ O : Set M, IsOpen O → ∀ κ : ℝ, 0 < κ → (∀ t ∈ Icc (-1 + κ) (1 - κ), γA t ∈ O) →
        ∃ r' > 0, ∀ y ∈ N, |y 1| < r' → |y 0| ≤ 1 - 2 * κ → ψ y ∈ O := by
  classical
  have _ : 6 ≤ n ∧ 2 ≤ ℓ ∧ ℓ + 3 ≤ n := ⟨h6, hℓ, hℓn⟩
  obtain ⟨hε, -, -, h8p, h8q, hpq, hU⟩ := id hv
  have hq0 : f q ∈ Ioo a b :=
    D.inStrip q hq ⟨0, (D.chart q hq).zero_mem_ball, (D.chart q hq).hχ0⟩
  have hp0 : f p ∈ Ioo a b :=
    D.inStrip p hp ⟨0, (D.chart p hp).zero_mem_ball, (D.chart p hp).hχ0⟩
  have hac : a ≤ c := by linarith [hp0.1]
  have hcb : c ≤ b := by linarith [hq0.2]
  have hrmq : 2 * ε < D.rm q hq ^ 2 := by linarith
  have hRq : 2 * ε ≤ (D.chart q hq).R ^ 2 := by
    have h1 := (D.hrm q hq).2
    have h2 : D.rm q hq ^ 2 ≤ (D.chart q hq).R ^ 2 :=
      pow_le_pow_left₀ (D.rm_pos q hq).le h1 2
    linarith
  have hUq : ∀ y, f y ∈ Icc c (f q - ε) → ∀ x hx, y ∉ D.smallBall x hx :=
    fun y hy => hU y ⟨by linarith [hy.1], hy.2⟩
  have hlevS : D.leftSphere q hq ε c ⊆ f ⁻¹' {c} :=
    D.leftSphere_subset_level hf q hq hRq ⟨hac, hcb⟩ (fun y hy => by
      rw [uIcc_of_ge hc₂.le] at hy
      exact hUq y hy)
  obtain ⟨OL, hOL, hSOL, hGsm, -⟩ := leftCoord_submersion hf D hq hε hrmq hac hc₂.le hUq
  have hδ := harcs.hδ
  have hcoord_smul : ∀ (s : ℝ) (v : Fin (n - 1) → ℝ) (j : ℕ), coordN (s • v) j = s * coordN v j := by
    intro s v j
    unfold coordN
    split_ifs <;> simp
  have hG0 : ∀ t ∈ Ioo (-1 - δ) (1 + δ), D.leftCoord q hq ε (γA t) = 0 := by
    intro t ht
    by_cases h1 : t < -1
    · obtain ⟨hmem, heq⟩ := harcs.endA₁ t (by rw [abs_lt]; constructor <;> linarith [ht.1])
      rw [heq]
      ext i
      rw [hφ₁.coordL _ hmem i, hcoord_smul, harcs.dirA.2.2.1 _ (Nat.le_add_right _ _), mul_zero]
      rfl
    by_cases h2 : 1 < t
    · obtain ⟨hmem, heq⟩ := harcs.endA₂ t (by rw [abs_lt]; constructor <;> linarith [ht.2])
      rw [heq]
      ext i
      rw [hφ₂.coordL _ hmem i, hcoord_smul, harcs.dirA.2.2.2 _ (Nat.le_add_right _ _), mul_zero]
      rfl
    have htI : t ∈ Icc (-1 : ℝ) 1 := ⟨not_lt.1 h1, not_lt.1 h2⟩
    have hS := (harcs.memA t htI).1
    exact ((mem_leftSphere_iff_coord hf D hq hε hrmq hac hc₂.le hUq (hlevS hS)).1 hS).1
  have hdG0 : ∀ t ∈ Icc (-1 : ℝ) 1,
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε) (γA t)
        (mfderiv 𝓘(ℝ, ℝ) I γA t 1) = 0 := by
    intro t ht
    have hGd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k)))
        (D.leftCoord q hq ε) (γA t) :=
      ((hGsm _ (hSOL (harcs.memA t ht).1)).contMDiffAt
        (hOL.mem_nhds (hSOL (harcs.memA t ht).1))).mdifferentiableAt (by simp)
    have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γA t :=
      (harcs.smoothA t).mdifferentiableAt (by simp)
    have hev : (D.leftCoord q hq ε ∘ γA) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds (show -1 - δ < t by linarith [ht.1])
        (show t < 1 + δ by linarith [ht.2])] with s hs
      exact hG0 s hs
    have h1 := (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ))
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))))
      (0 : EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) t).congr_of_eventuallyEq hev
    have h2 := hGd.hasMFDerivAt.comp t hγd.hasMFDerivAt
    have h3 := h2.mfderiv.symm.trans h1.mfderiv
    have h4 := congrArg (fun L => L 1) h3
    simpa using h4
  have hind : ∀ t ∈ Icc (-1 : ℝ) 1,
      LinearIndependent ℝ ![(mfderiv 𝓘(ℝ, ℝ) I γA t 1 : TangentSpace I (γA t)), X.Y (γA t)] := by
    intro t ht
    rw [LinearIndependent.pair_iff]
    intro s u hsu
    have h1 := congrArg (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k)))
      (D.leftCoord q hq ε) (γA t)) hsu
    rw [map_add, map_smul, map_smul, hdG0 t ht, smul_zero, zero_add, map_zero] at h1
    have hu : u = 0 := by
      rcases smul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd h (htr t ht)
    rw [hu, zero_smul, add_zero] at hsu
    refine ⟨?_, hu⟩
    rcases smul_eq_zero.1 hsu with h | h
    · exact h
    · exact absurd h (harcs.immA t ht)
  obtain ⟨r₀, ρ₀, hr₀, hr₀ρ₀, hρ₀, σ, τ, hσs, hτs, hτ0, hσline, hbd, hinjστ, himmστ, hcornL,
    hcornR⟩ := exists_diameterReparam
  set Sg : Set (Fin 2 → ℝ) := {y | |y 0| < 1 + r₀ ∧ |y 1| < r₀} with hSgdef
  have hSgo : IsOpen Sg :=
    (isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (continuous_apply 1)) continuous_const)
  obtain ⟨hψsm, hder, η, hη, hII⟩ := exists_reparamFlowStrip X harcs.smoothA
    (by norm_num : (-1 : ℝ) ≤ 1) harcs.injA hind hSgo hσs hτs hinjστ
    (fun y hy => himmστ y hy.1 hy.2)
  have hpi : ∀ (u w : (Fin 2 → ℝ) → ℝ) (y : Fin 2 → ℝ), DifferentiableAt ℝ u y →
      DifferentiableAt ℝ w y → ∀ v, fderiv ℝ (fun y' => ![u y', w y']) y v =
        ![fderiv ℝ u y v, fderiv ℝ w y v] := by
    intro u w y hu hw v
    have h : HasFDerivAt (fun y' => ![u y', w y'])
        (ContinuousLinearMap.pi (fun i => ![fderiv ℝ u y, fderiv ℝ w y] i)) y := by
      rw [hasFDerivAt_pi']
      intro i
      fin_cases i
      · simpa using hu.hasFDerivAt
      · simpa using hw.hasFDerivAt
    rw [h.fderiv]
    ext i
    fin_cases i <;> simp
  have hτd : ∀ y ∈ Sg, y 1 = 0 → fderiv ℝ τ y (Pi.single 1 1) ≠ 0 := by
    intro y hy hy1
    have hσd : DifferentiableAt ℝ σ y :=
      (hσs.contDiffAt (hSgo.mem_nhds hy)).differentiableAt (by simp)
    have hτdd : DifferentiableAt ℝ τ y :=
      (hτs.contDiffAt (hSgo.mem_nhds hy)).differentiableAt (by simp)
    have hline : ∀ s : ℝ, y + s • Pi.single 0 1 = ![y 0 + s, 0] := by
      intro s
      ext i
      fin_cases i <;> simp [hy1]
    have hlin : HasDerivAt (fun s : ℝ => y + s • (Pi.single 0 1 : Fin 2 → ℝ))
        (Pi.single 0 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 0 1 : Fin 2 → ℝ)).const_add y
    have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), |y 0 + s| < 1 + r₀ := by
      have hc : Continuous fun s : ℝ => |y 0 + s| := by fun_prop
      have h0 : |y 0 + 0| < 1 + r₀ := by simpa using hy.1
      exact hc.continuousAt.eventually (isOpen_Iio.mem_nhds h0)
    have hτline : fderiv ℝ τ y (Pi.single 0 1) = 0 := by
      have hτ' : HasFDerivAt τ (fderiv ℝ τ y) (y + (0 : ℝ) • (Pi.single 0 1 : Fin 2 → ℝ)) := by
        simpa using hτdd.hasFDerivAt
      have h1 := hτ'.comp_hasDerivAt (0 : ℝ) hlin
      have h2 : HasDerivAt (τ ∘ fun s : ℝ => y + s • (Pi.single 0 1 : Fin 2 → ℝ)) 0 0 := by
        refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [hnear] with s hs
        change τ (y + s • Pi.single 0 1) = 0
        rw [hline s]
        exact (hτ0 _ (by simpa using hs) (by simpa using hr₀)).2 (by simp)
      exact h1.unique h2
    have hσline' : fderiv ℝ σ y (Pi.single 0 1) = 1 := by
      have hσ' : HasFDerivAt σ (fderiv ℝ σ y) (y + (0 : ℝ) • (Pi.single 0 1 : Fin 2 → ℝ)) := by
        simpa using hσd.hasFDerivAt
      have h1 := hσ'.comp_hasDerivAt (0 : ℝ) hlin
      have h2 : HasDerivAt (σ ∘ fun s : ℝ => y + s • (Pi.single 0 1 : Fin 2 → ℝ)) 1 0 := by
        have h3 : HasDerivAt (fun s : ℝ => y 0 + s) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (y 0)
        refine h3.congr_of_eventuallyEq ?_
        filter_upwards [hnear] with s hs
        change σ (y + s • Pi.single 0 1) = y 0 + s
        rw [hline s]
        exact hσline _ hs
      exact h1.unique h2
    intro h0
    have hv : (Pi.single 1 1 - fderiv ℝ σ y (Pi.single 1 1) • Pi.single 0 1 : Fin 2 → ℝ) ≠ 0 := by
      intro h
      have := congrFun h 1
      simp at this
    apply hv
    apply himmστ y hy.1 hy.2
    rw [map_zero, hpi σ τ y hσd hτdd, map_sub, map_smul, map_sub, map_smul, hσline', h0,
      hτline]
    ext i
    fin_cases i <;> simp
  obtain ⟨hθs, hθrefl, hθpos, hθpolar, hθinj, hθd⟩ := whitneyAngle_spec
  have hK1 := LevelField.eventually_flow_eq_of_chartDir X hV₁ (hφ₁.smooth.mono hV₁U) hX₁ h0V₁
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.eventually_nhds_iff.1 hK1
  have hK2 := LevelField.eventually_flow_eq_of_chartDir X hV₂ (hφ₂.smooth.mono hV₂U) hX₂ h0V₂
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.eventually_nhds_iff.1 hK2
  obtain ⟨ρ, hρpos, hρρ₀, hρ14, hρδ, hρ1, hρ2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ρ ≤ 1 / 4 ∧
      ρ ≤ δ / 2 ∧ 2 * ρ * (‖a₁‖ + 1) ≤ ε₁ ∧ 2 * ρ * (‖a₂‖ + 1) ≤ ε₂ := by
    have hρ₀pos : 0 < ρ₀ := by linarith
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ε₁ / (2 * (‖a₁‖ + 1)) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ε₂ / (2 * (‖a₂‖ + 1)) := ⟨_, rfl⟩
    have hApos : 0 < A := by rw [hA]; positivity
    have hBpos : 0 < B := by rw [hB]; positivity
    have hA' : 2 * A * (‖a₁‖ + 1) = ε₁ := by
      rw [hA]; field_simp
    have hB' : 2 * B * (‖a₂‖ + 1) = ε₂ := by
      rw [hB]; field_simp
    refine ⟨min (min ρ₀ (1 / 4)) (min (δ / 2) (min A B)), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min hρ₀pos (by norm_num)) (lt_min (by linarith) (lt_min hApos hBpos))
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · have h : min (min ρ₀ (1 / 4)) (min (δ / 2) (min A B)) ≤ A :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [← hA']
      have h2 : (0 : ℝ) ≤ ‖a₁‖ + 1 := by positivity
      have := mul_le_mul_of_nonneg_right h h2
      linarith
    · have h : min (min ρ₀ (1 / 4)) (min (δ / 2) (min A B)) ≤ B :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [← hB']
      have h2 : (0 : ℝ) ≤ ‖a₂‖ + 1 := by positivity
      have := mul_le_mul_of_nonneg_right h h2
      linarith
  have hdist : ∀ (y : Fin 2 → ℝ) (x0 : ℝ), dist y ![x0, 0] < ρ → |y 0 - x0| < ρ ∧ |y 1| < ρ := by
    intro y x0 h
    rw [dist_pi_lt_iff hρpos] at h
    have h0 := h 0
    have h1 := h 1
    simp only [Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at h0 h1
    exact ⟨h0, h1⟩
  have hcor₁ : ∀ y ∈ Sg, dist y ![-1, 0] < ρ →
      (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₁ + (Real.pi - whitneyAngle y) • b₁ ∈ V₁ ∧
      X.flow (τ y) (γA (σ y)) =
        φ₁ ((1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₁ + (Real.pi - whitneyAngle y) • b₁) := by
    intro y hy hd
    obtain ⟨hd0, hd1⟩ := hdist y (-1) hd
    have hy0 : y 0 < -1 + ρ₀ := by have := (abs_lt.1 hd0).2; linarith
    obtain ⟨hσy, hτy⟩ := hcornL y hy.1 hy.2 hy0
    obtain ⟨hbd1, hbd2⟩ := hbd y hy.1 hy.2
    have hs1 : |σ y + 1| < 2 * ρ := by
      calc |σ y + 1| = |(σ y - y 0) + (y 0 - -1)| := by ring_nf
        _ ≤ |σ y - y 0| + |y 0 - -1| := abs_add_le _ _
        _ < 2 * ρ := by linarith
    have ht2 : |τ y| < 2 * ρ := by linarith
    obtain ⟨-, hγ⟩ := harcs.endA₁ (σ y) (by linarith)
    have hna : ‖(σ y + 1) • a₁‖ < ε₁ := by
      rw [norm_smul, Real.norm_eq_abs]
      have := mul_le_mul_of_nonneg_right hs1.le (norm_nonneg a₁)
      have h3 : 2 * ρ * 1 ≤ 2 * ρ * (‖a₁‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [norm_nonneg a₁]) (by linarith)
      linarith
    have hnt : |τ y| < ε₁ := by
      have h3 : 2 * ρ * 1 ≤ 2 * ρ * (‖a₁‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [norm_nonneg a₁]) (by linarith)
      linarith
    have hP := hb₁ (y := ((σ y + 1) • a₁, τ y)) (by
      rw [Prod.dist_eq, dist_zero_right, Real.dist_eq, sub_zero]
      exact max_lt hna hnt)
    have e1 : 1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2) = σ y + 1 := by rw [hσy]; ring
    rw [e1, ← hτy]
    exact ⟨hP.1, by rw [hγ]; exact hP.2⟩
  have hcor₂ : ∀ y ∈ Sg, dist y ![1, 0] < ρ →
      (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₂ + whitneyAngle y • b₂ ∈ V₂ ∧
      X.flow (τ y) (γA (σ y)) =
        φ₂ ((1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₂ + whitneyAngle y • b₂) := by
    intro y hy hd
    obtain ⟨hd0, hd1⟩ := hdist y 1 hd
    have hy0 : 1 - ρ₀ < y 0 := by have := (abs_lt.1 hd0).1; linarith
    obtain ⟨hσy, hτy⟩ := hcornR y hy.1 hy.2 hy0
    obtain ⟨hbd1, hbd2⟩ := hbd y hy.1 hy.2
    have hs1 : |σ y - 1| < 2 * ρ := by
      calc |σ y - 1| = |(σ y - y 0) + (y 0 - 1)| := by ring_nf
        _ ≤ |σ y - y 0| + |y 0 - 1| := abs_add_le _ _
        _ < 2 * ρ := by linarith
    have hs1' : |1 - σ y| < 2 * ρ := by rw [abs_sub_comm]; exact hs1
    have ht2 : |τ y| < 2 * ρ := by linarith
    obtain ⟨-, hγ⟩ := harcs.endA₂ (σ y) (by linarith)
    have hna : ‖(1 - σ y) • a₂‖ < ε₂ := by
      rw [norm_smul, Real.norm_eq_abs]
      have := mul_le_mul_of_nonneg_right hs1'.le (norm_nonneg a₂)
      have h3 : 2 * ρ * 1 ≤ 2 * ρ * (‖a₂‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [norm_nonneg a₂]) (by linarith)
      linarith
    have hnt : |τ y| < ε₂ := by
      have h3 : 2 * ρ * 1 ≤ 2 * ρ * (‖a₂‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [norm_nonneg a₂]) (by linarith)
      linarith
    have hP := hb₂ (y := ((1 - σ y) • a₂, τ y)) (by
      rw [Prod.dist_eq, dist_zero_right, Real.dist_eq, sub_zero]
      exact max_lt hna hnt)
    have e1 : 1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2) = 1 - σ y := by rw [hσy]
    rw [e1, ← hτy]
    exact ⟨hP.1, by rw [hγ]; exact hP.2⟩
  obtain ⟨rm, hrm, hmid⟩ := diameterStrip_middle hf D hp hq hv hc₁ hc₂ harcs.smoothA harcs.memA X
    htr hSgo hψsm (fun y hy => hτ0 y hy.1 hy.2) (fun y hy => hbd y hy.1 hy.2) hτd hder
    (half_pos hρpos)
  obtain ⟨r, hr, hrr₀, hrη, hrm', hrρ⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ r ≤ η / 2 ∧ r ≤ rm ∧
      r ≤ ρ / 2 :=
    ⟨min (min r₀ (η / 2)) (min rm (ρ / 2)),
      lt_min (lt_min hr₀ (by linarith)) (lt_min hrm (by linarith)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  set N : Set (Fin 2 → ℝ) := {y | |y 0| < 1 + r ∧ |y 1| < r} with hNdef
  have hNo : IsOpen N :=
    (isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (continuous_apply 1)) continuous_const)
  have hNSg : N ⊆ Sg := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hNII : N ⊆ Sg ∩ {y | σ y ∈ Ioo (-1 - η) (1 + η) ∧ τ y ∈ Ioo (-η) η} := by
    intro y hy
    obtain ⟨hb1, hb2⟩ := hbd y (hNSg hy).1 (hNSg hy).2
    have h1 := abs_lt.1 hy.1
    have h2 := hy.2
    have h3 := abs_le.1 hb1
    have h4 := abs_le.1 hb2
    refine ⟨hNSg hy, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  have hflow0 : ∀ x : M, X.flow 0 x = x := fun x =>
    DifferentialGeometry.Analysis.ODE.curveAt_zero _ _ x
  have hx₁ : X.flow (τ ![-1, 0]) (γA (σ ![-1, 0])) = x₁ := by
    have h1 : σ ![-1, 0] = -1 := hσline (-1) (by rw [abs_neg, abs_one]; linarith)
    have h2 : τ ![-1, 0] = 0 :=
      (hτ0 ![-1, 0] (by simp [hr₀]) (by simpa using hr₀)).2 (by simp)
    rw [h1, h2, hflow0, (harcs.endA₁ (-1) (by simpa using hδ)).2]
    simp [hφ₁.center]
  have hx₂ : X.flow (τ ![1, 0]) (γA (σ ![1, 0])) = x₂ := by
    have h1 : σ ![1, 0] = 1 := hσline 1 (by rw [abs_one]; linarith)
    have h2 : τ ![1, 0] = 0 :=
      (hτ0 ![1, 0] (by simp [hr₀]) (by simpa using hr₀)).2 (by simp)
    rw [h1, h2, hflow0, (harcs.endA₂ 1 (by simpa using hδ)).2]
    simp [hφ₂.center]
  set P : Set (Fin 2 → ℝ) := {y | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} with hPdef
  have hPo : IsOpen P := isOpen_lt continuous_const (by fun_prop)
  have hposP : ∀ z : Fin 2 → ℝ, z 0 ≠ 0 → z ∈ P := by
    intro z hz
    have hz2 : 0 < z 0 ^ 2 := by positivity
    have h1 : |z 1| < Real.sqrt (z 0 ^ 2 + z 1 ^ 2) :=
      (Real.lt_sqrt (abs_nonneg _)).2 (by rw [sq_abs]; linarith)
    change 0 < Real.sqrt (z 0 ^ 2 + z 1 ^ 2) + z 1
    linarith [neg_abs_le (z 1)]
  have hθdiff : ∀ z ∈ P, DifferentiableAt ℝ whitneyAngle z := fun z hz =>
    (hθs.contDiffAt (hPo.mem_nhds hz)).differentiableAt (by simp)
  have hsdiff : ∀ z : Fin 2 → ℝ, z 0 ≠ 0 →
      DifferentiableAt ℝ (fun y : Fin 2 → ℝ => Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) z := by
    intro z hz
    have hz2 : 0 < z 0 ^ 2 := by positivity
    exact DifferentiableAt.sqrt (by fun_prop) (by positivity)
  have hcollar : D.IsWhitneyCollar c hp hq ε x₁ x₂ N (fun y => X.flow (τ y) (γA (σ y))) := by
    refine isWhitneyCollar_of_local D hp hq hNo (hII.2.mono hNII) hx₁ hx₂ ?_
    intro y hy
    by_cases h1 : dist y ![-1, 0] < ρ
    · refine ⟨N ∩ Metric.ball ![-1, 0] ρ, inter_subset_left, hNo.inter Metric.isOpen_ball,
        ⟨hy, h1⟩, ?_⟩
      have hz : ∀ z ∈ N ∩ Metric.ball ![-1, 0] ρ, z 0 < 0 ∧ z ∈ P ∧ z ∈ Sg ∧
          dist z ![-1, 0] < ρ ∧ z 0 < -1 + ρ₀ := by
        intro z hz
        obtain ⟨hd0, hd1⟩ := hdist z (-1) hz.2
        have := (abs_lt.1 hd0).2
        have hz0 : z 0 < 0 := by linarith
        exact ⟨hz0, hposP z hz0.ne, hNSg hz.1, hz.2, by linarith⟩
      refine isWhitneyCollar_of_cornerFormula D hp hq hkp hkq hφ₁ harcs.dirA.1 harcs.dirA.2.2.1
        harcs.dirB.1 harcs.dirB.2.2.1 (hNo.inter Metric.isOpen_ball) ?_
        (α := fun y => Real.pi - whitneyAngle y) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx₁ hx₂
      · intro z hz' h0
        have := (hz z hz').1
        rw [h0] at this
        simp at this
      · exact contDiffOn_const.sub (hθs.mono fun z hz' => (hz z hz').2.1)
      · intro z hz'
        obtain ⟨-, -, hzS, -, hz0⟩ := hz z hz'
        rw [← (hcornL z hzS.1 hzS.2 hz0).2]
        exact hτ0 z hzS.1 hzS.2
      · intro z hz' _
        obtain ⟨hz0, hzP, -, -, -⟩ := hz z hz'
        rw [fderiv_const_sub, neg_apply, (hθd z hzP).2.2, neg_ne_zero]
        have : 0 < z 0 ^ 2 := by have := hz0.ne; positivity
        have h2 : (0 : ℝ) < z 0 ^ 2 + z 1 ^ 2 := by linarith [sq_nonneg (z 1)]
        exact div_ne_zero hz0.ne h2.ne'
      · intro z hz' z' hz'' heq
        have h0 := congrFun heq 0
        have h1 := congrFun heq 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        apply hθinj (hz z hz').2.1 (hz z' hz'').2.1
        simp only
        rw [show whitneyAngle z = whitneyAngle z' by linarith, h1]
      · intro z hz'
        obtain ⟨hz0, hzP, -, -, -⟩ := hz z hz'
        have hd1 : DifferentiableAt ℝ (fun y => Real.pi - whitneyAngle y) z :=
          (differentiableAt_const _).sub (hθdiff z hzP)
        rw [injective_iff_map_eq_zero]
        intro v hv
        rw [hpi _ _ z hd1 (hsdiff z hz0.ne)] at hv
        have h0 := congrFun hv 0
        have h1 := congrFun hv 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
        rw [fderiv_const_sub, neg_apply, neg_eq_zero] at h0
        apply (injective_iff_map_eq_zero _).1 (hθd z hzP).1 v
        rw [hpi _ _ z (hθdiff z hzP) (hsdiff z hz0.ne)]
        ext i
        fin_cases i <;> simp [h0, h1]
      · intro z hz'
        exact hV₁U (hcor₁ z (hz z hz').2.2.1 (hz z hz').2.2.2.1).1
      · intro z hz'
        exact (hcor₁ z (hz z hz').2.2.1 (hz z hz').2.2.2.1).2
    by_cases h2 : dist y ![1, 0] < ρ
    · refine ⟨N ∩ Metric.ball ![1, 0] ρ, inter_subset_left, hNo.inter Metric.isOpen_ball,
        ⟨hy, h2⟩, ?_⟩
      have hz : ∀ z ∈ N ∩ Metric.ball ![1, 0] ρ, 0 < z 0 ∧ z ∈ P ∧ z ∈ Sg ∧
          dist z ![1, 0] < ρ ∧ 1 - ρ₀ < z 0 := by
        intro z hz
        obtain ⟨hd0, hd1⟩ := hdist z 1 hz.2
        have := (abs_lt.1 hd0).1
        have hz0 : 0 < z 0 := by linarith
        exact ⟨hz0, hposP z hz0.ne', hNSg hz.1, hz.2, by linarith⟩
      refine isWhitneyCollar_of_cornerFormula D hp hq hkp hkq hφ₂ harcs.dirA.2.1
        harcs.dirA.2.2.2 harcs.dirB.2.1 harcs.dirB.2.2.2 (hNo.inter Metric.isOpen_ball) ?_
        (α := whitneyAngle) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx₁ hx₂
      · intro z hz' h0
        have := (hz z hz').1
        rw [h0] at this
        simp at this
      · exact hθs.mono fun z hz' => (hz z hz').2.1
      · intro z hz'
        obtain ⟨-, -, hzS, -, hz0⟩ := hz z hz'
        rw [← (hcornR z hzS.1 hzS.2 hz0).2]
        exact hτ0 z hzS.1 hzS.2
      · intro z hz' _
        obtain ⟨hz0, hzP, -, -, -⟩ := hz z hz'
        rw [(hθd z hzP).2.2]
        have : 0 < z 0 ^ 2 := by positivity
        exact div_ne_zero hz0.ne' (by positivity)
      · exact hθinj.mono fun z hz' => (hz z hz').2.1
      · intro z hz'
        exact (hθd z (hz z hz').2.1).1
      · intro z hz'
        exact hV₂U (hcor₂ z (hz z hz').2.2.1 (hz z hz').2.2.2.1).1
      · intro z hz'
        exact (hcor₂ z (hz z hz').2.2.1 (hz z hz').2.2.2.1).2
    · have hfar : ∀ z ∈ N, ¬ dist z ![-1, 0] < ρ → ¬ dist z ![1, 0] < ρ → |z 0| ≤ 1 - ρ := by
        intro z hz hn1 hn2
        have hz1 : |z 1| < ρ := by linarith [hz.2]
        have hc1 : ρ ≤ |z 0 - -1| := by
          by_contra hc
          apply hn1
          rw [dist_pi_lt_iff hρpos]
          intro b
          fin_cases b
          · simpa [Real.dist_eq] using (not_le.1 hc)
          · simpa [Real.dist_eq] using hz1
        have hc2 : ρ ≤ |z 0 - 1| := by
          by_contra hc
          apply hn2
          rw [dist_pi_lt_iff hρpos]
          intro b
          fin_cases b
          · simpa [Real.dist_eq] using (not_le.1 hc)
          · simpa [Real.dist_eq] using hz1
        have hz0 := abs_lt.1 hz.1
        rw [abs_le]
        rcases le_abs'.1 hc1 with h | h <;> rcases le_abs'.1 hc2 with h' | h' <;>
          constructor <;> linarith
      have hyf := hfar y hy h1 h2
      refine ⟨N ∩ {z | |z 0| < 1 - ρ / 2}, inter_subset_left,
        hNo.inter (isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const),
        ⟨hy, by change |y 0| < 1 - ρ / 2; linarith⟩, ?_⟩
      have hM : ∀ z ∈ N ∩ {z | |z 0| < 1 - ρ / 2}, _ := fun z hz =>
        hmid z (hNSg hz.1) (le_of_lt hz.2) (lt_of_lt_of_le hz.1.2 hrm')
      exact
        { isOpen_N := hNo.inter (isOpen_lt (continuous_abs.comp (continuous_apply 0))
            continuous_const)
          smooth := hψsm.mono fun z hz => hNSg hz.1
          immersion := fun z hz => hII.1 z (hNII hz.1)
          inj := hII.2.mono fun z hz => hNII hz.1
          level := by
            intro z hz
            rw [LevelField.comp_flow hf X]
            obtain ⟨hb1, -⟩ := hbd z (hNSg hz.1).1 (hNSg hz.1).2
            have h3 := abs_le.1 hb1
            have h4 := abs_lt.1 (show |z 0| < 1 - ρ / 2 from hz.2)
            have h5 := hz.1.2
            have hσI : σ z ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
            exact hlevS (harcs.memA (σ z) hσI).1
          memA := fun z hz => (hM z hz).1
          memB := fun z hz => ⟨fun h => absurd h (hM z hz).2.1, fun h => absurd h (hM z hz).2.2.1⟩
          transA := fun z hz => (hM z hz).2.2.2
          transB := fun z hz h => absurd h (hM z hz).2.2.1
          corner₁ := hx₁
          corner₂ := hx₂ }
  refine ⟨ρ, r / 2, hρpos, half_pos hr, N, fun y => X.flow (τ y) (γA (σ y)), ?_, hcollar, ?_, ?_,
    ?_⟩
  · rintro y ⟨⟨hy1, hy2⟩, hy3⟩
    have hy0 : y 0 ^ 2 ≤ 1 := by linarith [sq_nonneg (y 1)]
    have hy0' : |y 0| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 hy0
    refine ⟨by linarith, ?_⟩
    rw [abs_of_nonneg hy2]
    linarith
  · exact fun y hy hd => (hcor₁ y (hNSg hy) hd).2
  · exact fun y hy hd => (hcor₂ y (hNSg hy) hd).2
  · intro O hO κ hκ hγO
    obtain ⟨ηO, hηO, hflowO⟩ :=
      LevelField.exists_flow_mem X harcs.smoothA.continuous isCompact_Icc hO hγO
    refine ⟨ηO / 2, half_pos hηO, fun y hy hy1 hy0 => ?_⟩
    obtain ⟨hb1, hb2⟩ := hbd y (hNSg hy).1 (hNSg hy).2
    have h0 := abs_le.1 hy0
    exact hflowO (σ y) (y 0) ⟨by linarith, by linarith⟩ (by linarith) (τ y) (by linarith)


end GradientLikeStrip

end DifferentialGeometry.Topology
end

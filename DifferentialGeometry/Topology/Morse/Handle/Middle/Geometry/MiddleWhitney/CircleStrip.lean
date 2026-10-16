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

theorem circleStrip_middle (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {p q : M} (hp : p ∈ crit) (hq : q ∈ crit) {ε c : ℝ} (hv : D.sardValid ε p hq hp)
    (hc₁ : f p + ε < c) (hc₂ : c < f q - ε) {γB : ℝ → M} (hγB : ContMDiff 𝓘(ℝ, ℝ) I ∞ γB)
    (hmemB : ∀ t ∈ Icc (0 : ℝ) Real.pi, γB t ∈ D.rightSphere p hp ε c ∧
      (γB t ∈ D.leftSphere q hq ε c ↔ t = 0 ∨ t = Real.pi))
    (X' : LevelField I f)
    (htr : ∀ t ∈ Icc (0 : ℝ) Real.pi,
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε) (γB t)
        (X'.Y (γB t)) ≠ 0)
    (hψ : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞
      (fun y => X'.flow (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) (γB (whitneyAngle y)))
      {y | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1})
    (hder : ∀ y : Fin 2 → ℝ, 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 →
      Real.sqrt (y 0 ^ 2 + y 1 ^ 2) = 1 → ∀ v : Fin 2 → ℝ,
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) I
          (fun y' => X'.flow (1 - Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)) (γB (whitneyAngle y'))) y v =
        fderiv ℝ whitneyAngle y v •
            (mfderiv 𝓘(ℝ, ℝ) I γB (whitneyAngle y) 1 : TangentSpace I (γB (whitneyAngle y))) +
          fderiv ℝ (fun y' : Fin 2 → ℝ => 1 - Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)) y v •
            X'.Y (γB (whitneyAngle y)))
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ r > 0, ∀ y : Fin 2 → ℝ, 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 →
      |1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)| < r → κ ≤ whitneyAngle y →
      whitneyAngle y ≤ Real.pi - κ →
      (X'.flow (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) (γB (whitneyAngle y)) ∈
          D.rightSphere p hp ε c ↔ y 0 ^ 2 + y 1 ^ 2 = 1) ∧
      X'.flow (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) (γB (whitneyAngle y)) ∉
        D.leftSphere q hq ε c ∧ y 1 ≠ 0 ∧
      (y 0 ^ 2 + y 1 ^ 2 = 1 → fderiv ℝ (fun y' => D.rightCoord p hp ε
        (X'.flow (1 - Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)) (γB (whitneyAngle y')))) y y ≠ 0) := by
  obtain ⟨hε, -, -, hrmp, hrmq, -, hUv⟩ := hv
  have hq0 : f q ∈ Ioo a b :=
    D.inStrip q hq ⟨0, (D.chart q hq).zero_mem_ball, (D.chart q hq).hχ0⟩
  have hp0 : f p ∈ Ioo a b :=
    D.inStrip p hp ⟨0, (D.chart p hp).zero_mem_ball, (D.chart p hp).hχ0⟩
  have hrmRp : D.rm p hp ≤ (D.chart p hp).R := (D.hrm p hp).2
  have hrmRq : D.rm q hq ≤ (D.chart q hq).R := (D.hrm q hq).2
  have hrm0p := D.rm_pos p hp
  have hrm0q := D.rm_pos q hq
  have hRp : 2 * ε ≤ (D.chart p hp).R ^ 2 := by nlinarith
  have hRq : 2 * ε ≤ (D.chart q hq).R ^ 2 := by nlinarith
  have hU : ∀ y, f y ∈ Icc (f p + ε) c → ∀ x hx, y ∉ D.smallBall x hx := fun y hy =>
    hUv y ⟨hy.1, hy.2.trans hc₂.le⟩
  have hcb : c ≤ b := by linarith [hq0.2]
  have hlevel : ∀ z ∈ D.rightSphere p hp ε c, f z = c := fun z hz =>
    D.rightSphere_subset_level hf p hp hRp ⟨by linarith [hp0.1], hcb⟩
      (by rw [uIcc_of_le (by linarith)]; exact hU) hz
  obtain ⟨O, hOo, hSO, hGO, -⟩ :=
    D.rightCoord_submersion hf hp hε (by linarith) hc₁.le hcb hU
  have hmemR : ∀ z, f z = c → (z ∈ D.rightSphere p hp ε c ↔ D.rightCoord p hp ε z = 0 ∧
      D.flow (c - (f p + ε)) z ∈ (D.chart p hp).χ '' {w | morseNorm n w < D.rm p hp}) :=
    fun z hz => D.mem_rightSphere_iff_coord hf hp hε (by linarith) hc₁.le hcb hU hz
  have hJsub : ∀ t ∈ Icc κ (Real.pi - κ), t ∈ Icc (0 : ℝ) Real.pi := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hSRγ : ∀ t ∈ Icc κ (Real.pi - κ), γB t ∈ D.rightSphere p hp ε c := fun t ht =>
    (hmemB t (hJsub t ht)).1
  obtain ⟨η₁, hη₁, hK5⟩ := exists_flowStrip_zero_iff X' hγB.continuous hOo
    (fun t ht => hSO (hSRγ t ht)) hGO
    (fun t ht => ((hmemR _ (hlevel _ (hSRγ t ht))).1 (hSRγ t ht)).1)
    (fun t ht => htr t (hJsub t ht))
  obtain ⟨η₂, hη₂, hK8W⟩ := X'.exists_flow_mem hγB.continuous (isCompact_Icc (a := κ)
    (b := Real.pi - κ)) ((D.isOpen_modelBall p hp).preimage (D.continuous_flow _))
    (fun t ht => ((hmemR _ (hlevel _ (hSRγ t ht))).1 (hSRγ t ht)).2)
  obtain ⟨η₃, hη₃, hK8L⟩ := X'.exists_flow_mem hγB.continuous (isCompact_Icc (a := κ)
    (b := Real.pi - κ)) (D.isCompact_leftSphere q hq hRq c).isClosed.isOpen_compl
    (fun t ht => by
      intro hmem
      rcases (hmemB t (hJsub t ht)).2.1 hmem with h | h
      · linarith [ht.1]
      · linarith [ht.2])
  refine ⟨min (min η₁ η₂) (min η₃ (1 / 2)), by positivity, ?_⟩
  intro y hy hr hθ1 hθ2
  have hΩo : IsOpen {y : Fin 2 → ℝ | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} :=
    isOpen_lt continuous_const (by fun_prop)
  obtain ⟨-, -, -, hpol, -, hθd⟩ := whitneyAngle_spec
  set s := Real.sqrt (y 0 ^ 2 + y 1 ^ 2) with hs_def
  set θ := whitneyAngle y with hθ_def
  have hθJ : θ ∈ Icc κ (Real.pi - κ) := ⟨hθ1, hθ2⟩
  have hr1 : |1 - s| < η₁ := hr.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hr2 : |1 - s| < η₂ := hr.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hr3 : |1 - s| < η₃ := hr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr4 : |1 - s| < 1 / 2 := hr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hK5y := hK5 θ hθJ (1 - s) ⟨(abs_lt.1 hr1).1, (abs_lt.1 hr1).2⟩
  have hflev : f (X'.flow (1 - s) (γB θ)) = c :=
    (X'.comp_flow hf _ _).trans (hlevel _ (hSRγ θ hθJ))
  have hs1 : s = 1 ↔ y 0 ^ 2 + y 1 ^ 2 = 1 := Real.sqrt_eq_one
  have hθ0 : θ ∈ Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  refine ⟨?_, hK8L θ θ hθJ (by simpa using hη₃) _ hr3, ?_, ?_⟩
  · rw [hmemR _ hflev, ← hs1]
    constructor
    · rintro ⟨h0, -⟩
      have := hK5y.2.1 h0
      linarith
    · intro h
      exact ⟨hK5y.2.2 (by linarith), hK8W θ θ hθJ (by simpa using hη₂) _ hr2⟩
  · have hspos : 0 < s := by
      have := (abs_lt.1 hr4).2
      linarith
    rw [(hpol y hy).2.2]
    exact (mul_pos hspos (Real.sin_pos_of_pos_of_lt_pi hθ0.1 hθ0.2)).ne'
  · intro h1
    have hs1' : s = 1 := hs1.2 h1
    let ψ' : (Fin 2 → ℝ) → M := fun y' =>
      X'.flow (1 - Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)) (γB (whitneyAngle y'))
    have hψy : ψ' y = γB θ := by
      change X'.flow (1 - s) (γB θ) = γB θ
      rw [hs1', sub_self]
      exact DifferentialGeometry.Analysis.ODE.curveAt_zero _ _ _
    have hψd : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℝ) I ψ' y :=
      (hψ.contMDiffAt (hΩo.mem_nhds hy)).mdifferentiableAt (by simp)
    have hGd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k))
        (D.rightCoord p hp ε) (γB θ) :=
      (hGO.contMDiffAt (hOo.mem_nhds (hSO (hSRγ θ hθJ)))).mdifferentiableAt (by simp)
    have hGd' : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k))
        (D.rightCoord p hp ε) (ψ' y) := hψy ▸ hGd
    have hτd : fderiv ℝ (fun y' : Fin 2 → ℝ => 1 - Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)) y y = -1 := by
      have hfun : (fun y' : Fin 2 → ℝ => 1 - Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)) =
          fun y' => 1 - Real.sqrt (y' 0 * y' 0 + y' 1 * y' 1) := by
        funext y'
        ring_nf
      have ha := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 0 y
      have hb := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 1 y
      have hsq : HasFDerivAt (fun y' : Fin 2 → ℝ => y' 0 * y' 0 + y' 1 * y' 1) _ y :=
        (ha.mul ha).add (hb.mul hb)
      have h1' : y 0 * y 0 + y 1 * y 1 = 1 := by rw [← h1]; ring
      have hne : y 0 * y 0 + y 1 * y 1 ≠ 0 := by rw [h1']; norm_num
      have hd := ((hsq.sqrt hne).const_sub 1).fderiv
      rw [hfun, hd]
      simp only [neg_apply, smul_apply,
        add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, h1',
        Real.sqrt_one]
      nlinarith [h1']
    have hchain : fderiv ℝ (fun y' => D.rightCoord p hp ε (ψ' y')) y y =
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε) (ψ' y)
          (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I ψ' y y) := by
      have hc := mfderiv_comp y hGd' hψd
      rw [mfderiv_eq_fderiv] at hc
      exact DFunLike.congr_fun hc y
    change fderiv ℝ (fun y' => D.rightCoord p hp ε (ψ' y')) y y ≠ 0
    rw [hchain, hder y hy hs1' y, (hθd y hy).2.1, hτd, zero_smul, zero_add, neg_one_smul]
    intro h0
    apply htr θ (hJsub θ hθJ)
    have key := (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε)
      (ψ' y)).map_neg (X'.Y (γB θ))
    erw [key, neg_eq_zero] at h0
    rw [hψy] at h0
    exact h0


theorem exists_circleStrip (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {p q : M} (hp : p ∈ crit) (hq : q ∈ crit) {ℓ : ℕ} (hkp : (D.chart p hp).k = ℓ)
    (hkq : (D.chart q hq).k = ℓ + 1) (h6 : 6 ≤ n) (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n)
    {ε c : ℝ} (hv : D.sardValid ε p hq hp) (hc₁ : f p + ε < c) (hc₂ : c < f q - ε)
    {x₁ x₂ : M} {U₁ U₂ : Set (Fin (n - 1) → ℝ)}
    {φ₁ φ₂ : (Fin (n - 1) → ℝ) → M} (hφ₁ : D.IsCornerChart c hp hq ε ℓ x₁ U₁ φ₁)
    (hφ₂ : D.IsCornerChart c hp hq ε ℓ x₂ U₂ φ₂) {γA γB : ℝ → M} {a₁ a₂ b₁ b₂ : Fin (n - 1) → ℝ}
    {δ : ℝ} (harcs : D.IsWhitneyArcs c hp hq ε ℓ φ₁ φ₂ U₁ U₂ γA γB a₁ a₂ b₁ b₂ δ)
    (X' : LevelField I f) {V₁ V₂ : Set (Fin (n - 1) → ℝ)} (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (h0V₁ : (0 : Fin (n - 1) → ℝ) ∈ V₁) (h0V₂ : (0 : Fin (n - 1) → ℝ) ∈ V₂) (hV₁U : V₁ ⊆ U₁)
    (hV₂U : V₂ ⊆ U₂)
    (hX₁ : ∀ z ∈ V₁, X'.Y (φ₁ z) = mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I φ₁ z a₁)
    (hX₂ : ∀ z ∈ V₂, X'.Y (φ₂ z) = mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I φ₂ z a₂)
    (htr : ∀ t ∈ Icc (0 : ℝ) Real.pi,
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε) (γB t)
        (X'.Y (γB t)) ≠ 0) :
    ∃ ρ r₂ : ℝ, 0 < ρ ∧ 0 < r₂ ∧ r₂ ≤ 1 ∧ ∃ (N : Set (Fin 2 → ℝ)) (ψ : (Fin 2 → ℝ) → M),
      {y | y ∈ whitneyHalf ∧ (1 - r₂) ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2} ⊆ N ∧
      D.IsWhitneyCollar c hp hq ε x₁ x₂ N ψ ∧
      (∀ y ∈ N, dist y ![-1, 0] < ρ →
        ψ y = φ₁ ((1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₁ + (Real.pi - whitneyAngle y) • b₁)) ∧
      (∀ y ∈ N, dist y ![1, 0] < ρ →
        ψ y = φ₂ ((1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₂ + whitneyAngle y • b₂)) ∧
      ∀ O : Set M, IsOpen O → ∀ κ : ℝ, 0 < κ → (∀ t ∈ Icc κ (Real.pi - κ), γB t ∈ O) →
        ∃ r' > 0, ∀ y ∈ N, |1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)| < r' → 2 * κ ≤ whitneyAngle y →
          whitneyAngle y ≤ Real.pi - 2 * κ → ψ y ∈ O := by
  have _ := h6
  have _ := hℓ
  have _ := hℓn
  classical
  obtain ⟨hθsm, hθrefl, hθpos, hθpolar, hθinj, hθd⟩ := whitneyAngle_spec
  have hδ := harcs.hδ
  have hΩo : IsOpen {y : Fin 2 → ℝ | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} :=
    isOpen_lt continuous_const (by fun_prop)
  have hΩne : ∀ y : Fin 2 → ℝ, 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 →
      y 0 ^ 2 + y 1 ^ 2 ≠ 0 := by
    intro y hy h
    have h1 : y 1 = 0 := by
      have h2 : y 1 ^ 2 = 0 :=
        le_antisymm (by linarith only [h, sq_nonneg (y 0)]) (sq_nonneg _)
      exact (pow_eq_zero_iff two_ne_zero).1 h2
    rw [h, Real.sqrt_zero, h1] at hy
    simp at hy
  have hθcont : ContinuousOn whitneyAngle
      {y : Fin 2 → ℝ | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} := hθsm.continuousOn
  have hθdiff : ∀ y : Fin 2 → ℝ, 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 →
      DifferentiableAt ℝ whitneyAngle y := fun y hy =>
    (hθsm.contDiffAt (hΩo.mem_nhds hy)).differentiableAt (by simp)
  have hRdiff : ∀ y : Fin 2 → ℝ, 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 →
      DifferentiableAt ℝ (fun y : Fin 2 → ℝ => Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) y := fun y hy =>
    (by fun_prop : DifferentiableAt ℝ (fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2) y).sqrt
      (hΩne y hy)
  have hRsm : ContDiffOn ℝ ∞ (fun y : Fin 2 → ℝ => Real.sqrt (y 0 ^ 2 + y 1 ^ 2))
      {y : Fin 2 → ℝ | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} := fun y hy =>
    ((by fun_prop : ContDiffAt ℝ ∞ (fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2) y).sqrt
      (hΩne y hy)).contDiffWithinAt
  have hvec : ∀ (g h : (Fin 2 → ℝ) → ℝ) (y : Fin 2 → ℝ), DifferentiableAt ℝ g y →
      DifferentiableAt ℝ h y → ∀ v : Fin 2 → ℝ,
      fderiv ℝ (fun x => ![g x, h x]) y v = ![fderiv ℝ g y v, fderiv ℝ h y v] := by
    intro g h y hg hh v
    have hd : DifferentiableAt ℝ (fun x => ![g x, h x]) y := by
      rw [differentiableAt_pi]
      intro i
      fin_cases i
      · simpa using hg
      · simpa using hh
    have key : ∀ i, fderiv ℝ (fun x => ![g x, h x]) y v i =
        fderiv ℝ (fun x => ![g x, h x] i) y v := by
      intro i
      rw [((hasFDerivAt_pi'.1 hd.hasFDerivAt) i).fderiv]
      rfl
    ext i
    rw [key i]
    fin_cases i <;> simp
  have hcoordN_smul : ∀ (s : ℝ) (v : Fin (n - 1) → ℝ) (j : ℕ),
      coordN (s • v) j = s * coordN v j := by
    intro s v j
    unfold coordN
    split_ifs <;> simp
  have hpstrip : f p ∈ Ioo a b := D.inStrip p hp (D.chart p hp).p_mem_image_ball
  have hqstrip : f q ∈ Ioo a b := D.inStrip q hq (D.chart q hq).p_mem_image_ball
  have hv' := hv
  obtain ⟨hε, -, -, hrmp, -, -, hunit⟩ := hv'
  have hU' : ∀ y, f y ∈ Icc (f p + ε) c → ∀ x hx, y ∉ D.smallBall x hx :=
    fun y hy x hx => hunit y ⟨hy.1, by linarith only [hy.2, hc₂]⟩ x hx
  have hεR : 2 * ε ≤ (D.chart p hp).R ^ 2 := by
    have h2 : D.rm p hp ^ 2 ≤ (D.chart p hp).R ^ 2 :=
      pow_le_pow_left₀ (D.rm_pos p hp).le (D.hrm p hp).2 2
    linarith only [hrmp, h2, hε]
  have hSRlev : D.rightSphere p hp ε c ⊆ f ⁻¹' {c} := by
    refine D.rightSphere_subset_level hf p hp hεR
      ⟨by linarith only [hpstrip.1, hc₁, hε], by linarith only [hqstrip.2, hc₂, hε]⟩ ?_
    intro y hy
    rw [uIcc_of_le (by linarith only [hc₁])] at hy
    exact hunit y ⟨hy.1, by linarith only [hy.2, hc₂]⟩
  have hSR : ∀ s ∈ Ioo (-δ) (Real.pi + δ), γB s ∈ D.rightSphere p hp ε c := by
    intro s hs
    by_cases h0 : s < 0
    · obtain ⟨hmem, heq⟩ := harcs.endB₂ s (by rw [abs_lt]; constructor <;> linarith only [hs.1, h0, hδ])
      rw [heq, hφ₂.memR _ hmem]
      intro j hj
      rw [hcoordN_smul, harcs.dirB.2.2.2 j hj, mul_zero]
    by_cases hπ : Real.pi < s
    · obtain ⟨hmem, heq⟩ := harcs.endB₁ s (by rw [abs_lt]; constructor <;> linarith only [hs.2, hπ, hδ])
      rw [heq, hφ₁.memR _ hmem]
      intro j hj
      rw [hcoordN_smul, harcs.dirB.2.2.1 j hj, mul_zero]
    exact (harcs.memB s ⟨not_lt.1 h0, not_lt.1 hπ⟩).1
  have hlevB : ∀ s ∈ Ioo (-δ) (Real.pi + δ), f (γB s) = c := fun s hs => hSRlev (hSR s hs)
  obtain ⟨O, hOo, hSRO, hOsm, -⟩ := rightCoord_submersion hf D hp hε (by linarith only [hrmp, hε]) hc₁.le
    (by linarith only [hqstrip.2, hc₂, hε]) hU'
  have hind : ∀ t ∈ Icc (0 : ℝ) Real.pi, LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) I γB t 1 : TangentSpace I (γB t)), X'.Y (γB t)] := by
    intro t ht
    have htI : t ∈ Ioo (-δ) (Real.pi + δ) := ⟨by linarith only [ht.1, hδ], by linarith only [ht.2, hδ]⟩
    have hev : (D.rightCoord p hp ε ∘ γB) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds htI] with s hs
      exact ((mem_rightSphere_iff_coord hf D hp hε (by linarith only [hrmp, hε]) hc₁.le (by linarith only [hqstrip.2, hc₂, hε])
        hU' (hlevB s hs)).1 (hSR s hs)).1
    have hd0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k))
        (D.rightCoord p hp ε ∘ γB) t = 0 := by
      rw [mfderiv_eq_fderiv, hev.fderiv_eq]
      exact fderiv_const_apply _
    have hmdR : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k))
        (D.rightCoord p hp ε) (γB t) :=
      (hOsm.contMDiffAt (hOo.mem_nhds (hSRO (hSR t htI)))).mdifferentiableAt (by simp)
    have hmdγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γB t :=
      (harcs.smoothB t).mdifferentiableAt (by simp)
    rw [mfderiv_comp t hmdR hmdγ] at hd0
    have hG0 : mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε)
        (γB t) (mfderiv 𝓘(ℝ, ℝ) I γB t 1) = 0 := by
      have := congrArg (fun L => L 1) hd0
      simpa using this
    rw [LinearIndependent.pair_iff]
    intro s u hsu
    have h1 := congrArg (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k))
      (D.rightCoord p hp ε) (γB t)) hsu
    rw [map_add, map_smul, map_smul, hG0, smul_zero, zero_add, map_zero] at h1
    have hu : u = 0 := by
      rcases smul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd h (htr t ht)
    refine ⟨?_, hu⟩
    rw [hu, zero_smul, add_zero] at hsu
    rcases smul_eq_zero.1 hsu with h | h
    · exact h
    · exact absurd h (harcs.immB t ht)
  have hτsm : ContDiffOn ℝ ∞ (fun y : Fin 2 → ℝ => 1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2))
      {y : Fin 2 → ℝ | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} := contDiffOn_const.sub hRsm
  have hστ : InjOn (fun y : Fin 2 → ℝ => ![whitneyAngle y, 1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)])
      {y : Fin 2 → ℝ | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} := by
    intro y hy y' hy' hyy
    have h0 : whitneyAngle y = whitneyAngle y' := by simpa using congrFun hyy 0
    have h1 : Real.sqrt (y 0 ^ 2 + y 1 ^ 2) = Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2) := by
      have := congrFun hyy 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
      linarith only [this]
    apply hθinj hy hy'
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1
  have hστd : ∀ y ∈ {y : Fin 2 → ℝ | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1},
      Function.Injective (fderiv ℝ (fun y' : Fin 2 → ℝ =>
        ![whitneyAngle y', 1 - Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)]) y) := by
    intro y hy
    have hd1 : DifferentiableAt ℝ (fun y' : Fin 2 → ℝ => 1 - Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)) y :=
      (hRdiff y hy).const_sub 1
    rw [injective_iff_map_eq_zero]
    intro v hv0
    rw [hvec _ _ y (hθdiff y hy) hd1 v] at hv0
    have e0 : fderiv ℝ whitneyAngle y v = 0 := by simpa using congrFun hv0 0
    have e1 : fderiv ℝ (fun y' : Fin 2 → ℝ => 1 - Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)) y v = 0 := by
      simpa using congrFun hv0 1
    rw [fderiv_const_sub] at e1
    have e1' : fderiv ℝ (fun y' : Fin 2 → ℝ => Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)) y v = 0 := by
      simpa using e1
    apply (hθd y hy).1
    rw [hvec _ _ y (hθdiff y hy) (hRdiff y hy) v, map_zero, e0, e1']
    ext i
    fin_cases i <;> simp
  obtain ⟨hψsm, hψder, η, hη, hψII⟩ := exists_reparamFlowStrip X' harcs.smoothB Real.pi_pos.le
    harcs.injB hind hΩo hθsm hτsm hστ hστd
  have hΩ1 : (![-1, 0] : Fin 2 → ℝ) ∈ {y : Fin 2 → ℝ | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} := by
    simp
  have hΩ2 : (![1, 0] : Fin 2 → ℝ) ∈ {y : Fin 2 → ℝ | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} := by
    simp
  have hval1 : whitneyAngle ![-1, 0] = Real.pi := by
    simp [whitneyAngle, Real.arctan_neg, Real.arctan_one]
    ring
  have hval2 : whitneyAngle ![1, 0] = 0 := by
    simp [whitneyAngle, Real.arctan_one]
    ring
  have hRcont : Continuous (fun y : Fin 2 → ℝ => Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) := by fun_prop
  have hK1 := LevelField.eventually_flow_eq_of_chartDir X' hV₁ (hφ₁.smooth.mono hV₁U) hX₁ h0V₁
  have hK2 := LevelField.eventually_flow_eq_of_chartDir X' hV₂ (hφ₂.smooth.mono hV₂U) hX₂ h0V₂
  have hg1 : Tendsto (fun y : Fin 2 → ℝ => ((Real.pi - whitneyAngle y) • b₁,
      1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2))) (𝓝 ![-1, 0]) (𝓝 ((0 : Fin (n - 1) → ℝ), (0 : ℝ))) := by
    have hc : ContinuousAt (fun y : Fin 2 → ℝ => ((Real.pi - whitneyAngle y) • b₁,
        1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2))) ![-1, 0] :=
      ((continuousAt_const.sub (hθcont.continuousAt (hΩo.mem_nhds hΩ1))).smul
        continuousAt_const).prodMk (continuousAt_const.sub hRcont.continuousAt)
    convert hc.tendsto using 2
    simp [hval1]
  have hg2 : Tendsto (fun y : Fin 2 → ℝ => (whitneyAngle y • b₂,
      1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2))) (𝓝 ![1, 0]) (𝓝 ((0 : Fin (n - 1) → ℝ), (0 : ℝ))) := by
    have hc : ContinuousAt (fun y : Fin 2 → ℝ => (whitneyAngle y • b₂,
        1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2))) ![1, 0] :=
      ((hθcont.continuousAt (hΩo.mem_nhds hΩ2)).smul
        continuousAt_const).prodMk (continuousAt_const.sub hRcont.continuousAt)
    convert hc.tendsto using 2
    simp [hval2]
  have hE1 : ∀ᶠ y in 𝓝 (![-1, 0] : Fin 2 → ℝ),
      (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₁ + (Real.pi - whitneyAngle y) • b₁ ∈ V₁ ∧
      X'.flow (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) (γB (whitneyAngle y)) =
        φ₁ ((1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₁ + (Real.pi - whitneyAngle y) • b₁) := by
    have hθπ : ∀ᶠ y in 𝓝 (![-1, 0] : Fin 2 → ℝ), whitneyAngle y ∈ Metric.ball Real.pi δ := by
      have := (hθcont.continuousAt (hΩo.mem_nhds hΩ1)).eventually_mem
        (Metric.ball_mem_nhds (whitneyAngle ![-1, 0]) hδ)
      rwa [hval1] at this
    filter_upwards [hg1.eventually hK1, hθπ] with y h1 h2
    rw [Metric.mem_ball, Real.dist_eq] at h2
    obtain ⟨-, heq⟩ := harcs.endB₁ (whitneyAngle y) h2
    refine ⟨by rw [add_comm]; exact h1.1, ?_⟩
    rw [heq, h1.2, add_comm]
  have hE2 : ∀ᶠ y in 𝓝 (![1, 0] : Fin 2 → ℝ),
      (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₂ + whitneyAngle y • b₂ ∈ V₂ ∧
      X'.flow (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) (γB (whitneyAngle y)) =
        φ₂ ((1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₂ + whitneyAngle y • b₂) := by
    have hθ0 : ∀ᶠ y in 𝓝 (![1, 0] : Fin 2 → ℝ), whitneyAngle y ∈ Metric.ball 0 δ := by
      have := (hθcont.continuousAt (hΩo.mem_nhds hΩ2)).eventually_mem
        (Metric.ball_mem_nhds (whitneyAngle ![1, 0]) hδ)
      rwa [hval2] at this
    filter_upwards [hg2.eventually hK2, hθ0] with y h1 h2
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h2
    obtain ⟨-, heq⟩ := harcs.endB₂ (whitneyAngle y) h2
    refine ⟨by rw [add_comm]; exact h1.1, ?_⟩
    rw [heq, h1.2, add_comm]
  obtain ⟨ρ₁, hρ₁, hρ₁'⟩ := Metric.eventually_nhds_iff.1 hE1
  obtain ⟨ρ₂, hρ₂, hρ₂'⟩ := Metric.eventually_nhds_iff.1 hE2
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min (min ρ₁ ρ₂) (1 / 2) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; exact lt_min (lt_min hρ₁ hρ₂) (by norm_num)
  have hρ1 : ρ ≤ ρ₁ := by rw [hρdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ ρ₂ := by rw [hρdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hρh : ρ ≤ 1 / 2 := by rw [hρdef]; exact min_le_right _ _
  have hρ4 : 0 < ρ / 4 := by positivity
  obtain ⟨rm, hrm, hmid⟩ := circleStrip_middle hf D hp hq hv hc₁ hc₂ harcs.smoothB harcs.memB X'
    htr hψsm (fun y hy hR v => hψder y hy (by
      show (1 : ℝ) - Real.sqrt (y 0 ^ 2 + y 1 ^ 2) = 0
      rw [hR, sub_self]) v) hρ4
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = min (min η δ) (min rm (ρ / 4)) := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrdef]; exact lt_min (lt_min hη hδ) (lt_min hrm hρ4)
  have hrη : r ≤ η := by rw [hrdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hrδ : r ≤ δ := by rw [hrdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hrm' : r ≤ rm := by rw [hrdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hrκ : r ≤ ρ / 4 := by rw [hrdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N, hNdef⟩ : ∃ N : Set (Fin 2 → ℝ), N =
      ({y : Fin 2 → ℝ | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} ∩
        (fun y : Fin 2 → ℝ => 1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) ⁻¹' Ioo (-r) r) ∩
        whitneyAngle ⁻¹' Ioo (-r) (Real.pi + r) := ⟨_, rfl⟩
  have hNo : IsOpen N := by
    rw [hNdef]
    exact (hθcont.mono inter_subset_left).isOpen_inter_preimage
      ((continuous_const.sub hRcont).continuousOn.isOpen_inter_preimage hΩo isOpen_Ioo) isOpen_Ioo
  have hmemN : ∀ y : Fin 2 → ℝ, y ∈ N ↔ 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 ∧
      |1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)| < r ∧ -r < whitneyAngle y ∧
      whitneyAngle y < Real.pi + r := by
    intro y
    rw [hNdef, abs_lt]
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioo, and_assoc]
  have hNΩ : ∀ y ∈ N, 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 := fun y hy => ((hmemN y).1 hy).1
  have hNII : N ⊆ {y : Fin 2 → ℝ | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} ∩
      {y | whitneyAngle y ∈ Ioo (0 - η) (Real.pi + η) ∧
        (fun y : Fin 2 → ℝ => 1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) y ∈ Ioo (-η) η} := by
    intro y hy
    obtain ⟨h1, h2, h3, h4⟩ := (hmemN y).1 hy
    rw [abs_lt] at h2
    refine ⟨h1, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linarith only [h3, hrη]
    · linarith only [h4, hrη]
    · change -η < 1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)
      linarith only [h2.1, hrη]
    · change 1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2) < η
      linarith only [h2.2, hrη]
  have hlevel : ∀ y ∈ N,
      f (X'.flow (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) (γB (whitneyAngle y))) = c := by
    intro y hy
    obtain ⟨-, -, h3, h4⟩ := (hmemN y).1 hy
    rw [LevelField.comp_flow hf X']
    exact hlevB _ ⟨by linarith only [h3, hrδ], by linarith only [h4, hrδ]⟩
  have hx₁ : (fun y : Fin 2 → ℝ => X'.flow (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2))
      (γB (whitneyAngle y))) ![-1, 0] = x₁ := by
    change X'.flow _ _ = x₁
    rw [(hρ₁' (by simpa using hρ₁)).2]
    simp [hval1, hφ₁.center]
  have hx₂ : (fun y : Fin 2 → ℝ => X'.flow (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2))
      (γB (whitneyAngle y))) ![1, 0] = x₂ := by
    change X'.flow _ _ = x₂
    rw [(hρ₂' (by simpa using hρ₂)).2]
    simp [hval2, hφ₂.center]
  have hbd : ∀ R u : ℝ, |R - 1| < ρ / 4 → |u| ≤ ρ / 4 →
      |R * Real.cos u - 1| < ρ ∧ |R * Real.sin u| < ρ := by
    intro R u hR hu
    rw [abs_lt] at hR
    have hu2 : u ^ 2 ≤ (ρ / 4) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg u) hu 2
    have hc1 := Real.one_sub_sq_div_two_le_cos (x := u)
    have hc2 := Real.cos_le_one u
    have hs := Real.abs_sin_le_abs (x := u)
    have hR0 : 0 < R := by linarith only [hR.1, hρh]
    have hR2 : R ≤ 2 := by linarith only [hR.2, hρh]
    have hRu : R * u ^ 2 ≤ 2 * (ρ / 4) ^ 2 :=
      mul_le_mul hR2 hu2 (sq_nonneg _) (by norm_num)
    have hρsq : (ρ / 4) ^ 2 ≤ ρ / 32 := by
      have h := mul_le_mul_of_nonneg_left hρh hρ.le
      have e : (ρ / 4) ^ 2 = ρ * ρ / 16 := by ring
      rw [e]
      linarith only [h]
    have hl := mul_le_mul_of_nonneg_left hc1 hR0.le
    have hu' := mul_le_mul_of_nonneg_left hc2 hR0.le
    have e3 : R * (1 - u ^ 2 / 2) = R - R * u ^ 2 / 2 := by ring
    rw [mul_one] at hu'
    constructor
    · rw [abs_lt]
      constructor
      · linarith only [hl, e3, hRu, hρsq, hR.1, hρ]
      · linarith only [hu', hR.2, hρ]
    · rw [abs_mul, abs_of_pos hR0]
      have h1 : R * |Real.sin u| ≤ R * (ρ / 4) := mul_le_mul_of_nonneg_left (hs.trans hu) hR0.le
      have h2 : R * (ρ / 4) ≤ 2 * (ρ / 4) := mul_le_mul_of_nonneg_right hR2 hρ4.le
      linarith only [h1, h2, hρ]
  refine ⟨ρ, r / 2, hρ, by positivity, by linarith only [hrκ, hρh], N, fun y => X'.flow (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2))
    (γB (whitneyAngle y)), ?_, ?_, fun y _ hy => (hρ₁' (lt_of_lt_of_le hy hρ1)).2,
    fun y _ hy => (hρ₂' (lt_of_lt_of_le hy hρ2)).2, ?_⟩
  · rintro y ⟨⟨hy1, hy2⟩, hy3⟩
    have hRnn := Real.sqrt_nonneg (y 0 ^ 2 + y 1 ^ 2)
    have hRsq := Real.sq_sqrt (add_nonneg (sq_nonneg (y 0)) (sq_nonneg (y 1)))
    have hRle : Real.sqrt (y 0 ^ 2 + y 1 ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt hy1).trans_eq Real.sqrt_one
    have hr2 : 0 ≤ 1 - r / 2 := by linarith only [hrκ, hρh]
    have hRge : 1 - r / 2 ≤ Real.sqrt (y 0 ^ 2 + y 1 ^ 2) :=
      (Real.sqrt_sq hr2).symm.le.trans (Real.sqrt_le_sqrt hy3)
    have hRpos : 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) := by linarith only [hRge, hrκ, hρh]
    have hΩy : 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 := by linarith only [hRpos, hy2]
    obtain ⟨hθI, -, hy1p⟩ := hθpolar y hΩy
    have hθ0 : 0 ≤ whitneyAngle y := by
      by_contra h'
      have h := not_le.1 h'
      have hs := Real.sin_neg_of_neg_of_neg_pi_lt h (by linarith only [hθI.1, Real.pi_pos])
      have := mul_neg_of_pos_of_neg hRpos hs
      linarith only [this, hy1p, hy2]
    have hθπ : whitneyAngle y ≤ Real.pi := by
      by_contra h'
      have h := not_le.1 h'
      have hs : 0 < Real.sin (whitneyAngle y - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith only [h]) (by linarith only [hθI.2, Real.pi_pos])
      rw [Real.sin_sub_pi] at hs
      have := mul_neg_of_pos_of_neg hRpos (neg_pos.1 hs)
      linarith only [this, hy1p, hy2]
    rw [hmemN]
    refine ⟨hΩy, ?_, by linarith only [hθ0, hr], by linarith only [hθπ, hr]⟩
    rw [abs_lt]
    constructor <;> linarith only [hRle, hRge, hr]
  · refine isWhitneyCollar_of_local D hp hq hNo (hψII.2.mono hNII) hx₁ hx₂ ?_
    intro y hy
    obtain ⟨hΩy, hRy, hθy1, hθy2⟩ := (hmemN y).1 hy
    have hNne : ∀ z ∈ N, z ≠ 0 := by
      intro z hz h0
      have := hNΩ z hz
      rw [h0] at this
      simp at this
    by_cases hc1 : dist y ![-1, 0] < ρ
    · refine ⟨N ∩ Metric.ball ![-1, 0] ρ, inter_subset_left, hNo.inter Metric.isOpen_ball,
        ⟨hy, hc1⟩, ?_⟩
      have hneg : ∀ z ∈ N ∩ Metric.ball ![-1, 0] ρ, z 0 < -1 / 2 := by
        intro z hz
        have h := (dist_le_pi_dist z ![-1, 0] 0).trans_lt hz.2
        rw [Real.dist_eq] at h
        simp only [Matrix.cons_val_zero] at h
        rw [abs_lt] at h
        linarith only [h.2, hρh]
      refine isWhitneyCollar_of_cornerFormula D hp hq hkp hkq hφ₁ harcs.dirA.1 harcs.dirA.2.2.1
        harcs.dirB.1 harcs.dirB.2.2.1 (hNo.inter Metric.isOpen_ball)
        (fun z hz => hNne z hz.1) (α := fun z => Real.pi - whitneyAngle z)
        (contDiffOn_const.sub (hθsm.mono fun z hz => hNΩ z hz.1)) ?_ ?_ ?_ ?_
        (fun z hz => hV₁U (hρ₁' (lt_of_lt_of_le hz.2 hρ1)).1)
        (fun z hz => (hρ₁' (lt_of_lt_of_le hz.2 hρ1)).2) hx₁ hx₂
      · intro z hz
        have hz0 := hneg z hz
        have hzΩ := hNΩ z hz.1
        constructor
        · intro h
          have hθ : whitneyAngle z = Real.pi := by linarith only [h]
          rw [(hθpolar z hzΩ).2.2, hθ, Real.sin_pi, mul_zero]
        · intro h
          have h1 := hθrefl z
          have h2 := hθpos ![-z 0, z 1] (by simp; linarith only [hz0])
          rw [h] at h1 h2
          simp at h2
          linarith only [h1, h2]
      · intro z hz h
        have hz0 := hneg z hz
        have hzΩ := hNΩ z hz.1
        rw [fderiv_const_sub]
        change -(fderiv ℝ whitneyAngle z (Pi.single 1 1)) ≠ 0
        rw [(hθd z hzΩ).2.2, h, neg_ne_zero]
        have hz0' : z 0 ≠ 0 := (show z 0 < 0 by linarith only [hz0]).ne
        rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero]
        exact div_ne_zero hz0' (pow_ne_zero 2 hz0')
      · intro z hz z' hz' hzz
        have h0 : Real.pi - whitneyAngle z = Real.pi - whitneyAngle z' := by
          simpa using congrFun hzz 0
        have h1 : Real.sqrt (z 0 ^ 2 + z 1 ^ 2) = Real.sqrt (z' 0 ^ 2 + z' 1 ^ 2) := by
          have := congrFun hzz 1
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
          linarith only [this]
        apply hθinj (hNΩ z hz.1) (hNΩ z' hz'.1)
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero]
          linarith only [h0]
        · simpa using h1
      · intro z hz
        have hzΩ := hNΩ z hz.1
        have hd0 : DifferentiableAt ℝ (fun y' : Fin 2 → ℝ => Real.pi - whitneyAngle y') z :=
          (hθdiff z hzΩ).const_sub _
        rw [injective_iff_map_eq_zero]
        intro v hv0
        rw [hvec _ _ z hd0 (hRdiff z hzΩ) v] at hv0
        have e0 : fderiv ℝ (fun y' : Fin 2 → ℝ => Real.pi - whitneyAngle y') z v = 0 := by
          simpa using congrFun hv0 0
        have e1 : fderiv ℝ (fun y' : Fin 2 → ℝ => Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)) z v = 0 := by
          simpa using congrFun hv0 1
        rw [fderiv_const_sub] at e0
        have e0' : fderiv ℝ whitneyAngle z v = 0 := by simpa using e0
        apply (hθd z hzΩ).1
        rw [hvec _ _ z (hθdiff z hzΩ) (hRdiff z hzΩ) v, map_zero, e0', e1]
        ext i
        fin_cases i <;> simp
    by_cases hc2 : dist y ![1, 0] < ρ
    · refine ⟨N ∩ Metric.ball ![1, 0] ρ, inter_subset_left, hNo.inter Metric.isOpen_ball,
        ⟨hy, hc2⟩, ?_⟩
      have hpos : ∀ z ∈ N ∩ Metric.ball ![1, 0] ρ, 1 / 2 < z 0 := by
        intro z hz
        have h := (dist_le_pi_dist z ![1, 0] 0).trans_lt hz.2
        rw [Real.dist_eq] at h
        simp only [Matrix.cons_val_zero] at h
        rw [abs_lt] at h
        linarith only [h.1, hρh]
      refine isWhitneyCollar_of_cornerFormula D hp hq hkp hkq hφ₂ harcs.dirA.2.1
        harcs.dirA.2.2.2 harcs.dirB.2.1 harcs.dirB.2.2.2 (hNo.inter Metric.isOpen_ball)
        (fun z hz => hNne z hz.1) (α := whitneyAngle)
        (hθsm.mono fun z hz => hNΩ z hz.1) ?_ ?_
        (hθinj.mono fun z hz => hNΩ z hz.1) (fun z hz => (hθd z (hNΩ z hz.1)).1)
        (fun z hz => hV₂U (hρ₂' (lt_of_lt_of_le hz.2 hρ2)).1)
        (fun z hz => (hρ₂' (lt_of_lt_of_le hz.2 hρ2)).2) hx₁ hx₂
      · intro z hz
        have hz0 := hpos z hz
        have hzΩ := hNΩ z hz.1
        constructor
        · intro h
          rw [(hθpolar z hzΩ).2.2, h, Real.sin_zero, mul_zero]
        · intro h
          rw [hθpos z (by linarith only [hz0]), h, zero_div, Real.arctan_zero]
      · intro z hz h
        have hz0 := hpos z hz
        have hzΩ := hNΩ z hz.1
        rw [(hθd z hzΩ).2.2, h]
        have hz0' : z 0 ≠ 0 := (show 0 < z 0 by linarith only [hz0]).ne'
        rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero]
        exact div_ne_zero hz0' (pow_ne_zero 2 hz0')
    · have hRy' : |Real.sqrt (y 0 ^ 2 + y 1 ^ 2) - 1| < ρ / 4 := by
        rw [abs_sub_comm]
        linarith only [hRy, hrκ]
      obtain ⟨-, hy0, hy1⟩ := hθpolar y hΩy
      have hlow : ρ / 4 < whitneyAngle y := by
        by_contra h'
        have h := not_lt.1 h'
        have hu : |whitneyAngle y| ≤ ρ / 4 := abs_le.2 ⟨by linarith only [hθy1, hrκ], h⟩
        obtain ⟨hb1, hb2⟩ := hbd _ _ hRy' hu
        rw [← hy0] at hb1
        rw [← hy1] at hb2
        apply hc2
        rw [dist_pi_lt_iff hρ, Fin.forall_fin_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sub_zero]
        exact ⟨hb1, hb2⟩
      have hhigh : whitneyAngle y < Real.pi - ρ / 4 := by
        by_contra h'
        have h := not_lt.1 h'
        have hu : |Real.pi - whitneyAngle y| ≤ ρ / 4 := abs_le.2 ⟨by linarith only [hθy2, hrκ], by linarith only [h]⟩
        obtain ⟨hb1, hb2⟩ := hbd _ _ hRy' hu
        rw [Real.cos_pi_sub] at hb1
        rw [Real.sin_pi_sub, ← hy1] at hb2
        apply hc1
        rw [dist_pi_lt_iff hρ, Fin.forall_fin_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sub_zero]
        refine ⟨?_, hb2⟩
        have e : y 0 - -1 = -(Real.sqrt (y 0 ^ 2 + y 1 ^ 2) * -Real.cos (whitneyAngle y) - 1) := by
          linear_combination hy0
        rw [e, abs_neg]
        exact hb1
      have hP3o : IsOpen (N ∩ whitneyAngle ⁻¹' Ioo (ρ / 4) (Real.pi - ρ / 4)) :=
        (hθcont.mono hNΩ).isOpen_inter_preimage hNo isOpen_Ioo
      have hm := fun z (hz : z ∈ N ∩ whitneyAngle ⁻¹' Ioo (ρ / 4) (Real.pi - ρ / 4)) =>
        hmid z (hNΩ z hz.1) (lt_of_lt_of_le ((hmemN z).1 hz.1).2.1 hrm') hz.2.1.le hz.2.2.le
      refine ⟨N ∩ whitneyAngle ⁻¹' Ioo (ρ / 4) (Real.pi - ρ / 4), inter_subset_left, hP3o,
        ⟨hy, hlow, hhigh⟩, ?_⟩
      exact ⟨hP3o, hψsm.mono fun z hz => hNΩ z hz.1, fun z hz => hψII.1 z (hNII hz.1),
        hψII.2.mono fun z hz => hNII hz.1, fun z hz => hlevel z hz.1,
        fun z hz => iff_of_false (hm z hz).2.1 (hm z hz).2.2.1, fun z hz => (hm z hz).1,
        fun z hz h => absurd h (hm z hz).2.2.1, fun z hz => (hm z hz).2.2.2, hx₁, hx₂⟩
  · intro O' hO' κ' hκ' hγO
    obtain ⟨η', hη', hη'O⟩ := LevelField.exists_flow_mem X' harcs.smoothB.continuous isCompact_Icc
      hO' hγO
    refine ⟨η', hη', fun y _ h1 h2 h3 => ?_⟩
    have hJ : whitneyAngle y ∈ Icc κ' (Real.pi - κ') := ⟨by linarith only [h2, hκ'], by linarith only [h3, hκ']⟩
    exact hη'O _ _ hJ (by rw [sub_self, abs_zero]; exact hη') _ h1


end GradientLikeStrip

end DifferentialGeometry.Topology
end

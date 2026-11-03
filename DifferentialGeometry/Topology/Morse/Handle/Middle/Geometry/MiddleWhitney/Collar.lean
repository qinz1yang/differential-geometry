module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.TietzeExtension
public import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.CircleStrip
public import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.DiameterStrip
public import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.LevelFieldArc
public import DifferentialGeometry.Topology.Manifold.Gluing.LocalEmbedding

@[expose] public section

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

theorem glue_whitneyCollars (D : GradientLikeStrip I f a b crit) {p q : M} (hp : p ∈ crit)
    (hq : q ∈ crit) {ε c : ℝ} {x₁ x₂ : M} {NA NB A B K : Set (Fin 2 → ℝ)}
    {ψA ψB : (Fin 2 → ℝ) → M} (hA : D.IsWhitneyCollar c hp hq ε x₁ x₂ NA ψA)
    (hB : D.IsWhitneyCollar c hp hq ε x₁ x₂ NB ψB) (hAo : IsOpen A) (hBo : IsOpen B)
    (hANA : A ⊆ NA) (hBNB : B ⊆ NB) (hAB : EqOn ψA ψB (A ∩ B)) (hK : IsCompact K)
    (hKAB : K ⊆ A ∪ B) (hsep : ∀ y ∈ K ∩ A, ∀ y' ∈ K ∩ B, ψA y = ψB y' → y = y') :
    ∃ (N : Set (Fin 2 → ℝ)) (ψ₀ : (Fin 2 → ℝ) → M), K ⊆ N ∧
      D.IsWhitneyCollar c hp hq ε x₁ x₂ N ψ₀ := by
  classical
  let ψ₀ : (Fin 2 → ℝ) → M := fun y => if y ∈ A then ψA y else ψB y
  have hψ₀A : EqOn ψ₀ ψA A := by
    intro y hy
    simp [ψ₀, hy]
  have hψ₀B : EqOn ψ₀ ψB B := by
    intro y hy
    by_cases hyA : y ∈ A
    · simp [ψ₀, hyA, hAB ⟨hyA, hy⟩]
    · simp [ψ₀, hyA]
  have hAemb : IsLocalEmbeddingOn I ψA A :=
    ⟨hA.smooth.mono hANA, hA.inj.mono hANA,
      fun y hy => hA.immersion y (hANA hy)⟩
  have hBemb : IsLocalEmbeddingOn I ψB B :=
    ⟨hB.smooth.mono hBNB, hB.inj.mono hBNB,
      fun y hy => hB.immersion y (hBNB hy)⟩
  obtain ⟨U, ψ, hUo, hKU, hψemb, hψA, hψB⟩ :=
    exists_localEmbedding_of_union (d := 2) (n := n) hAo hBo hAemb hBemb hAB hK hKAB hsep
  let N : Set (Fin 2 → ℝ) := U ∩ (A ∪ B)
  have hNopen : IsOpen N := hUo.inter (hAo.union hBo)
  have hKN : K ⊆ N := fun y hy => ⟨hKU hy, hKAB hy⟩
  have hNU : N ⊆ U := inter_subset_left
  have hNAB : N ⊆ A ∪ B := inter_subset_right
  have hψ₀ψ : EqOn ψ₀ ψ N := by
    intro y hy
    rcases hy.2 with hyA | hyB
    · exact (hψ₀A hyA).trans (hψA ⟨hy.1, hyA⟩).symm
    · exact (hψ₀B hyB).trans (hψB ⟨hy.1, hyB⟩).symm
  have hsmooth : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ ψ₀ N :=
    (hψemb.1.mono hNU).congr fun y hy => hψ₀ψ hy
  have himm : ∀ y ∈ N, Function.Injective (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I ψ₀ y) := by
    intro y hy
    have hev : ψ₀ =ᶠ[𝓝 y] ψ := by
      filter_upwards [hNopen.mem_nhds hy] with z hz
      exact hψ₀ψ hz
    rw [hev.mfderiv_eq]
    exact hψemb.2.2 y (hNU hy)
  have hinj : InjOn ψ₀ N := by
    intro y hy y' hy' h
    apply hψemb.2.1 (hNU hy) (hNU hy')
    rwa [← hψ₀ψ hy, ← hψ₀ψ hy']
  refine ⟨N, ψ₀, hKN, ?_⟩
  refine
    { isOpen_N := hNopen
      smooth := hsmooth
      immersion := himm
      inj := hinj
      level := ?_
      memA := ?_
      memB := ?_
      transA := ?_
      transB := ?_
      corner₁ := ?_
      corner₂ := ?_ }
  · intro y hy
    by_cases hyA : y ∈ A
    · rw [hψ₀A hyA]
      exact hA.level y (hANA hyA)
    · have hyB : y ∈ B := hy.2.resolve_left hyA
      rw [hψ₀B hyB]
      exact hB.level y (hBNB hyB)
  · intro y hy
    by_cases hyA : y ∈ A
    · rw [hψ₀A hyA]
      exact hA.memA y (hANA hyA)
    · have hyB : y ∈ B := hy.2.resolve_left hyA
      rw [hψ₀B hyB]
      exact hB.memA y (hBNB hyB)
  · intro y hy
    by_cases hyA : y ∈ A
    · rw [hψ₀A hyA]
      exact hA.memB y (hANA hyA)
    · have hyB : y ∈ B := hy.2.resolve_left hyA
      rw [hψ₀B hyB]
      exact hB.memB y (hBNB hyB)
  · intro y hy h1
    by_cases hyA : y ∈ A
    · have hev : ψ₀ =ᶠ[𝓝 y] ψA := by
        filter_upwards [hAo.mem_nhds hyA] with z hz
        exact hψ₀A hz
      have hev' : (fun y => D.leftCoord q hq ε (ψ₀ y)) =ᶠ[𝓝 y]
          (fun y => D.leftCoord q hq ε (ψA y)) := hev.mono fun z hz => by simp only [hz]
      rw [hev'.fderiv_eq]
      exact hA.transA y (hANA hyA) h1
    · have hyB : y ∈ B := hy.2.resolve_left hyA
      have hev : ψ₀ =ᶠ[𝓝 y] ψB := by
        filter_upwards [hBo.mem_nhds hyB] with z hz
        by_cases hzA : z ∈ A
        · rw [hψ₀A hzA, hAB ⟨hzA, hz⟩]
        · exact hψ₀B hz
      have hev' : (fun y => D.leftCoord q hq ε (ψ₀ y)) =ᶠ[𝓝 y]
          (fun y => D.leftCoord q hq ε (ψB y)) := hev.mono fun z hz => by simp only [hz]
      rw [hev'.fderiv_eq]
      exact hB.transA y (hBNB hyB) h1
  · intro y hy h1
    by_cases hyA : y ∈ A
    · have hev : ψ₀ =ᶠ[𝓝 y] ψA := by
        filter_upwards [hAo.mem_nhds hyA] with z hz
        exact hψ₀A hz
      have hev' : (fun y => D.rightCoord p hp ε (ψ₀ y)) =ᶠ[𝓝 y]
          (fun y => D.rightCoord p hp ε (ψA y)) := hev.mono fun z hz => by simp only [hz]
      rw [hev'.fderiv_eq]
      exact hA.transB y (hANA hyA) h1
    · have hyB : y ∈ B := hy.2.resolve_left hyA
      have hev : ψ₀ =ᶠ[𝓝 y] ψB := by
        filter_upwards [hBo.mem_nhds hyB] with z hz
        by_cases hzA : z ∈ A
        · rw [hψ₀A hzA, hAB ⟨hzA, hz⟩]
        · exact hψ₀B hz
      have hev' : (fun y => D.rightCoord p hp ε (ψ₀ y)) =ᶠ[𝓝 y]
          (fun y => D.rightCoord p hp ε (ψB y)) := hev.mono fun z hz => by simp only [hz]
      rw [hev'.fderiv_eq]
      exact hB.transB y (hBNB hyB) h1
  · by_cases h : (![-1, 0] : Fin 2 → ℝ) ∈ A
    · rw [hψ₀A h]
      exact hA.corner₁
    · rw [show ψ₀ ![-1, 0] = ψB ![-1, 0] by simp [ψ₀, h]]
      exact hB.corner₁
  · by_cases h : (![1, 0] : Fin 2 → ℝ) ∈ A
    · rw [hψ₀A h]
      exact hA.corner₂
    · rw [show ψ₀ ![1, 0] = ψB ![1, 0] by simp [ψ₀, h]]
      exact hB.corner₂

theorem whitneyStrips_separated (D : GradientLikeStrip I f a b crit) {p q : M} (hp : p ∈ crit)
    (hq : q ∈ crit) {ℓ : ℕ} {ε c : ℝ} {x₁ x₂ : M} {U₁ U₂ : Set (Fin (n - 1) → ℝ)}
    {φ₁ φ₂ : (Fin (n - 1) → ℝ) → M} (hφ₁ : D.IsCornerChart c hp hq ε ℓ x₁ U₁ φ₁)
    (hφ₂ : D.IsCornerChart c hp hq ε ℓ x₂ U₂ φ₂) {γA γB : ℝ → M} {a₁ a₂ b₁ b₂ : Fin (n - 1) → ℝ}
    {δ : ℝ} (harcs : D.IsWhitneyArcs c hp hq ε ℓ φ₁ φ₂ U₁ U₂ γA γB a₁ a₂ b₁ b₂ δ)
    {ρ r₁ r₂ : ℝ} (hρ : 0 < ρ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₂1 : r₂ ≤ 1)
    {NA NB : Set (Fin 2 → ℝ)} {ψA ψB : (Fin 2 → ℝ) → M}
    (hNA : {y | y ∈ whitneyHalf ∧ y 1 ≤ r₁} ⊆ NA) (hA : D.IsWhitneyCollar c hp hq ε x₁ x₂ NA ψA)
    (hA₁ : ∀ y ∈ NA, dist y ![-1, 0] < ρ →
      ψA y = φ₁ ((1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₁ + (Real.pi - whitneyAngle y) • b₁))
    (hA₂ : ∀ y ∈ NA, dist y ![1, 0] < ρ →
      ψA y = φ₂ ((1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₂ + whitneyAngle y • b₂))
    (hAloc : ∀ O : Set M, IsOpen O → ∀ κ : ℝ, 0 < κ → (∀ t ∈ Icc (-1 + κ) (1 - κ), γA t ∈ O) →
      ∃ r' > 0, ∀ y ∈ NA, |y 1| < r' → |y 0| ≤ 1 - 2 * κ → ψA y ∈ O)
    (hNB : {y | y ∈ whitneyHalf ∧ (1 - r₂) ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2} ⊆ NB)
    (hB : D.IsWhitneyCollar c hp hq ε x₁ x₂ NB ψB)
    (hB₁ : ∀ y ∈ NB, dist y ![-1, 0] < ρ →
      ψB y = φ₁ ((1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₁ + (Real.pi - whitneyAngle y) • b₁))
    (hB₂ : ∀ y ∈ NB, dist y ![1, 0] < ρ →
      ψB y = φ₂ ((1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₂ + whitneyAngle y • b₂))
    (hBloc : ∀ O : Set M, IsOpen O → ∀ κ : ℝ, 0 < κ → (∀ t ∈ Icc κ (Real.pi - κ), γB t ∈ O) →
      ∃ r' > 0, ∀ y ∈ NB, |1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)| < r' → 2 * κ ≤ whitneyAngle y →
        whitneyAngle y ≤ Real.pi - 2 * κ → ψB y ∈ O) :
    ∃ r : ℝ, 0 < r ∧ r < 1 / 4 ∧
      whitneyBand r ⊆ (NA ∩ {y | |y 1| < 2 * r}) ∪
        (NB ∩ {y | (1 - 2 * r) ^ 2 < y 0 ^ 2 + y 1 ^ 2 ∧ y 0 ^ 2 + y 1 ^ 2 < (1 + 2 * r) ^ 2 ∧
          -(2 * r) < y 1}) ∧
      EqOn ψA ψB ((NA ∩ {y | |y 1| < 2 * r}) ∩
        (NB ∩ {y | (1 - 2 * r) ^ 2 < y 0 ^ 2 + y 1 ^ 2 ∧ y 0 ^ 2 + y 1 ^ 2 < (1 + 2 * r) ^ 2 ∧
          -(2 * r) < y 1})) ∧
      ∀ y ∈ whitneyBand r ∩ (NA ∩ {y | |y 1| < 2 * r}),
        ∀ y' ∈ whitneyBand r ∩ (NB ∩ {y | (1 - 2 * r) ^ 2 < y 0 ^ 2 + y 1 ^ 2 ∧
          y 0 ^ 2 + y 1 ^ 2 < (1 + 2 * r) ^ 2 ∧ -(2 * r) < y 1}),
          ψA y = ψB y' → y = y' := by
  have _ := hφ₁.zero_mem
  have _ := hφ₂.zero_mem
  set κ : ℝ := min (min r₁ r₂) (min ρ 1) / 4 with hκdef
  have hκ : 0 < κ := by
    have : 0 < min (min r₁ r₂) (min ρ 1) :=
      lt_min (lt_min hr₁ hr₂) (lt_min hρ one_pos)
    positivity
  have hκr₁ : 4 * κ ≤ r₁ := by
    have := min_le_left (min r₁ r₂) (min ρ 1); have := min_le_left r₁ r₂; linarith
  have hκr₂ : 4 * κ ≤ r₂ := by
    have := min_le_left (min r₁ r₂) (min ρ 1); have := min_le_right r₁ r₂; linarith
  have hκρ : 4 * κ ≤ ρ := by
    have := min_le_right (min r₁ r₂) (min ρ 1); have := min_le_left ρ 1; linarith
  have hκ1 : 4 * κ ≤ 1 := by
    have := min_le_right (min r₁ r₂) (min ρ 1); have := min_le_right ρ 1; linarith
  have hκsq : κ ^ 2 ≤ κ / 4 := by
    have := mul_le_mul_of_nonneg_left (show κ ≤ 1 / 4 by linarith) hκ.le
    rw [pow_two]; linarith
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hγA : Continuous γA := harcs.smoothA.continuous
  have hγB : Continuous γB := harcs.smoothB.continuous
  have hdisj : Disjoint (γA '' Icc (-1 + κ) (1 - κ)) (γB '' Icc κ (Real.pi - κ)) := by
    rw [Set.disjoint_left]
    rintro z ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    have huI : u ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hvI : v ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hL : γB v ∈ D.leftSphere q hq ε c := hvu ▸ (harcs.memA u huI).1
    rcases ((harcs.memB v hvI).2.1 hL) with h | h
    · linarith [hv.1]
    · linarith [hv.2]
  obtain ⟨OA, OB, hOAo, hOBo, hKA, hKB, hOAB⟩ :=
    SeparatedNhds.of_isCompact_isCompact (isCompact_Icc.image hγA) (isCompact_Icc.image hγB) hdisj
  obtain ⟨rA, hrA, hlocA⟩ := hAloc OA hOAo κ hκ (fun t ht => hKA ⟨t, ht, rfl⟩)
  obtain ⟨rB, hrB, hlocB⟩ := hBloc OB hOBo κ hκ (fun t ht => hKB ⟨t, ht, rfl⟩)
  set m : ℝ := min (min (min r₁ r₂) (min rA rB)) (min ρ 1) with hmdef
  have hm : 0 < m := lt_min (lt_min (lt_min hr₁ hr₂) (lt_min hrA hrB)) (lt_min hρ one_pos)
  have hmr₁ : m ≤ r₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hmr₂ : m ≤ r₂ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hmrA : m ≤ rA := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmrB : m ≤ rB := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmρ : m ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hm1 : m ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  set t : ℝ := m / 8 with htdef
  have ht0 : 0 < t := by positivity
  have ht8 : 8 * t = m := by rw [htdef]; ring
  have hdist : ∀ (z : Fin 2 → ℝ) (e : ℝ), |z 0 - e| < ρ → |z 1| < ρ → dist z ![e, 0] < ρ := by
    intro z e h0 h1
    rw [dist_pi_lt_iff hρ]
    intro i
    fin_cases i
    · simpa [Real.dist_eq] using h0
    · simpa [Real.dist_eq] using h1
  have hcorner : ∀ z : Fin 2 → ℝ, z ∈ NA → z ∈ NB →
      (dist z ![-1, 0] < ρ ∨ dist z ![1, 0] < ρ) → ψA z = ψB z := by
    intro z hzA hzB h
    rcases h with h | h
    · rw [hA₁ z hzA h, hB₁ z hzB h]
    · rw [hA₂ z hzA h, hB₂ z hzB h]
  have hnear : ∀ (z : Fin 2 → ℝ) (e : ℝ), z 0 ^ 2 + z 1 ^ 2 ≤ 1 → 0 ≤ z 1 → 1 - e < |z 0| →
      e < ρ → z 1 < ρ → (dist z ![-1, 0] < ρ ∨ dist z ![1, 0] < ρ) := by
    intro z e hz1 hz0 hze heρ hz1ρ
    have hle : |z 0| ≤ 1 := (sq_le_one_iff_abs_le_one (z 0)).1 (by linarith [sq_nonneg (z 1)])
    have hz1' : |z 1| < ρ := by rw [abs_of_nonneg hz0]; exact hz1ρ
    rcases le_or_gt 0 (z 0) with hnn | hneg
    · rw [abs_of_nonneg hnn] at hze hle
      refine Or.inr (hdist z 1 ?_ hz1')
      rw [abs_lt]; constructor <;> linarith
    · rw [abs_of_neg hneg] at hze hle
      refine Or.inl (hdist z (-1) ?_ hz1')
      rw [abs_lt]; constructor <;> linarith
  refine ⟨t, ht0, by linarith, ?_, ?_, ?_⟩
  · rintro y ⟨hyH, hy⟩
    have hyH' : y 0 ^ 2 + y 1 ^ 2 ≤ 1 ∧ 0 ≤ y 1 := hyH
    rcases hy with hy | hy
    · left
      refine ⟨hNA ⟨hyH, by linarith⟩, ?_⟩
      change |y 1| < 2 * t
      rw [abs_of_nonneg hyH'.2]
      linarith
    · right
      have h1 : (1 - r₂) ^ 2 ≤ (1 - t) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h2 : (1 - 2 * t) ^ 2 < (1 - t) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
      have h3 : (1 : ℝ) ^ 2 < (1 + 2 * t) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) zero_le_one two_ne_zero
      rw [one_pow] at h3
      exact ⟨hNB ⟨hyH, by linarith⟩, by linarith, by linarith, by linarith [hyH'.2]⟩
  · rintro y ⟨⟨hyA, hy1⟩, ⟨hyB, hs1, hs2, -⟩⟩
    have hy1' : |y 1| < 2 * t := hy1
    have hy1sq : y 1 ^ 2 < (2 * t) ^ 2 := sq_lt_sq' (abs_lt.1 hy1').1 (abs_lt.1 hy1').2
    have hs1' : (1 - 2 * t) ^ 2 < y 0 ^ 2 + y 1 ^ 2 := hs1
    have hs2' : y 0 ^ 2 + y 1 ^ 2 < (1 + 2 * t) ^ 2 := hs2
    have hid : (1 - 2 * t) ^ 2 = 1 - 4 * t + (2 * t) ^ 2 := by ring
    have hy0sq : 1 - 4 * t < y 0 ^ 2 := by linarith
    have h4 : (1 - 4 * t) ^ 2 ≤ 1 - 4 * t := by
      have := mul_le_mul_of_nonneg_left (show 1 - 4 * t ≤ 1 by linarith)
        (show (0 : ℝ) ≤ 1 - 4 * t by linarith)
      rw [pow_two]; linarith
    have hlow : |1 - 4 * t| < |y 0| := sq_lt_sq.1 (by linarith)
    rw [abs_of_nonneg (by linarith)] at hlow
    have hup : |y 0| < 1 + 2 * t :=
      abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (y 1)]) (by linarith)
    refine hcorner y hyA hyB ?_
    rcases le_or_gt 0 (y 0) with hnn | hneg
    · rw [abs_of_nonneg hnn] at hlow hup
      refine Or.inr (hdist y 1 ?_ (by linarith))
      rw [abs_lt]; constructor <;> linarith
    · rw [abs_of_neg hneg] at hlow hup
      refine Or.inl (hdist y (-1) ?_ (by linarith))
      rw [abs_lt]; constructor <;> linarith
  · rintro y ⟨hyband, hyA, hy1⟩ y' ⟨hy'band, hy'B, hs1, hs2, -⟩ heq
    have hyH : y 0 ^ 2 + y 1 ^ 2 ≤ 1 ∧ 0 ≤ y 1 := hyband.1
    have hy'H : y' 0 ^ 2 + y' 1 ^ 2 ≤ 1 ∧ 0 ≤ y' 1 := hy'band.1
    have hy1' : |y 1| < 2 * t := hy1
    have hy1lt : y 1 < 2 * t := lt_of_le_of_lt (le_abs_self _) hy1'
    have hs1' : (1 - 2 * t) ^ 2 < y' 0 ^ 2 + y' 1 ^ 2 := hs1
    by_cases hmidA : |y 0| ≤ 1 - 2 * κ
    swap
    · push Not at hmidA
      have hy0sq : (1 - 2 * κ) ^ 2 < y 0 ^ 2 := by
        rw [← sq_abs (y 0)]
        exact pow_lt_pow_left₀ hmidA (by linarith) two_ne_zero
      have h1 : (1 - r₂) ^ 2 ≤ (1 - 2 * κ) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have hyNB : y ∈ NB := hNB ⟨hyband.1, by linarith [sq_nonneg (y 1)]⟩
      have hψ : ψA y = ψB y :=
        hcorner y hyA hyNB (hnear y (2 * κ) hyH.1 hyH.2 hmidA (by linarith) (by linarith))
      exact hB.inj hyNB hy'B (hψ.symm.trans heq)
    by_cases hmidB : 2 * κ ≤ whitneyAngle y' ∧ whitneyAngle y' ≤ Real.pi - 2 * κ
    swap
    · set S := Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2) with hSdef
      have hS1 : S ≤ 1 := Real.sqrt_le_one.2 hy'H.1
      have hSlow : 1 - 2 * t < S := (Real.lt_sqrt (by linarith)).2 hs1'
      have hSpos : 0 < S + y' 1 := by linarith [hy'H.2]
      obtain ⟨-, -, -, hpol, -⟩ := whitneyAngle_spec
      obtain ⟨hθ, hy'0, hy'1⟩ := hpol y' hSpos
      set θ := whitneyAngle y' with hθdef
      have hsin : 0 ≤ Real.sin θ := by
        by_contra hcon
        push Not at hcon
        have : S * Real.sin θ < 0 := mul_neg_of_pos_of_neg (by linarith) hcon
        linarith [hy'H.2]
      have hθ0 : 0 ≤ θ := by
        by_contra hcon
        push Not at hcon
        have := Real.sin_neg_of_neg_of_neg_pi_lt hcon (by linarith [hθ.1])
        linarith
      have hθπ : θ ≤ Real.pi := by
        by_contra hcon
        push Not at hcon
        have h1 : 0 < Real.sin (θ - Real.pi) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ.2])
        rw [Real.sin_sub_pi] at h1
        linarith
      have key : ∀ u : ℝ, 0 ≤ u → u < 2 * κ → y' 1 = S * Real.sin u →
          1 - 2 * t - 2 * κ ^ 2 ≤ S * Real.cos u ∧ S * Real.cos u ≤ 1 ∧ y' 1 < 2 * κ := by
        intro u hu0 hu hy1u
        have hcos := Real.one_sub_sq_div_two_le_cos (x := u)
        have hcos1 := Real.cos_le_one u
        have hu2 : u ^ 2 ≤ (2 * κ) ^ 2 := pow_le_pow_left₀ hu0 hu.le 2
        have hid : (2 * κ) ^ 2 = 4 * κ ^ 2 := by ring
        have hcpos : 0 ≤ 1 - 2 * κ ^ 2 := by linarith
        have hcu : 1 - 2 * κ ^ 2 ≤ Real.cos u := by linarith
        have hsu : 0 ≤ Real.sin u := by
          by_contra hcon
          push Not at hcon
          have : S * Real.sin u < 0 := mul_neg_of_pos_of_neg (by linarith) hcon
          linarith [hy'H.2]
        refine ⟨?_, ?_, ?_⟩
        · have h1 : (1 - 2 * t) * (1 - 2 * κ ^ 2) ≤ S * Real.cos u :=
            mul_le_mul hSlow.le hcu hcpos (by linarith)
          have h2 : (1 - 2 * t) * (1 - 2 * κ ^ 2) = 1 - 2 * t - 2 * κ ^ 2 + 4 * (t * κ ^ 2) := by
            ring
          have h3 : 0 ≤ t * κ ^ 2 := mul_nonneg ht0.le (sq_nonneg κ)
          linarith
        · have h1 : S * Real.cos u ≤ S * 1 :=
            mul_le_mul_of_nonneg_left hcos1 (by linarith)
          linarith
        · have h1 : S * Real.sin u ≤ Real.sin u := mul_le_of_le_one_left hsu hS1
          have h2 := Real.sin_le hu0
          linarith
      have hmκ : 2 * t + 2 * κ ^ 2 < ρ := by linarith
      have hpair : y' ∈ NA ∧ ψA y' = ψB y' := by
        rw [not_and_or] at hmidB
        rcases hmidB with h | h
        · push Not at h
          obtain ⟨hc1, hc2, hc3⟩ := key θ hθ0 h hy'1
          have hy'NA : y' ∈ NA := hNA ⟨hy'band.1, by linarith⟩
          refine ⟨hy'NA, hcorner y' hy'NA hy'B (Or.inr (hdist y' 1 ?_ ?_))⟩
          · rw [abs_lt]; constructor <;> linarith
          · rw [abs_of_nonneg hy'H.2]; linarith
        · push Not at h
          have hsθ : Real.sin θ = Real.sin (Real.pi - θ) := (Real.sin_pi_sub θ).symm
          have hcθ : Real.cos θ = -Real.cos (Real.pi - θ) := by rw [Real.cos_pi_sub]; ring
          rw [hsθ] at hy'1
          rw [hcθ] at hy'0
          obtain ⟨hc1, hc2, hc3⟩ := key (Real.pi - θ) (by linarith) (by linarith) hy'1
          have hy'NA : y' ∈ NA := hNA ⟨hy'band.1, by linarith⟩
          refine ⟨hy'NA, hcorner y' hy'NA hy'B (Or.inl (hdist y' (-1) ?_ ?_))⟩
          · rw [abs_lt]; constructor <;> linarith
          · rw [abs_of_nonneg hy'H.2]; linarith
      exact hA.inj hyA hpair.1 (heq.trans hpair.2.symm)
    · exfalso
      have h1 : ψA y ∈ OA := hlocA y hyA (by linarith) hmidA
      have hS1 : Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2) ≤ 1 := Real.sqrt_le_one.2 hy'H.1
      have hSlow : 1 - 2 * t < Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2) :=
        (Real.lt_sqrt (by linarith)).2 hs1'
      have h2 : ψB y' ∈ OB := hlocB y' hy'B (by rw [abs_lt]; constructor <;> linarith)
        hmidB.1 hmidB.2
      rw [heq] at h1
      exact Set.disjoint_left.1 hOAB h1 h2

theorem exists_whitneyCollar (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {p q : M} (hp : p ∈ crit) (hq : q ∈ crit) {ℓ : ℕ} (hkp : (D.chart p hp).k = ℓ)
    (hkq : (D.chart q hq).k = ℓ + 1) (h6 : 6 ≤ n) (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n)
    {ε c : ℝ} (hv : D.sardValid ε p hq hp) (hc₁ : f p + ε < c) (hc₂ : c < f q - ε)
    {x₁ x₂ : M} {U₁ U₂ : Set (Fin (n - 1) → ℝ)}
    {φ₁ φ₂ : (Fin (n - 1) → ℝ) → M} (hφ₁ : D.IsCornerChart c hp hq ε ℓ x₁ U₁ φ₁)
    (hφ₂ : D.IsCornerChart c hp hq ε ℓ x₂ U₂ φ₂) {γA γB : ℝ → M} {a₁ a₂ b₁ b₂ : Fin (n - 1) → ℝ}
    {δ : ℝ} (harcs : D.IsWhitneyArcs c hp hq ε ℓ φ₁ φ₂ U₁ U₂ γA γB a₁ a₂ b₁ b₂ δ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 / 4 ∧ ∃ (N : Set (Fin 2 → ℝ)) (ψ₀ : (Fin 2 → ℝ) → M),
      whitneyBand r ⊆ N ∧ D.IsWhitneyCollar c hp hq ε x₁ x₂ N ψ₀ := by
  classical
  obtain ⟨hε, -, -, -, hrmq8, hpq, hball⟩ := id hv
  have hrmp8 : 8 * ε < D.rm p hp ^ 2 := hv.2.2.2.1
  have hfp : f p ∈ Ioo a b := D.inStrip p hp (D.smallBall_subset_image_ball p hp (D.p_mem_smallBall p hp))
  have hfq : f q ∈ Ioo a b := D.inStrip q hq (D.smallBall_subset_image_ball q hq (D.p_mem_smallBall q hq))
  have hac : a ≤ c := by linarith [hfp.1]
  have hcb : c ≤ b := by linarith [hfq.2]
  have hregc : ∀ x : M, f x = c → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0 := by
    intro x hx h0
    have hu := D.unit x (by rw [mem_preimage, hx]; exact ⟨hac, hcb⟩)
      (fun p' hp' => hball x (by rw [hx]; constructor <;> linarith) p' hp')
    rw [h0] at hu
    simp at hu
  obtain ⟨OL, hOL, hSLO, hGL, hsubL⟩ := D.leftCoord_submersion hf hq hε (by linarith) hac hc₂.le
    (fun y hy x hx => hball y ⟨by linarith [hy.1], hy.2⟩ x hx)
  obtain ⟨OR, hOR, hSRO, hGR, hsubR⟩ := D.rightCoord_submersion hf hp hε (by linarith) hc₁.le hcb
    (fun y hy x hx => hball y ⟨hy.1, by linarith [hy.2]⟩ x hx)
  have hL : ∀ {x : M} {U : Set (Fin (n - 1) → ℝ)} {φ : (Fin (n - 1) → ℝ) → M},
      D.IsCornerChart c hp hq ε ℓ x U φ → ∀ {b' : Fin (n - 1) → ℝ}, b' ≠ 0 →
      (∀ j, j < ℓ → coordN b' j = 0) → ∀ z ∈ U, φ z ∈ OL →
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε) (φ z)
        (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I φ z b') ≠ 0 := by
    intro x U φ hφ b' hb hbR z hz hzO
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hb
    have hj' : b' j ≠ 0 := by simpa using hj
    have hcj : coordN b' j = b' j := by simp [coordN]
    have hℓj : ℓ ≤ (j : ℕ) := by
      by_contra hlt
      exact hj' (hcj ▸ hbR j (by omega))
    have hjn := j.isLt
    let i : Fin (n - (D.chart q hq).k) := ⟨(j : ℕ) - ℓ, by rw [hkq]; omega⟩
    have hGmd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k)))
        (D.leftCoord q hq ε) (φ z) :=
      (hGL.contMDiffAt (hOL.mem_nhds hzO)).mdifferentiableAt (by simp)
    have hφmd : MDifferentiableAt 𝓘(ℝ, Fin (n - 1) → ℝ) I φ z :=
      (hφ.smooth.contMDiffAt (hφ.isOpen_U.mem_nhds hz)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp z hGmd hφmd
    rw [mfderiv_eq_fderiv] at hcomp
    have hFd : DifferentiableAt ℝ (D.leftCoord q hq ε ∘ φ) z :=
      (hGmd.comp z hφmd).differentiableAt
    have h1 : HasFDerivAt (fun y : Fin (n - 1) → ℝ => y j)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (D.leftCoord q hq ε ∘ φ) z)) z := by
      refine ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z hFd.hasFDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [hφ.isOpen_U.mem_nhds hz] with y hy
      have := hφ.coordL y hy i
      simp only [Function.comp_apply, PiLp.proj_apply]
      rw [this]
      simp only [coordN, i]
      split_ifs with hlt
      · congr 1
        ext
        simp
        omega
      · exfalso
        simp at hlt
        omega
    have h2 := congrArg (fun T => T b') (h1.unique (hasFDerivAt_apply j z))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at h2
    intro h0
    apply hj'
    rw [← h2]
    exact (congrArg (EuclideanSpace.proj (𝕜 := ℝ) i)
      (DFunLike.congr_fun hcomp b')).trans
        ((congrArg (EuclideanSpace.proj (𝕜 := ℝ) i) h0).trans (map_zero _))
  have hR : ∀ {x : M} {U : Set (Fin (n - 1) → ℝ)} {φ : (Fin (n - 1) → ℝ) → M},
      D.IsCornerChart c hp hq ε ℓ x U φ → ∀ {a' : Fin (n - 1) → ℝ}, a' ≠ 0 →
      (∀ j, ℓ ≤ j → coordN a' j = 0) → ∀ z ∈ U, φ z ∈ OR →
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε) (φ z)
        (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I φ z a') ≠ 0 := by
    intro x U φ hφ a' ha haL z hz hzO
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
    have hj' : a' j ≠ 0 := by simpa using hj
    have hcj : coordN a' j = a' j := by simp [coordN]
    have hℓj : (j : ℕ) < ℓ := by
      by_contra hlt
      exact hj' (hcj ▸ haL j (by omega))
    let i : Fin (D.chart p hp).k := ⟨(j : ℕ), by rw [hkp]; omega⟩
    have hGmd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k))
        (D.rightCoord p hp ε) (φ z) :=
      (hGR.contMDiffAt (hOR.mem_nhds hzO)).mdifferentiableAt (by simp)
    have hφmd : MDifferentiableAt 𝓘(ℝ, Fin (n - 1) → ℝ) I φ z :=
      (hφ.smooth.contMDiffAt (hφ.isOpen_U.mem_nhds hz)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp z hGmd hφmd
    rw [mfderiv_eq_fderiv] at hcomp
    have hFd : DifferentiableAt ℝ (D.rightCoord p hp ε ∘ φ) z :=
      (hGmd.comp z hφmd).differentiableAt
    have h1 : HasFDerivAt (fun y : Fin (n - 1) → ℝ => y j)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (D.rightCoord p hp ε ∘ φ) z)) z := by
      refine ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z hFd.hasFDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [hφ.isOpen_U.mem_nhds hz] with y hy
      have := hφ.coordR y hy i
      simp only [Function.comp_apply, PiLp.proj_apply]
      rw [this]
      simp [coordN, i]
    have h2 := congrArg (fun T => T a') (h1.unique (hasFDerivAt_apply j z))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at h2
    intro h0
    apply hj'
    rw [← h2]
    exact (congrArg (EuclideanSpace.proj (𝕜 := ℝ) i)
      (DFunLike.congr_fun hcomp a')).trans
        ((congrArg (EuclideanSpace.proj (𝕜 := ℝ) i) h0).trans (map_zero _))
  have hδ := harcs.hδ
  have hsegcpt : ∀ v : Fin (n - 1) → ℝ, IsCompact ((fun s : ℝ => s • v) '' Icc 0 (δ / 2)) :=
    fun v => isCompact_Icc.image (continuous_id.smul continuous_const)
  have hsegA₁ : (fun s : ℝ => s • a₁) '' Icc 0 (δ / 2) ⊆ U₁ := by
    rintro _ ⟨s, hs, rfl⟩
    have h := (harcs.endA₁ (s - 1) (by rw [sub_add_cancel, abs_lt]; constructor <;> linarith [hs.1, hs.2])).1
    rwa [sub_add_cancel] at h
  have hsegA₂ : (fun s : ℝ => s • a₂) '' Icc 0 (δ / 2) ⊆ U₂ := by
    rintro _ ⟨s, hs, rfl⟩
    have h := (harcs.endA₂ (1 - s) (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2])).1
    rwa [sub_sub_cancel] at h
  have hsegB₂ : (fun s : ℝ => s • b₂) '' Icc 0 (δ / 2) ⊆ U₂ := by
    rintro _ ⟨s, hs, rfl⟩
    exact (harcs.endB₂ s (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2])).1
  have hsegB₁ : (fun s : ℝ => s • b₁) '' Icc 0 (δ / 2) ⊆ U₁ := by
    rintro _ ⟨s, hs, rfl⟩
    have h := (harcs.endB₁ (Real.pi - s) (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2])).1
    rwa [sub_sub_cancel] at h
  have hreg₁ : ∀ z ∈ U₁, mfderiv I 𝓘(ℝ, ℝ) f (φ₁ z) ≠ 0 := fun z hz => hregc _ (hφ₁.level z hz)
  have hreg₂ : ∀ z ∈ U₂, mfderiv I 𝓘(ℝ, ℝ) f (φ₂ z) ≠ 0 := fun z hz => hregc _ (hφ₂.level z hz)
  obtain ⟨Xb₁, Vb₁, hVb₁o, hKb₁, hVb₁U, hXb₁⟩ := exists_levelField_chartDir hf hφ₁.isOpen_U
    hφ₁.smooth hφ₁.immersion hφ₁.inj hφ₁.level hreg₁ hφ₁.open_image b₁ (hsegcpt a₁) hsegA₁
  obtain ⟨Xb₂, Vb₂, hVb₂o, hKb₂, hVb₂U, hXb₂⟩ := exists_levelField_chartDir hf hφ₂.isOpen_U
    hφ₂.smooth hφ₂.immersion hφ₂.inj hφ₂.level hreg₂ hφ₂.open_image b₂ (hsegcpt a₂) hsegA₂
  obtain ⟨Xa₂, Va₂, hVa₂o, hKa₂, hVa₂U, hXa₂⟩ := exists_levelField_chartDir hf hφ₂.isOpen_U
    hφ₂.smooth hφ₂.immersion hφ₂.inj hφ₂.level hreg₂ hφ₂.open_image a₂ (hsegcpt b₂) hsegB₂
  obtain ⟨Xa₁, Va₁, hVa₁o, hKa₁, hVa₁U, hXa₁⟩ := exists_levelField_chartDir hf hφ₁.isOpen_U
    hφ₁.smooth hφ₁.immersion hφ₁.inj hφ₁.level hreg₁ hφ₁.open_image a₁ (hsegcpt b₁) hsegB₁
  have hseg : ∀ (v : Fin (n - 1) → ℝ) (s : ℝ), 0 ≤ s → s ≤ δ / 2 →
      s • v ∈ (fun s : ℝ => s • v) '' Icc 0 (δ / 2) := fun v s h0 h1 => ⟨s, ⟨h0, h1⟩, rfl⟩
  set δA : ℝ := min (δ / 2) (1 / 2) with hδA_def
  have hδA : 0 < δA := lt_min (by linarith) (by norm_num)
  have hδA₁ : δA ≤ δ / 2 := min_le_left _ _
  have hδA₂ : δA ≤ 1 / 2 := min_le_right _ _
  obtain ⟨X, hXtr, ⟨W₁, hW₁, hXW₁⟩, ⟨W₂, hW₂, hXW₂⟩⟩ := exists_levelField_arc hf
    (s := n - (D.chart q hq).k) (by rw [hkq]; omega) harcs.smoothA.continuous (t₀ := -1) (t₁ := 1)
    hδA (by linarith) harcs.injA (fun t ht => (hsubL _ (harcs.memA t ht).1).1) hOL
    (fun t ht => hSLO (harcs.memA t ht).1) hGL (fun t ht => (hsubL _ (harcs.memA t ht).1).2)
    Xb₁ Xb₂ (by
      intro t ht
      have hmem := (harcs.memA t ⟨ht.1, by linarith [ht.2]⟩).1
      obtain ⟨hzU, hγ⟩ := harcs.endA₁ t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])
      rw [hγ] at hmem ⊢
      rw [hXb₁ _ (hKb₁ (hseg a₁ (t + 1) (by linarith [ht.1]) (by linarith [ht.2])))]
      exact hL hφ₁ harcs.dirB.1 harcs.dirB.2.2.1 _ hzU (hSLO hmem))
    (by
      intro t ht
      have hmem := (harcs.memA t ⟨by linarith [ht.1], ht.2⟩).1
      obtain ⟨hzU, hγ⟩ := harcs.endA₂ t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])
      rw [hγ] at hmem ⊢
      rw [hXb₂ _ (hKb₂ (hseg a₂ (1 - t) (by linarith [ht.2]) (by linarith [ht.1])))]
      exact hL hφ₂ harcs.dirB.2.1 harcs.dirB.2.2.2 _ hzU (hSLO hmem))
  have hpi3 := Real.pi_gt_three
  set δB : ℝ := min (δ / 2) 1 with hδB_def
  have hδB : 0 < δB := lt_min (by linarith) (by norm_num)
  have hδB₁ : δB ≤ δ / 2 := min_le_left _ _
  have hδB₂ : δB ≤ 1 := min_le_right _ _
  obtain ⟨X', hX'tr, ⟨W₁', hW₁', hX'W₁⟩, ⟨W₂', hW₂', hX'W₂⟩⟩ := exists_levelField_arc hf
    (s := (D.chart p hp).k) (by rw [hkp]; omega) harcs.smoothB.continuous (t₀ := 0)
    (t₁ := Real.pi) hδB (by linarith) harcs.injB (fun t ht => (hsubR _ (harcs.memB t ht).1).1) hOR
    (fun t ht => hSRO (harcs.memB t ht).1) hGR (fun t ht => (hsubR _ (harcs.memB t ht).1).2)
    Xa₂ Xa₁ (by
      intro t ht
      have hmem := (harcs.memB t ⟨ht.1, by linarith [ht.2]⟩).1
      obtain ⟨hzU, hγ⟩ := harcs.endB₂ t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])
      rw [hγ] at hmem ⊢
      rw [hXa₂ _ (hKa₂ (hseg b₂ t (by linarith [ht.1]) (by linarith [ht.2])))]
      exact hR hφ₂ harcs.dirA.2.1 harcs.dirA.2.2.2 _ hzU (hSRO hmem))
    (by
      intro t ht
      have hmem := (harcs.memB t ⟨by linarith [ht.1], ht.2⟩).1
      obtain ⟨hzU, hγ⟩ := harcs.endB₁ t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])
      rw [hγ] at hmem ⊢
      rw [hXa₁ _ (hKa₁ (hseg b₁ (Real.pi - t) (by linarith [ht.2]) (by linarith [ht.1])))]
      exact hR hφ₁ harcs.dirA.1 harcs.dirA.2.2.1 _ hzU (hSRO hmem))
  have hφ₁c := hφ₁.smooth.continuousOn
  have hφ₂c := hφ₂.smooth.continuousOn
  have hγA₁ : γA (-1) = φ₁ 0 := by
    have h := (harcs.endA₁ (-1) (by norm_num; linarith)).2
    simpa using h
  have hγA₂ : γA 1 = φ₂ 0 := by
    have h := (harcs.endA₂ 1 (by norm_num; linarith)).2
    simpa using h
  have hγB₂ : γB 0 = φ₂ 0 := by
    have h := (harcs.endB₂ 0 (by norm_num; linarith)).2
    simpa using h
  have hγB₁ : γB Real.pi = φ₁ 0 := by
    have h := (harcs.endB₁ Real.pi (by norm_num; linarith)).2
    simpa using h
  have h0mem : ∀ v : Fin (n - 1) → ℝ, (0 : Fin (n - 1) → ℝ) ∈ (fun s : ℝ => s • v) '' Icc 0 (δ / 2) :=
    fun v => ⟨0, ⟨le_refl _, by linarith⟩, zero_smul _ _⟩
  have hint₁ : φ₁ 0 ∈ interior W₁ :=
    subset_interior_iff_mem_nhdsSet.mpr hW₁ ⟨-1, ⟨le_refl _, by linarith⟩, hγA₁⟩
  have hint₂ : φ₂ 0 ∈ interior W₂ :=
    subset_interior_iff_mem_nhdsSet.mpr hW₂ ⟨1, ⟨by linarith, le_refl _⟩, hγA₂⟩
  have hint₁' : φ₂ 0 ∈ interior W₁' :=
    subset_interior_iff_mem_nhdsSet.mpr hW₁' ⟨0, ⟨le_refl _, by linarith⟩, hγB₂⟩
  have hint₂' : φ₁ 0 ∈ interior W₂' :=
    subset_interior_iff_mem_nhdsSet.mpr hW₂' ⟨Real.pi, ⟨by linarith, le_refl _⟩, hγB₁⟩
  obtain ⟨ρA, r₁, hρA, hr₁, NA, ψA, hNA, hA, hA₁, hA₂, hAloc⟩ := D.exists_diameterStrip hf hp hq
    hkp hkq h6 hℓ hℓn hv hc₁ hc₂ hφ₁ hφ₂ harcs X
    (V₁ := Vb₁ ∩ (U₁ ∩ φ₁ ⁻¹' interior W₁)) (V₂ := Vb₂ ∩ (U₂ ∩ φ₂ ⁻¹' interior W₂))
    (hVb₁o.inter (hφ₁c.isOpen_inter_preimage hφ₁.isOpen_U isOpen_interior))
    (hVb₂o.inter (hφ₂c.isOpen_inter_preimage hφ₂.isOpen_U isOpen_interior))
    ⟨hKb₁ (h0mem a₁), hφ₁.zero_mem, hint₁⟩ ⟨hKb₂ (h0mem a₂), hφ₂.zero_mem, hint₂⟩
    (fun z hz => hz.2.1) (fun z hz => hz.2.1)
    (fun z hz => (hXW₁ _ (interior_subset hz.2.2)).trans (hXb₁ z hz.1))
    (fun z hz => (hXW₂ _ (interior_subset hz.2.2)).trans (hXb₂ z hz.1)) hXtr
  obtain ⟨ρB, r₂, hρB, hr₂, hr₂1, NB, ψB, hNB, hB, hB₁, hB₂, hBloc⟩ := D.exists_circleStrip hf hp hq
    hkp hkq h6 hℓ hℓn hv hc₁ hc₂ hφ₁ hφ₂ harcs X'
    (V₁ := Va₁ ∩ (U₁ ∩ φ₁ ⁻¹' interior W₂')) (V₂ := Va₂ ∩ (U₂ ∩ φ₂ ⁻¹' interior W₁'))
    (hVa₁o.inter (hφ₁c.isOpen_inter_preimage hφ₁.isOpen_U isOpen_interior))
    (hVa₂o.inter (hφ₂c.isOpen_inter_preimage hφ₂.isOpen_U isOpen_interior))
    ⟨hKa₁ (h0mem b₁), hφ₁.zero_mem, hint₂'⟩ ⟨hKa₂ (h0mem b₂), hφ₂.zero_mem, hint₁'⟩
    (fun z hz => hz.2.1) (fun z hz => hz.2.1)
    (fun z hz => (hX'W₂ _ (interior_subset hz.2.2)).trans (hXa₁ z hz.1))
    (fun z hz => (hX'W₁ _ (interior_subset hz.2.2)).trans (hXa₂ z hz.1)) hX'tr
  have hρ : 0 < min ρA ρB := lt_min hρA hρB
  obtain ⟨r, hr, hr4, hcov, hEq, hsep⟩ := D.whitneyStrips_separated hp hq hφ₁ hφ₂ harcs hρ hr₁ hr₂
    hr₂1 hNA hA (fun y hy hd => hA₁ y hy (hd.trans_le (min_le_left _ _)))
    (fun y hy hd => hA₂ y hy (hd.trans_le (min_le_left _ _))) hAloc hNB hB
    (fun y hy hd => hB₁ y hy (hd.trans_le (min_le_right _ _)))
    (fun y hy hd => hB₂ y hy (hd.trans_le (min_le_right _ _))) hBloc
  have hAo : IsOpen (NA ∩ {y : Fin 2 → ℝ | |y 1| < 2 * r}) :=
    hA.isOpen_N.inter (isOpen_lt (f := fun y : Fin 2 → ℝ => |y 1|) (by fun_prop) continuous_const)
  have hBo : IsOpen (NB ∩ {y : Fin 2 → ℝ | (1 - 2 * r) ^ 2 < y 0 ^ 2 + y 1 ^ 2 ∧
      y 0 ^ 2 + y 1 ^ 2 < (1 + 2 * r) ^ 2 ∧ -(2 * r) < y 1}) := by
    have hq2 : Continuous fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2 := by fun_prop
    have hy1 : Continuous fun y : Fin 2 → ℝ => y 1 := continuous_apply 1
    exact hB.isOpen_N.inter ((isOpen_lt continuous_const hq2).inter
      ((isOpen_lt hq2 continuous_const).inter (isOpen_lt continuous_const hy1)))
  have hKc : IsCompact (whitneyBand r) := by
    have hq2 : Continuous fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2 := by fun_prop
    have hy1 : Continuous fun y : Fin 2 → ℝ => y 1 := continuous_apply 1
    apply Metric.isCompact_of_isClosed_isBounded
    · have e : whitneyBand r = ({y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≤ 1} ∩ {y | 0 ≤ y 1}) ∩
          ({y | y 1 ≤ r} ∪ {y | (1 - r) ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2}) := by
        ext y
        simp [whitneyBand, whitneyHalf]
      rw [e]
      exact ((isClosed_le hq2 continuous_const).inter (isClosed_le continuous_const hy1)).inter
        ((isClosed_le hy1 continuous_const).union (isClosed_le continuous_const hq2))
    · rw [isBounded_iff_forall_norm_le]
      refine ⟨1, fun y hy => ?_⟩
      obtain ⟨⟨h1, h2⟩, -⟩ := hy
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · rw [Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      · rw [Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  obtain ⟨N, ψ₀, hKN, hcol⟩ := D.glue_whitneyCollars hp hq hA hB hAo hBo inter_subset_left
    inter_subset_left hEq hKc hcov hsep
  exact ⟨r, hr, hr4, N, ψ₀, hKN, hcol⟩

end GradientLikeStrip

end DifferentialGeometry.Topology
end

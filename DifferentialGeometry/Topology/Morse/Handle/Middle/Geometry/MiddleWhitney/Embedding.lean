import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleLevels
import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.Def
import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.GenericPosition
import DifferentialGeometry.Topology.Morse.Handle.Partners.GeneralPosition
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

theorem isThin_leftSphere (D : GradientLikeStrip I f a b crit) (q : M) (hq : q ∈ crit) {ε : ℝ}
    (hε : 0 < ε) (hR : 2 * ε < (D.chart q hq).R ^ 2) (c : ℝ) :
    IndexOnePartner.isThin I ((D.chart q hq).k - 1) (D.leftSphere q hq ε c) := by
  classical
  set d := D.chart q hq with hd
  have hεR : 2 * ε ≤ d.R ^ 2 := hR.le
  by_cases hk0 : d.k = 0
  · refine ⟨Empty, inferInstance, fun _ => ∅, fun _ _ => q, fun _ => isOpen_empty,
      fun i => i.elim, ?_⟩
    rintro x ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exfalso
    have hz : negPart d.hk y = 0 := by
      ext i
      have := i.isLt
      simp only [hk0] at this
      omega
    have h2 := hy.2
    rw [hz, norm_zero] at h2
    nlinarith
  · let emb : Fin d.k → Bool → (Fin (d.k - 1) → ℝ) → (Fin d.k → ℝ) := fun i s t j =>
      if h : j.val < i.val then t ⟨j.val, by omega⟩
      else if h' : j.val = i.val then (if s then 1 else -1)
      else t ⟨j.val - 1, by omega⟩
    have hemb_ne : ∀ i s t, emb i s t ≠ 0 := by
      intro i s t h
      have := congrFun h i
      cases s <;> simp [emb] at this
    have hemb_smooth : ∀ i s, ContDiff ℝ ∞ (emb i s) := by
      intro i s
      refine contDiff_pi.2 fun j => ?_
      by_cases h1 : j.val < i.val
      · simp only [emb, h1, ↓reduceDIte]
        exact contDiff_apply ℝ ℝ _
      · by_cases h2 : j.val = i.val
        · simp only [emb, h2, lt_self_iff_false, ↓reduceDIte]
          exact contDiff_const
        · simp only [emb, h1, h2, ↓reduceDIte]
          exact contDiff_apply ℝ ℝ _
    refine ⟨Fin d.k × Bool, inferInstance, fun _ => univ,
      fun p t => D.flow (f q - ε - c) (d.χ (d.sphereParam ε (emb p.1 p.2 t))),
      fun _ => isOpen_univ, ?_, ?_⟩
    · intro p
      have hsm : ContMDiff 𝓘(ℝ, Fin (d.k - 1) → ℝ) I ∞
          (fun t => D.flow (f q - ε - c) (d.χ (d.sphereParam ε (emb p.1 p.2 t)))) := by
        intro t
        have hw := hemb_ne p.1 p.2 t
        have hball : d.sphereParam ε (emb p.1 p.2 t) ∈ Metric.ball (0 : Fin n → ℝ) d.R' :=
          d.mem_ball_of_le (d.morseNorm_sphereParam_le hε.le hεR hw)
        have h1 : ContMDiffAt 𝓘(ℝ, Fin (d.k - 1) → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞
            (fun t => d.sphereParam ε (emb p.1 p.2 t)) t :=
          ((d.contDiffAt_sphereParam ε hw).comp t (hemb_smooth p.1 p.2).contDiffAt).contMDiffAt
        exact (D.contMDiff_flow _).contMDiffAt.comp t ((d.contMDiffAt_chart hball).comp t h1)
      exact (hsm.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)).contMDiffOn
    · rintro x ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨hw0, hwy⟩ := d.sphereParam_of_mem hε hy
      set w := (EuclideanSpace.equiv (Fin d.k) ℝ) (negPart d.hk y) with hw
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
      have hi' : w i ≠ 0 := hi
      set a := |w i| with ha
      have ha0 : 0 < a := abs_pos.2 hi'
      let s : Bool := decide (0 < w i)
      let t : Fin (d.k - 1) → ℝ := fun j =>
        if j.val < i.val then w ⟨j.val, by omega⟩ / a else w ⟨j.val + 1, by omega⟩ / a
      have hemb : emb i s t = a⁻¹ • w := by
        funext j
        rw [Pi.smul_apply, smul_eq_mul]
        by_cases h1 : j.val < i.val
        · simp only [emb, t, h1, ↓reduceDIte, ↓reduceIte]
          rw [div_eq_inv_mul]
        · by_cases h2 : j.val = i.val
          · have hji : j = i := Fin.ext h2
            subst hji
            simp only [emb, h1, ↓reduceDIte, s]
            by_cases hp : 0 < w j
            · rw [ha, abs_of_pos hp, inv_mul_cancel₀ hp.ne']
              simp [hp]
            · have hn : w j < 0 := lt_of_le_of_ne (not_lt.1 hp) hi'
              rw [ha, abs_of_neg hn]
              simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
              field_simp
          · have h3 : ¬ (j.val - 1 < i.val) := by omega
            have hj : (⟨j.val - 1 + 1, by omega⟩ : Fin d.k) = j := Fin.ext (by simp; omega)
            simp only [emb, t, h1, h2, h3, ↓reduceDIte, ↓reduceIte, hj]
            rw [div_eq_inv_mul]
      have hscale : d.sphereParam ε (a⁻¹ • w) = d.sphereParam ε w := by
        unfold MorseNormalChart.sphereParam
        congr 1
        have hE : d.toE (a⁻¹ • w) = a⁻¹ • d.toE w := by
          unfold MorseNormalChart.toE
          exact map_smul _ _ _
        have hv : ‖d.toE w‖ ≠ 0 := norm_ne_zero_iff.2 (d.toE_ne_zero hw0)
        rw [hE, norm_smul, smul_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha0]
        congr 1
        field_simp
      refine mem_iUnion.2 ⟨(i, s), t, mem_univ _, ?_⟩
      change D.flow (f q - ε - c) (d.χ (d.sphereParam ε (emb i s t))) = _
      rw [hemb, hscale, hwy]


theorem isThin_rightSphere (D : GradientLikeStrip I f a b crit) (p : M) (hp : p ∈ crit) {ε : ℝ}
    (hε : 0 < ε) (hR : 2 * ε < (D.chart p hp).R ^ 2) (c : ℝ) :
    IndexOnePartner.isThin I (n - (D.chart p hp).k - 1) (D.rightSphere p hp ε c) := by
  classical
  set d := D.chart p hp with hd
  have hcard : ∀ i : Fin (n - d.k), Fintype.card {j : Fin (n - d.k) // j ≠ i} = n - d.k - 1 := by
    intro i
    simp [Fintype.card_subtype_compl]
  let σ : ∀ i : Fin (n - d.k), {j : Fin (n - d.k) // j ≠ i} ≃ Fin (n - d.k - 1) := fun i =>
    Fintype.equivFinOfCardEq (hcard i)
  let V : Fin (n - d.k) × Bool → (Fin (n - d.k - 1) → ℝ) → Fin (n - d.k) → ℝ := fun ib w j =>
    if h : j = ib.1 then (if ib.2 then (1 : ℝ) else -1) * Real.sqrt (2 * ε - ∑ l, w l ^ 2)
    else w (σ ib.1 ⟨j, h⟩)
  let Y : Fin (n - d.k) × Bool → (Fin (n - d.k - 1) → ℝ) → Fin n → ℝ := fun ib w t =>
    if h : d.k ≤ t.val then V ib w ⟨t.val - d.k, by omega⟩ else 0
  let S : Set (Fin (n - d.k - 1) → ℝ) := {w | ∑ l, w l ^ 2 < 2 * ε}
  have hS : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  have hV : ∀ ib j, ContDiffOn ℝ ∞ (fun w => V ib w j) S := by
    intro ib j
    by_cases h : j = ib.1
    · simp only [V, h, ↓reduceDIte]
      refine contDiffOn_const.mul (ContDiffOn.sqrt (by fun_prop) fun w hw => ?_)
      have : ∑ l, w l ^ 2 < 2 * ε := hw
      linarith
    · simp only [V, h, ↓reduceDIte]
      exact (contDiff_apply ℝ ℝ _).contDiffOn
  have hYsm : ∀ ib, ContDiffOn ℝ ∞ (Y ib) S := by
    intro ib
    refine contDiffOn_pi.2 fun t => ?_
    by_cases h : d.k ≤ t.val
    · simp only [Y, h, ↓reduceDIte]
      exact hV ib _
    · simp only [Y, h, ↓reduceDIte]
      exact contDiffOn_const
  refine ⟨Fin (n - d.k) × Bool, inferInstance, fun ib => S ∩ Y ib ⁻¹' Metric.ball 0 d.R',
    fun ib w => D.flow (f p + ε - c) (d.χ (Y ib w)), ?_, ?_, ?_⟩
  · intro ib
    exact (hYsm ib).continuousOn.isOpen_inter_preimage hS Metric.isOpen_ball
  · intro ib
    have h1 : ContMDiffOn 𝓘(ℝ, Fin (n - d.k - 1) → ℝ) I ∞ (fun w => d.χ (Y ib w))
        (S ∩ Y ib ⁻¹' Metric.ball 0 d.R') :=
      d.hχ.comp ((hYsm ib).contMDiffOn.mono inter_subset_left) fun w hw => hw.2
    exact ((D.contMDiff_flow _).comp_contMDiffOn h1).of_le (by simp)
  · rintro x ⟨x', ⟨y, hy, rfl⟩, rfl⟩
    have hv : posPart d.hk y ≠ 0 := by
      intro h
      have h2 := hy.2
      rw [h, norm_zero] at h2
      linarith
    obtain ⟨i, hi⟩ : ∃ i, posPart d.hk y i ≠ 0 := by
      by_contra hcon
      exact hv (by ext j; by_contra hj; exact hcon ⟨j, by simpa using hj⟩)
    let b : Bool := decide (0 < posPart d.hk y i)
    let w : Fin (n - d.k - 1) → ℝ := fun l => posPart d.hk y ((σ i).symm l).1
    have hsum : ∑ l, w l ^ 2 = 2 * ε - posPart d.hk y i ^ 2 := by
      have h1 : ∑ l, w l ^ 2 = ∑ j : {j : Fin (n - d.k) // j ≠ i}, posPart d.hk y j.1 ^ 2 :=
        Equiv.sum_comp (σ i).symm (fun j => posPart d.hk y j.1 ^ 2)
      have h2 : ‖posPart d.hk y‖ ^ 2 = ∑ j, posPart d.hk y j ^ 2 :=
        EuclideanSpace.real_norm_sq_eq _
      have h3 := Fintype.sum_eq_add_sum_subtype_ne (fun j => posPart d.hk y j ^ 2) i
      have h4 := hy.2
      rw [h1]
      linarith
    have hYw : Y (i, b) w = y := by
      funext t
      by_cases ht : d.k ≤ t.val
      · simp only [Y, ht, ↓reduceDIte]
        have hyt : y t = posPart d.hk y ⟨t.val - d.k, by omega⟩ := by
          rw [ModelField.posPart_apply]
          congr 1
          ext
          simp [DifferentialGeometry.Topology.Morse.CellAttachment.posIdx]
          omega
        rw [hyt]
        by_cases hj : (⟨t.val - d.k, by omega⟩ : Fin (n - d.k)) = i
        · simp only [V, hj, ↓reduceDIte]
          rw [hsum, sub_sub_cancel, Real.sqrt_sq_eq_abs]
          by_cases hpos : 0 < posPart d.hk y i
          · simp [b, hpos, abs_of_pos hpos]
          · have hneg : posPart d.hk y i < 0 := lt_of_le_of_ne (not_lt.1 hpos) hi
            simp [b, hpos, abs_of_neg hneg]
        · simp only [V, hj, ↓reduceDIte, w]
          rw [Equiv.symm_apply_apply]
      · simp only [Y, ht, ↓reduceDIte]
        have ht' : t.val < d.k := by omega
        have h0 : negPart d.hk y ⟨t.val, ht'⟩ = 0 := by rw [hy.1]; rfl
        rw [ModelField.negPart_apply] at h0
        rw [← h0]
        congr 1
    refine mem_iUnion.2 ⟨(i, b), w, ⟨?_, ?_⟩, ?_⟩
    · change ∑ l, w l ^ 2 < 2 * ε
      rw [hsum]
      have := pow_pos (abs_pos.2 hi) 2
      rw [sq_abs] at this
      linarith
    · change Y (i, b) w ∈ Metric.ball 0 d.R'
      rw [hYw]
      exact d.mem_ball_of_le (d.morseNorm_le_R_of_mem_rightModelSphere hR.le hy)
    · simp only [hYw, hd]


theorem exists_whitney_smoothing (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (D : GradientLikeStrip I f a b crit) {c κ : ℝ} (hκ : 0 < κ) (hcκ : a ≤ c - κ ∧ c + κ ≤ b)
    (hU : ∀ y, f y ∈ Icc (c - κ) (c + κ) → ∀ x hx, y ∉ D.smallBall x hx)
    {r : ℝ} (hr : 0 < r) {N : Set (Fin 2 → ℝ)} (hNo : IsOpen N) (hN : whitneyBand r ⊆ N)
    {ψ₀ : (Fin 2 → ℝ) → M} (hψ₀ : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ ψ₀ N)
    (hψ₀c : ∀ y ∈ N, f (ψ₀ y) = c) {F : (Fin 2 → ℝ) → M} (hF : ContinuousOn F whitneyHalf)
    (hFc : ∀ y ∈ whitneyHalf, f (F y) = c) (hFψ : ∀ y ∈ whitneyBand (r / 2), F y = ψ₀ y)
    {O : Set M} (hO : IsOpen O)
    (hFO : ∀ y ∈ whitneyHalf, y ∉ whitneyBand (r / 4) → F y ∈ O) :
    ∃ (W₁ N' : Set (Fin 2 → ℝ)) (ψ₁ : (Fin 2 → ℝ) → M), IsOpen W₁ ∧ whitneyHalf ⊆ W₁ ∧
      ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ ψ₁ W₁ ∧ (∀ y ∈ W₁, f (ψ₁ y) = c) ∧
      IsOpen N' ∧ whitneyBand (r / 4) ⊆ N' ∧ N' ⊆ N ∩ W₁ ∧ (∀ y ∈ N', ψ₁ y = ψ₀ y) ∧
      ∀ y ∈ whitneyHalf, y ∉ whitneyBand (r / 4) → ψ₁ y ∈ O := by
  classical
  have hfc : Continuous f := hf.continuous
  have hcIcc : c ∈ Icc a b := ⟨by linarith [hcκ.1], by linarith [hcκ.2]⟩
  have hhalf1 : ∀ y ∈ whitneyHalf, 0 ≤ y 1 ∧ y 1 ≤ 1 ∧ |y 0| ≤ 1 ∧ y 0 ^ 2 + y 1 ^ 2 ≤ 1 := by
    intro y hy
    obtain ⟨h1, h2⟩ := hy
    refine ⟨h2, ?_, ?_, h1⟩
    · nlinarith [sq_nonneg (y 0)]
    · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y 1)]
  have hband_mono : ∀ t t' : ℝ, 0 ≤ t → t ≤ t' → whitneyBand t ⊆ whitneyBand t' := by
    intro t t' ht htt' y hy
    obtain ⟨hyH, hy'⟩ := hy
    obtain ⟨h0, h1, -, h3⟩ := hhalf1 y hyH
    refine ⟨hyH, ?_⟩
    rcases hy' with hy' | hy'
    · exact Or.inl (hy'.trans htt')
    · rcases le_or_gt t' 1 with ht' | ht'
      · right
        have : (1 - t') ^ 2 ≤ (1 - t) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        linarith
      · left; linarith
  have hhalf_closed : IsClosed whitneyHalf := by
    have h1 : Continuous (fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2) := by fun_prop
    exact (isClosed_le h1 continuous_const).inter (isClosed_le continuous_const (continuous_apply 1))
  have hhalf_cpt : IsCompact whitneyHalf := by
    refine Metric.isCompact_of_isClosed_isBounded hhalf_closed ?_
    refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset ?_
    intro y hy
    obtain ⟨h0, h1, h2, -⟩ := hhalf1 y hy
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i
    · simpa [Real.norm_eq_abs] using h2
    · simp [Real.norm_eq_abs, abs_of_nonneg h0, h1]
  have hband_closed : ∀ t : ℝ, IsClosed (whitneyBand t) := by
    intro t
    have h1 : Continuous (fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2) := by fun_prop
    exact hhalf_closed.inter ((isClosed_le (continuous_apply 1) continuous_const).union
      (isClosed_le continuous_const h1))
  have hband_cpt : ∀ t : ℝ, IsCompact (whitneyBand t) := fun t =>
    hhalf_cpt.of_isClosed_subset (hband_closed t) (fun y hy => hy.1)
  rcases le_or_gt 2 r with hr2 | hr2
  · have hall : ∀ t, 1 ≤ t → whitneyBand t = whitneyHalf := by
      intro t ht
      ext y
      refine ⟨fun hy => hy.1, fun hy => ⟨hy, Or.inl ?_⟩⟩
      linarith [(hhalf1 y hy).2.1]
    have hHN : whitneyHalf ⊆ N := (hall r (by linarith)) ▸ hN
    refine ⟨N, N, ψ₀, hNo, hHN, hψ₀, hψ₀c, hNo, ?_, fun y hy => ⟨hy, hy⟩, fun _ _ => rfl, ?_⟩
    · exact (fun y hy => hN (hband_mono (r / 4) r (by linarith) (by linarith) hy))
    · intro y hy hy4
      rw [← hFψ y (by rw [hall (r / 2) (by linarith)]; exact hy)]
      exact hFO y hy hy4
  have hnrm : Continuous (fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2) := by fun_prop
  set s : ℝ := 7 * r / 16 with hs
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : 0 < 1 - s := by rw [hs]; linarith
  set S : Set (Fin 2 → ℝ) := {y | s ≤ y 1 ∧ y 0 ^ 2 + y 1 ^ 2 ≤ (1 - s) ^ 2} with hSdef
  have hS_closed : IsClosed S :=
    (isClosed_le continuous_const (continuous_apply 1)).inter (isClosed_le hnrm continuous_const)
  have hS_half : S ⊆ whitneyHalf := by
    intro y hy
    refine ⟨hy.2.trans ?_, hs0.le.trans hy.1⟩
    exact pow_le_one₀ hs1.le (by linarith)
  have hS_int : {y : Fin 2 → ℝ | s < y 1 ∧ y 0 ^ 2 + y 1 ^ 2 < (1 - s) ^ 2} ⊆ interior S := by
    refine interior_maximal (fun y hy => ⟨hy.1.le, hy.2.le⟩) ?_
    exact (isOpen_lt continuous_const (continuous_apply 1)).inter (isOpen_lt hnrm continuous_const)
  have hcore : ∀ y ∈ whitneyHalf, y ∉ interior S → y ∈ whitneyBand (r / 2) := by
    intro y hy hyS
    refine ⟨hy, ?_⟩
    by_contra hcon
    push Not at hcon
    apply hyS
    apply hS_int
    refine ⟨by rw [hs]; linarith [hcon.1], ?_⟩
    have h1 : (1 - r / 2) ^ 2 < (1 - s) ^ 2 := by
      have : 0 < 1 - r / 2 := by linarith
      exact pow_lt_pow_left₀ (by rw [hs]; linarith) this.le two_ne_zero
    linarith [hcon.2]
  set G : (Fin 2 → ℝ) → M := S.piecewise F ψ₀ with hGdef
  set W : Set (Fin 2 → ℝ) := N ∪ interior S with hWdef
  have hWo : IsOpen W := hNo.union isOpen_interior
  have hHW : whitneyHalf ⊆ W := by
    intro y hy
    by_cases hyS : y ∈ interior S
    · exact Or.inr hyS
    · exact Or.inl (hN (hband_mono (r / 2) r (by linarith) (by linarith) (hcore y hy hyS)))
  have hGc : ContinuousOn G W := by
    refine ContinuousOn.piecewise ?_ ?_ ?_
    · intro y hy
      have hyS : y ∈ S := hS_closed.frontier_subset hy.2
      have hyi : y ∉ interior S := fun h => hy.2.2 h
      exact hFψ y (hcore y (hS_half hyS) hyi)
    · rw [hS_closed.closure_eq]
      exact hF.mono (fun y hy => hS_half hy.2)
    · refine hψ₀.continuousOn.mono ?_
      rintro y ⟨hyW, hyc⟩
      rw [closure_compl] at hyc
      rcases hyW with hyN | hyi
      · exact hyN
      · exact absurd hyi hyc
  have hGlev : ∀ y ∈ W, f (G y) = c := by
    intro y hy
    by_cases hyS : y ∈ S
    · rw [hGdef, Set.piecewise_eq_of_mem _ _ _ hyS]; exact hFc y (hS_half hyS)
    · rw [hGdef, Set.piecewise_eq_of_notMem _ _ _ hyS]
      rcases hy with hyN | hyi
      · exact hψ₀c y hyN
      · exact absurd (interior_subset hyi) hyS
  have hGF : ∀ y ∈ whitneyHalf, G y = F y := by
    intro y hy
    by_cases hyS : y ∈ S
    · rw [hGdef, Set.piecewise_eq_of_mem _ _ _ hyS]
    · rw [hGdef, Set.piecewise_eq_of_notMem _ _ _ hyS]
      exact (hFψ y (hcore y hy (fun h => hyS (interior_subset h)))).symm
  have hGψ : ∀ y, y ∉ S → G y = ψ₀ y := fun y hy => by
    rw [hGdef, Set.piecewise_eq_of_notMem _ _ _ hy]
  set Kf : ℝ → Set (Fin 2 → ℝ) := fun η => {y | y 0 ^ 2 + y 1 ^ 2 ≤ (1 + η) ^ 2 ∧ -η ≤ y 1}
    with hKf
  have hKf_closed : ∀ η, IsClosed (Kf η) := fun η =>
    (isClosed_le hnrm continuous_const).inter (isClosed_le continuous_const (continuous_apply 1))
  have hKf_cpt : ∀ η : ℝ, 0 ≤ η → η ≤ 1 → IsCompact (Kf η) := by
    intro η h0 h1
    refine Metric.isCompact_of_isClosed_isBounded (hKf_closed η) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 2)).subset ?_
    intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    have e0 : |y 0| ≤ 2 := abs_le.2 ⟨by nlinarith [sq_nonneg (y 1)], by nlinarith [sq_nonneg (y 1)]⟩
    have e1 : |y 1| ≤ 2 := abs_le.2 ⟨by nlinarith [sq_nonneg (y 0)], by nlinarith [sq_nonneg (y 0)]⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_two]
    intro i
    fin_cases i
    · simpa [Real.norm_eq_abs] using e0
    · simpa [Real.norm_eq_abs] using e1
  obtain ⟨m, hmW⟩ : ∃ m : ℕ, Kf (1 / ((m : ℝ) + 1)) ⊆ W := by
    have hanti : Antitone (fun m : ℕ => Kf (1 / ((m : ℝ) + 1))) := by
      intro i j hij y hy
      have hle : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
      have hpos : 0 ≤ 1 / ((j : ℝ) + 1) := by positivity
      obtain ⟨h1, h2⟩ := hy
      exact ⟨h1.trans (pow_le_pow_left₀ (by linarith) (by linarith) 2), by linarith⟩
    refine exists_subset_nhds_of_isCompact' hanti.directed_ge
      (fun i => hKf_cpt _ (by positivity) ?_) (fun i => hKf_closed _) ?_
    · rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    · refine hWo.mem_nhdsSet.2 (fun y hy => hHW ?_)
      rw [mem_iInter] at hy
      refine ⟨?_, ?_⟩
      · by_contra hcon
        push Not at hcon
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < (y 0 ^ 2 + y 1 ^ 2 - 1) / 3 by linarith)
        obtain ⟨h1, -⟩ := hy k
        have he0 : 0 < 1 / ((k : ℝ) + 1) := by positivity
        have he1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        have hsq : (1 / ((k : ℝ) + 1)) ^ 2 ≤ 1 / ((k : ℝ) + 1) :=
          pow_le_of_le_one he0.le he1 two_ne_zero
        have hexp : (1 + 1 / ((k : ℝ) + 1)) ^ 2 =
            1 + 2 * (1 / ((k : ℝ) + 1)) + (1 / ((k : ℝ) + 1)) ^ 2 := by ring
        linarith
      · by_contra hcon
        push Not at hcon
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < -y 1 by linarith)
        obtain ⟨-, h2⟩ := hy k
        linarith
  set η : ℝ := 1 / ((m : ℝ) + 1) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  set K : Set (Fin 2 → ℝ) := Kf η with hK
  have hKW : K ⊆ W := hmW
  have hHK : whitneyHalf ⊆ K := by
    intro y hy
    obtain ⟨h0, -, -, h3⟩ := hhalf1 y hy
    exact ⟨h3.trans (one_le_pow₀ (by linarith)), by linarith⟩
  set w : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y => y + (max (y 1) (-η) - y 1) • Pi.single 1 1
    with hw
  have hw0 : ∀ y, w y 0 = y 0 := fun y => by simp [hw]
  have hw1 : ∀ y, w y 1 = max (y 1) (-η) := fun y => by simp [hw]
  have hwc : Continuous w := by
    rw [hw]
    exact continuous_id.add
      (((continuous_apply 1).max continuous_const).sub (continuous_apply 1) |>.smul continuous_const)
  set lam : (Fin 2 → ℝ) → ℝ := fun y =>
    (1 + η) / max (1 + η) (Real.sqrt (w y 0 ^ 2 + w y 1 ^ 2)) with hlam
  set ρ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y => lam y • w y with hρ
  have hρc : Continuous ρ := by
    have h1 : Continuous (fun y => Real.sqrt (w y 0 ^ 2 + w y 1 ^ 2)) :=
      (((continuous_apply 0).comp hwc).pow 2 |>.add (((continuous_apply 1).comp hwc).pow 2)).sqrt
    have h2 : Continuous lam := continuous_const.div (continuous_const.max h1)
      (fun y => (lt_of_lt_of_le (by linarith) (le_max_left _ _)).ne')
    exact h2.smul hwc
  have hρK : ∀ y, ρ y ∈ K := by
    intro y
    have hm : 0 < max (1 + η) (Real.sqrt (w y 0 ^ 2 + w y 1 ^ 2)) :=
      lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hsq := Real.sq_sqrt (add_nonneg (sq_nonneg (w y 0)) (sq_nonneg (w y 1)))
    have hsq0 := Real.sqrt_nonneg (w y 0 ^ 2 + w y 1 ^ 2)
    have hle := le_max_right (1 + η) (Real.sqrt (w y 0 ^ 2 + w y 1 ^ 2))
    have hle' := le_max_left (1 + η) (Real.sqrt (w y 0 ^ 2 + w y 1 ^ 2))
    have hl0 : 0 < lam y := div_pos (by linarith) hm
    have hl1 : lam y ≤ 1 := (div_le_one hm).2 hle'
    have hlnw : lam y * Real.sqrt (w y 0 ^ 2 + w y 1 ^ 2) ≤ 1 + η := by
      rw [hlam, div_mul_eq_mul_div, div_le_iff₀ hm]
      exact mul_le_mul_of_nonneg_left hle (by linarith)
    have hwη : -η ≤ w y 1 := by rw [hw1]; exact le_max_right _ _
    refine ⟨?_, ?_⟩
    · change (lam y • w y) 0 ^ 2 + (lam y • w y) 1 ^ 2 ≤ (1 + η) ^ 2
      simp only [Pi.smul_apply, smul_eq_mul]
      have : (lam y * w y 0) ^ 2 + (lam y * w y 1) ^ 2 =
          (lam y * Real.sqrt (w y 0 ^ 2 + w y 1 ^ 2)) ^ 2 := by
        rw [mul_pow (lam y) (Real.sqrt _), hsq]; ring
      rw [this]
      exact pow_le_pow_left₀ (mul_nonneg hl0.le hsq0) hlnw 2
    · change -η ≤ (lam y • w y) 1
      simp only [Pi.smul_apply, smul_eq_mul]
      rcases le_or_gt 0 (w y 1) with h | h
      · linarith [mul_nonneg hl0.le h]
      · linarith [mul_le_mul_of_nonpos_right hl1 h.le]
  have hρid : ∀ y ∈ K, ρ y = y := by
    intro y hy
    obtain ⟨h1, h2⟩ := hy
    have hwy : w y = y := by
      rw [hw]
      simp only
      rw [max_eq_left h2, sub_self, zero_smul, add_zero]
    have hlam1 : lam y = 1 := by
      rw [hlam]
      simp only
      rw [hwy]
      have : Real.sqrt (y 0 ^ 2 + y 1 ^ 2) ≤ 1 + η := by
        rw [Real.sqrt_le_left (by linarith)]
        exact h1
      rw [max_eq_left this, div_self (by linarith)]
    change lam y • w y = y
    rw [hlam1, hwy, one_smul]
  set T : ℝ → ℝ := fun θ => 4 / Real.pi * Real.arcsin (Real.sin (2 * Real.pi * θ)) with hT
  have hTc : Continuous T := by
    rw [hT]
    exact continuous_const.mul (Real.continuous_arcsin.comp
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  have hTper : ∀ θ, T (θ + 1) = T θ := by
    intro θ
    simp only [hT]
    rw [show 2 * Real.pi * (θ + 1) = 2 * Real.pi * θ + 2 * Real.pi by ring, Real.sin_add_two_pi]
  have hTid : ∀ x : ℝ, |x| ≤ 2 → T (x / 8) = x := by
    intro x hx
    rw [abs_le] at hx
    simp only [hT]
    have hpi := Real.pi_pos
    have e1 := mul_le_mul_of_nonneg_left hx.1 hpi.le
    have e2 := mul_le_mul_of_nonneg_left hx.2 hpi.le
    rw [show 2 * Real.pi * (x / 8) = Real.pi * x / 4 by ring, Real.arcsin_sin
      (by linarith) (by linarith)]
    field_simp
  have hTsm : ∀ θ, |T θ| < 2 → ContDiffAt ℝ ∞ T θ := by
    intro θ hθ
    have hpi := Real.pi_pos
    have hne1 : Real.sin (2 * Real.pi * θ) ≠ 1 := by
      intro h
      simp only [hT, h, Real.arcsin_one] at hθ
      rw [show 4 / Real.pi * (Real.pi / 2) = 2 by field_simp; ring, abs_of_pos two_pos] at hθ
      exact lt_irrefl _ hθ
    have hne2 : Real.sin (2 * Real.pi * θ) ≠ -1 := by
      intro h
      simp only [hT, h, Real.arcsin_neg_one] at hθ
      rw [show 4 / Real.pi * -(Real.pi / 2) = -2 by field_simp; ring, abs_neg,
        abs_of_pos two_pos] at hθ
      exact lt_irrefl _ hθ
    have h1 : ContDiffAt ℝ ∞ (fun θ : ℝ => Real.sin (2 * Real.pi * θ)) θ :=
      Real.contDiff_sin.contDiffAt.comp θ (contDiffAt_const.mul contDiffAt_id)
    have h2 : ContDiffAt ℝ ∞ (fun θ : ℝ => Real.arcsin (Real.sin (2 * Real.pi * θ))) θ :=
      ContDiffAt.comp (g := Real.arcsin) θ (Real.contDiffAt_arcsin hne2 hne1) h1
    exact contDiffAt_const.mul h2
  set h : ℝ → ℝ := fun s => max 0 (min 1 (min (16 * s - 1) (15 - 16 * s))) with hh
  have hhc : Continuous h := by rw [hh]; fun_prop
  have hh1 : ∀ s : ℝ, 1 / 8 ≤ s → s ≤ 7 / 8 → h s = 1 := by
    intro s h1 h2
    simp only [hh]
    rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]
  have hh0 : ∀ s : ℝ, s < 1 / 16 ∨ 15 / 16 < s → h s = 0 := by
    intro s hs'
    simp only [hh]
    apply max_eq_left
    rcases hs' with h1 | h1
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
  set Y : ℝ × ℝ → (Fin 2 → ℝ) := fun q =>
    T q.1 • Pi.single 0 1 + (8 * q.2 - 4) • Pi.single 1 1 with hY
  have hY0 : ∀ q, Y q 0 = T q.1 := fun q => by simp [hY]
  have hY1 : ∀ q, Y q 1 = 8 * q.2 - 4 := fun q => by simp [hY]
  have hYc : Continuous Y := by
    rw [hY]
    exact ((hTc.comp continuous_fst).smul continuous_const).add
      ((continuous_const.mul continuous_snd |>.sub continuous_const).smul continuous_const)
  have hYper : ∀ θ s, Y (θ + 1, s) = Y (θ, s) := fun θ s => by simp only [hY, hTper]
  have hYe : ∀ y : Fin 2 → ℝ, |y 0| ≤ 2 → Y (y 0 / 8, (y 1 + 4) / 8) = y := by
    intro y hy
    funext i
    fin_cases i
    · simp [hY, hTid _ hy]
    · simp [hY]; ring
  set V₀ : Set (Fin 2 → ℝ) := (N \ S) ∩ {y | y 0 ^ 2 + y 1 ^ 2 < (1 + η) ^ 2 ∧ -η < y 1} ∩
    {y | |y 0| < 2 ∧ |y 1| < 3} with hV₀
  have hV₀o : IsOpen V₀ := by
    refine ((hNo.sdiff hS_closed).inter ?_).inter ?_
    · exact (isOpen_lt hnrm continuous_const).inter (isOpen_lt continuous_const (continuous_apply 1))
    · exact (isOpen_lt (continuous_apply 0).abs continuous_const).inter
        (isOpen_lt (continuous_apply 1).abs continuous_const)
  have hV₀K : V₀ ⊆ K := fun y hy => ⟨hy.1.2.1.le, hy.1.2.2.le⟩
  have hbandV₀ : whitneyBand (3 * r / 8) ⊆ V₀ := by
    intro y hy
    obtain ⟨h0, h1, h2, h3⟩ := hhalf1 y hy.1
    refine ⟨⟨⟨hN (hband_mono _ r (by positivity) (by linarith) hy), ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨hS1, hS2⟩
      rcases hy.2 with h | h
      · rw [hs] at hS1; linarith
      · have : (1 - s) ^ 2 < (1 - 3 * r / 8) ^ 2 :=
          pow_lt_pow_left₀ (by rw [hs]; linarith) hs1.le two_ne_zero
        linarith
    · exact h3.trans_lt (one_lt_pow₀ (by linarith) two_ne_zero)
    · linarith
    · linarith
    · rw [abs_lt]; constructor <;> linarith
  obtain ⟨δ, hδ, hδV⟩ := (hband_cpt (3 * r / 8)).exists_cthickening_subset_open hV₀o hbandV₀
  set Pb : Set (Fin 2 → ℝ) := Metric.cthickening δ (whitneyBand (3 * r / 8)) with hPb
  set Fam : ℝ → ℝ → M := fun θ s => G (ρ (h s • Y (θ, s))) with hFam
  have hFamc : Continuous (Function.uncurry Fam) := by
    have h1 : Continuous (fun q : ℝ × ℝ => ρ (h q.2 • Y q)) :=
      hρc.comp ((hhc.comp continuous_snd).smul hYc)
    exact hGc.comp_continuous h1 (fun q => hKW (hρK _))
  have hFamper : ∀ θ s, Fam (θ + 1) s = Fam θ s := fun θ s => by simp only [hFam, hYper]
  have hFamlev : ∀ θ s, f (Fam θ s) = c := fun θ s => hGlev _ (hKW (hρK _))
  set U₁ : Set (ℝ × ℝ) := {q | q.2 < 1 / 16 ∨ 15 / 16 < q.2} with hU₁
  set U₂ : Set (ℝ × ℝ) := {q | 1 / 8 < q.2 ∧ q.2 < 7 / 8 ∧ Y q ∈ V₀} with hU₂
  have hU₁o : IsOpen U₁ :=
    (isOpen_lt continuous_snd continuous_const).union (isOpen_lt continuous_const continuous_snd)
  have hU₂o : IsOpen U₂ :=
    (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_const).inter (hV₀o.preimage hYc))
  have hFamU₁ : ∀ q ∈ U₁, Function.uncurry Fam q = G (ρ 0) := by
    intro q hq
    change G (ρ (h q.2 • Y q)) = G (ρ 0)
    rw [hh0 q.2 hq, zero_smul]
  have hFamU₂ : ∀ q ∈ U₂, Function.uncurry Fam q = ψ₀ (Y q) := by
    intro q hq
    change G (ρ (h q.2 • Y q)) = ψ₀ (Y q)
    rw [hh1 q.2 (by linarith [hq.1]) (by linarith [hq.2.1]), one_smul, hρid _ (hV₀K hq.2.2)]
    exact hGψ _ hq.2.2.1.1.2
  have hYsm : ContDiffOn ℝ ∞ Y U₂ := by
    intro q hq
    have hT2 : |T q.1| < 2 := by rw [← hY0]; exact hq.2.2.2.1
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => T q.1) q :=
      ContDiffAt.comp (g := T) q (hTsm _ hT2) contDiffAt_fst
    have h2 : ContDiffAt ℝ ∞ Y q := by
      rw [hY]
      exact (h1.smul contDiffAt_const).add
        (((contDiffAt_const.mul contDiffAt_snd).sub contDiffAt_const).smul contDiffAt_const)
    exact h2.contDiffWithinAt
  have hFamsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (Function.uncurry Fam) (U₁ ∪ U₂) := by
    have hA1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (Function.uncurry Fam) U₁ :=
      contMDiffOn_const.congr hFamU₁
    have hA2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (Function.uncurry Fam) U₂ := by
      refine ContMDiffOn.congr ?_ hFamU₂
      exact hψ₀.comp hYsm.contMDiffOn (fun q hq => hq.2.2.1.1.1)
    intro q hq
    rcases hq with hq | hq
    · exact ((hA1.contMDiffAt (hU₁o.mem_nhds hq))).contMDiffWithinAt
    · exact ((hA2.contMDiffAt (hU₂o.mem_nhds hq))).contMDiffWithinAt
  set P : Set (ℝ × ℝ) := {q | q.2 ≤ 0 ∨ 1 ≤ q.2} ∪ Y ⁻¹' Pb with hP
  have hPc : IsClosed P :=
    ((isClosed_le continuous_snd continuous_const).union
      (isClosed_le continuous_const continuous_snd)).union
      (Metric.isClosed_cthickening.preimage hYc)
  have hPU : P ⊆ U₁ ∪ U₂ := by
    rintro q (hq | hq)
    · left
      rcases hq with hq | hq
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · right
      have hq' := hδV hq
      have h3 := hq'.2.2
      rw [hY1, abs_lt] at h3
      exact ⟨by linarith [h3.1], by linarith [h3.2], hq'⟩
  have hUper : ∀ θ s, (θ, s) ∈ U₁ ∪ U₂ ↔ (θ + 1, s) ∈ U₁ ∪ U₂ := by
    intro θ s
    simp only [hU₁, hU₂, mem_union, mem_ofPred_eq, hYper]
  have hPper : ∀ θ s, (θ, s) ∈ P ↔ (θ + 1, s) ∈ P := by
    intro θ s
    simp only [hP, mem_union, mem_ofPred_eq, mem_preimage, hYper]
  have hPs : ∀ θ s, s ∉ Ioo (0 : ℝ) 1 → (θ, s) ∈ P := by
    intro θ s hs'
    left
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs'
    exact hs'
  have hΩc : ∀ x : M, f x = c → x ∈ D.regularFlowDomain c := by
    have hcIoo : c ∈ Ioo a b := ⟨by linarith [hcκ.1], by linarith [hcκ.2]⟩
    intro x hx
    refine ⟨hx ▸ hcIoo, fun s hs p hp hmem => ?_⟩
    rw [hx, sub_self, uIcc_self, mem_singleton_iff] at hs
    rw [hs, flow_zero] at hmem
    obtain ⟨y, hy, rfl⟩ := hmem
    have hy' : morseNorm n y ≤ (D.chart p hp).r₀ := hy
    have hyball : y ∈ Metric.ball (0 : Fin n → ℝ) (D.chart p hp).R' :=
      mem_ball_of_morseNorm_lt (hy'.trans_lt (D.r₀_lt_R' p hp))
    have hcont : ContinuousAt (fun t : ℝ => f ((D.chart p hp).χ (t • y))) 1 := by
      have h1 : ContinuousAt (fun t : ℝ => t • y) 1 :=
        (continuous_id.smul continuous_const).continuousAt
      have h2 : ContinuousAt (D.chart p hp).χ ((1 : ℝ) • y) := by
        rw [one_smul]; exact (D.chart p hp).χ.continuousAt ((D.chart p hp).hball hyball)
      exact hfc.continuousAt.comp (ContinuousAt.comp (f := fun t : ℝ => t • y) h2 h1)
    have h1c : f ((D.chart p hp).χ ((1 : ℝ) • y)) = c := by rw [one_smul]; exact hx
    have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ),
        f ((D.chart p hp).χ (t • y)) ∈ Ioo (c - κ) (c + κ) ∧ t ∈ Ioo 0 1 := by
      refine Filter.Eventually.and ?_ (Ioo_mem_nhdsLT one_pos)
      exact nhdsWithin_le_nhds (hcont.eventually
        (Ioo_mem_nhds
          (by change c - κ < f ((D.chart p hp).χ ((1 : ℝ) • y)); rw [h1c]; linarith)
          (by change f ((D.chart p hp).χ ((1 : ℝ) • y)) < c + κ; rw [h1c]; linarith)))
    obtain ⟨t, ht1, ht2⟩ := hev.exists
    apply hU _ (Ioo_subset_Icc_self ht1) p hp
    refine ⟨t • y, ?_, rfl⟩
    change morseNorm n (t • y) < (D.chart p hp).r₀
    rw [ModelField.morseNorm_smul, abs_of_pos ht2.1]
    have hr₀ := (D.chart p hp).hr₀
    calc t * morseNorm n y ≤ t * (D.chart p hp).r₀ := mul_le_mul_of_nonneg_left hy' ht2.1.le
      _ < (D.chart p hp).r₀ := mul_lt_of_lt_one_left hr₀ ht2.2
  set Kc : Set (Fin 2 → ℝ) :=
    whitneyHalf ∩ {y | 3 * r / 8 ≤ y 1 ∧ y 0 ^ 2 + y 1 ^ 2 ≤ (1 - 3 * r / 8) ^ 2} with hKc
  have hKc_cpt : IsCompact Kc :=
    hhalf_cpt.inter_right ((isClosed_le continuous_const (continuous_apply 1)).inter
      (isClosed_le hnrm continuous_const))
  have hKc4 : ∀ y ∈ Kc, y ∉ whitneyBand (r / 4) := by
    rintro y ⟨-, h1, h2⟩ ⟨-, h | h⟩
    · linarith
    · have ha : 0 < 1 - 3 * r / 8 := by linarith
      have hb : 1 - 3 * r / 8 < 1 - r / 4 := by linarith
      have : (1 - 3 * r / 8) ^ 2 < (1 - r / 4) ^ 2 := pow_lt_pow_left₀ hb ha.le two_ne_zero
      linarith
  set A : Set M := F '' Kc with hA
  have hA_closed : IsClosed A :=
    (hKc_cpt.image_of_continuousOn (hF.mono (fun y hy => hy.1))).isClosed
  set O' : Set (M × M) := (((f ⁻¹' {c})ᶜ ×ˢ univ) ∪ (univ ×ˢ D.regularFlowDomain c)) ∩
    ((Aᶜ ×ˢ univ) ∪ (univ ×ˢ (D.π c ⁻¹' O))) with hO'
  have hO'o : IsOpen O' := by
    refine IsOpen.inter (IsOpen.union ?_ ?_) (IsOpen.union ?_ ?_)
    · exact ((isClosed_singleton.preimage hfc).isOpen_compl).prod isOpen_univ
    · exact isOpen_univ.prod (D.isOpen_regularFlowDomain hfc c)
    · exact hA_closed.isOpen_compl.prod isOpen_univ
    · exact isOpen_univ.prod (hO.preimage (D.continuous_π hf c))
  have hdiag : ∀ x, (x, x) ∈ O' := by
    intro x
    refine ⟨?_, ?_⟩
    · by_cases hx : f x = c
      · exact Or.inr ⟨mem_univ _, hΩc x hx⟩
      · exact Or.inl ⟨hx, mem_univ _⟩
    · by_cases hx : x ∈ A
      · right
        refine ⟨mem_univ _, ?_⟩
        obtain ⟨y, hy, rfl⟩ := hx
        change D.π c (F y) ∈ O
        rw [π_eq_self_of_level (hFc y hy.1)]
        exact hFO y hy.1 (hKc4 y hy)
      · exact Or.inl ⟨hx, mem_univ _⟩
  obtain ⟨F', hF'sm, -, hF'P, hF'O⟩ := IndexOnePartner.exists_smooth_approx hFamc hFamper
    (hU₁o.union hU₂o) hUper hFamsm hPc hPper hPU hPs hO'o hdiag
  have hFamE : ∀ y : Fin 2 → ℝ, |y 0| ≤ 2 → |y 1| < 3 → y ∈ K →
      Fam (y 0 / 8) ((y 1 + 4) / 8) = G y := by
    intro y h0 h1 hyK
    rw [abs_lt] at h1
    change G (ρ (h ((y 1 + 4) / 8) • Y (y 0 / 8, (y 1 + 4) / 8))) = G y
    rw [hh1 _ (by linarith [h1.1]) (by linarith [h1.2]), one_smul, hYe y h0, hρid y hyK]
  set ψ₁ : (Fin 2 → ℝ) → M := fun y => D.π c (F' (y 0 / 8) ((y 1 + 4) / 8)) with hψ₁
  set N' : Set (Fin 2 → ℝ) := Metric.thickening δ (whitneyBand (3 * r / 8)) with hN'
  have hN'V : N' ⊆ V₀ := fun y hy => hδV (Metric.thickening_subset_cthickening _ _ hy)
  have hψ₁ψ₀ : ∀ y ∈ N', ψ₁ y = ψ₀ y := by
    intro y hy
    have hy' := hN'V hy
    have hy0 : |y 0| ≤ 2 := hy'.2.1.le
    have hP' : (y 0 / 8, (y 1 + 4) / 8) ∈ P := by
      right
      change Y (y 0 / 8, (y 1 + 4) / 8) ∈ Pb
      rw [hYe y hy0]
      exact Metric.thickening_subset_cthickening _ _ hy
    change D.π c (F' (y 0 / 8) ((y 1 + 4) / 8)) = ψ₀ y
    rw [hF'P _ _ hP', hFamE y hy0 hy'.2.2 (hV₀K hy'), hGψ y hy'.1.1.2]
    exact π_eq_self_of_level (hψ₀c y hy'.1.1.1)
  have he : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun y : Fin 2 → ℝ => (y 0 / 8, (y 1 + 4) / 8)) := by
    refine ContDiff.contMDiff ?_
    exact ((contDiff_apply ℝ ℝ (0 : Fin 2)).div_const 8).prodMk
      (((contDiff_apply ℝ ℝ (1 : Fin 2)).add contDiff_const).div_const 8)
  refine ⟨univ, N', ψ₁, isOpen_univ, subset_univ _, ?_, ?_, Metric.isOpen_thickening, ?_, ?_,
    hψ₁ψ₀, ?_⟩
  · exact ((D.contMDiff_π hf c).comp (hF'sm.comp he)).contMDiffOn
  · intro y _
    rcases (hF'O (y 0 / 8) ((y 1 + 4) / 8)).1 with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact absurd (hFamlev _ _) h1
    · exact f_π hf hcIcc h2
  · exact (hband_mono (r / 4) (3 * r / 8) (by positivity) (by linarith)).trans
      (Metric.self_subset_thickening hδ _)
  · exact fun y hy => ⟨(hN'V hy).1.1.1, mem_univ _⟩
  · intro y hy hy4
    by_cases hyK : y ∈ Kc
    · obtain ⟨h0, h1, h2, -⟩ := hhalf1 y hy
      have hE : Fam (y 0 / 8) ((y 1 + 4) / 8) = F y := by
        rw [hFamE y (h2.trans (by norm_num)) (by rw [abs_lt]; constructor <;> linarith)
          (hHK hy), hGF y hy]
      rcases (hF'O (y 0 / 8) ((y 1 + 4) / 8)).2 with ⟨h3, -⟩ | ⟨-, h4⟩
      · exact absurd (hE ▸ mem_image_of_mem F hyK) h3
      · exact h4
    · have hyb : y ∈ whitneyBand (3 * r / 8) := by
        refine ⟨hy, ?_⟩
        by_contra hcon
        push Not at hcon
        exact hyK ⟨hy, hcon.1.le, hcon.2.le⟩
      rw [hψ₁ψ₀ y (Metric.self_subset_thickening hδ _ hyb),
        ← hFψ y (hband_mono _ (r / 2) (by positivity) (by linarith) hyb)]
      exact hFO y hy hy4


theorem exists_whitney_embedding (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {p q : M} (hp : p ∈ crit) (hq : q ∈ crit) {ℓ : ℕ} (hkp : (D.chart p hp).k = ℓ)
    (hkq : (D.chart q hq).k = ℓ + 1) (h6 : 6 ≤ n) (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n)
    {ε c : ℝ} (hv : D.sardValid ε p hq hp) (hc₁ : f p + ε < c) (hc₂ : c < f q - ε)
    {x₁ x₂ : M} {r : ℝ} (hr : 0 < r) (hr4 : r < 1 / 4)
    {N : Set (Fin 2 → ℝ)} {ψ₀ : (Fin 2 → ℝ) → M} (hN : whitneyBand r ⊆ N)
    (hcol : D.IsWhitneyCollar c hp hq ε x₁ x₂ N ψ₀) {W₁ N' : Set (Fin 2 → ℝ)}
    {ψ₁ : (Fin 2 → ℝ) → M} (hW₁ : IsOpen W₁) (hHW₁ : whitneyHalf ⊆ W₁)
    (hψ₁ : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ ψ₁ W₁) (hψ₁c : ∀ y ∈ W₁, f (ψ₁ y) = c)
    (hN'o : IsOpen N') (hN' : whitneyBand (r / 4) ⊆ N') (hN'N : N' ⊆ N ∩ W₁)
    (hψ₁ψ₀ : ∀ y ∈ N', ψ₁ y = ψ₀ y)
    (havoidL : ℓ + 3 = n → ∀ y ∈ whitneyHalf, y ∉ whitneyBand (r / 4) →
      ψ₁ y ∉ D.leftSphere q hq ε c)
    (havoidR : ℓ = 2 → ∀ y ∈ whitneyHalf, y ∉ whitneyBand (r / 4) →
      ψ₁ y ∉ D.rightSphere p hp ε c) :
    ∃ (W₂ N'' : Set (Fin 2 → ℝ)) (ψ : (Fin 2 → ℝ) → M), IsOpen W₂ ∧ whitneyHalf ⊆ W₂ ∧
      ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ ψ W₂ ∧ (∀ y ∈ W₂, f (ψ y) = c) ∧
      IsOpen N'' ∧ whitneyBand (r / 8) ⊆ N'' ∧ N'' ⊆ N ∩ W₂ ∧ (∀ y ∈ N'', ψ y = ψ₀ y) ∧
      (∀ y ∈ whitneyHalf, Function.Injective (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I ψ y)) ∧
      InjOn ψ whitneyHalf ∧
      ∀ y ∈ whitneyHalf, y ∉ whitneyBand (r / 8) →
        ψ y ∉ D.leftSphere q hq ε c ∧ ψ y ∉ D.rightSphere p hp ε c := by
  classical
  have _hNr : whitneyBand r ⊆ N := hN
  have hε : 0 < ε := hv.1
  have hRq : 2 * ε < (D.chart q hq).R ^ 2 := by
    have h1 := (D.hrm q hq).2
    have h2 := D.rm_pos q hq
    have h3 := hv.2.2.2.2.1
    nlinarith
  have hRp : 2 * ε < (D.chart p hp).R ^ 2 := by
    have h1 := (D.hrm p hp).2
    have h2 := D.rm_pos p hp
    have h3 := hv.2.2.2.1
    nlinarith
  set SL := D.leftSphere q hq ε c with hSL
  set SR := D.rightSphere p hp ε c with hSR
  have hSLc : IsClosed SL := (D.isCompact_leftSphere q hq hRq.le c).isClosed
  have hSRc : IsClosed SR := (D.isCompact_rightSphere p hp hRp.le c).isClosed
  have hnc : Continuous (fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2) := by fun_prop
  have h1c : Continuous (fun y : Fin 2 → ℝ => y 1) := continuous_apply 1
  have hHcl : IsClosed whitneyHalf :=
    (isClosed_le hnc continuous_const).inter (isClosed_le continuous_const h1c)
  have hHc : IsCompact whitneyHalf := by
    refine Metric.isCompact_of_isClosed_isBounded hHcl
      ((Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset ?_)
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    have h0 := sq_nonneg (y 0)
    have h1 := sq_nonneg (y 1)
    have hy1 := hy.1
    rw [Fin.forall_fin_two, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨(sq_le_one_iff_abs_le_one _).1 (by linarith),
      (sq_le_one_iff_abs_le_one _).1 (by linarith)⟩
  have hBcl : ∀ s : ℝ, IsClosed (whitneyBand s) := by
    intro s
    exact hHcl.inter ((isClosed_le h1c continuous_const).union (isClosed_le continuous_const hnc))
  have hBH : ∀ s : ℝ, whitneyBand s ⊆ whitneyHalf := fun s y hy => hy.1
  set Q : Set (Fin 2 → ℝ) := whitneyBand (r / 4) with hQdef
  set K : Set (Fin 2 → ℝ) :=
    whitneyHalf ∩ {y | r / 4 ≤ y 1 ∧ y 0 ^ 2 + y 1 ^ 2 ≤ (1 - r / 4) ^ 2} with hKdef
  set U : Set (Fin 2 → ℝ) :=
    W₁ ∩ {y | r / 6 < y 1 ∧ y 0 ^ 2 + y 1 ^ 2 < (1 - r / 6) ^ 2} with hUdef
  have hQc : IsCompact Q := hHc.of_isClosed_subset (hBcl _) (hBH _)
  have hKcl : IsClosed K :=
    hHcl.inter ((isClosed_le continuous_const h1c).inter (isClosed_le hnc continuous_const))
  have hKc : IsCompact K := hHc.of_isClosed_subset hKcl inter_subset_left
  have hUo : IsOpen U :=
    hW₁.inter ((isOpen_lt continuous_const h1c).inter (isOpen_lt hnc continuous_const))
  have hKU : K ⊆ U := by
    rintro y ⟨hyH, hy1, hy2⟩
    refine ⟨hHW₁ hyH, by linarith, ?_⟩
    have : (1 - r / 4) ^ 2 < (1 - r / 6) ^ 2 := by nlinarith
    linarith
  have hUW : U ⊆ W₁ := inter_subset_left
  have hHQK : whitneyHalf ⊆ Q ∪ K := by
    intro y hy
    by_cases h : y 1 ≤ r / 4 ∨ (1 - r / 4) ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2
    · exact Or.inl ⟨hy, h⟩
    · rw [not_or, not_le, not_le] at h
      exact Or.inr ⟨hy, h.1.le, h.2.le⟩
  have hQW : Q ⊆ W₁ := fun y hy => hHW₁ hy.1
  have hemb : isInjImmersionOn I ψ₁ Q := by
    refine ⟨fun y hy => ?_, fun y hy y' hy' hyy => ?_⟩
    · have hyN' : y ∈ N' := hN' hy
      have hev : ψ₁ =ᶠ[𝓝 y] ψ₀ :=
        Filter.eventually_of_mem (hN'o.mem_nhds hyN') fun z hz => hψ₁ψ₀ z hz
      rw [hev.mfderiv_eq]
      exact (tangentSpaceCast I (ψ₀ y) (ψ₁ y)).injective.comp
        (hcol.immersion y (hN'N hyN').1)
    · have h1 := hψ₁ψ₀ y (hN' hy)
      have h2 := hψ₁ψ₀ y' (hN' hy')
      exact hcol.inj (hN'N (hN' hy)).1 (hN'N (hN' hy')).1 (by rw [← h1, ← h2, hyy])
  set T : Set M := (if ℓ + 4 ≤ n then SL else ∅) ∪ (if 3 ≤ ℓ then SR else ∅) with hTdef
  have hTc : IsClosed T := by
    refine IsClosed.union ?_ ?_
    · split_ifs
      · exact hSLc
      · exact isClosed_empty
    · split_ifs
      · exact hSRc
      · exact isClosed_empty
  have hthinL : IndexOnePartner.isThin I ℓ SL := by
    have h := D.isThin_leftSphere q hq hε hRq c
    rw [hkq, Nat.add_sub_cancel] at h
    exact h
  have hthinR : IndexOnePartner.isThin I (n - ℓ - 1) SR := by
    have h := D.isThin_rightSphere p hp hε hRp c
    rw [hkp] at h
    exact h
  have hthin0 : ∀ d : ℕ, IndexOnePartner.isThin I d (∅ : Set M) := by
    intro d
    refine ⟨Empty, inferInstance, fun _ => ∅, fun i => i.elim, fun i => i.elim,
      fun i => i.elim, ?_⟩
    exact empty_subset _
  have hT : IndexOnePartner.isThin I (n - 4) T := by
    have hA : IndexOnePartner.isThin I (n - 4) (if ℓ + 4 ≤ n then SL else ∅) := by
      split_ifs with h
      · have := IndexOnePartner.isThin_union_of_le (d := n - 4) (by omega) (by omega)
          hthinL hthinL
        rwa [union_self] at this
      · exact hthin0 _
    have hB : IndexOnePartner.isThin I (n - 4) (if 3 ≤ ℓ then SR else ∅) := by
      split_ifs with h
      · have := IndexOnePartner.isThin_union_of_le (d := n - 4) (by omega) (by omega)
          hthinR hthinR
        rwa [union_self] at this
      · exact hthin0 _
    exact IndexOnePartner.isThin_union_of_le le_rfl le_rfl hA hB
  have hd : n - 4 + 3 < n := by omega
  set S₂ : Set M := (if ℓ + 3 = n then SL else ∅) ∪ (if ℓ = 2 then SR else ∅) with hS₂def
  have hS₂c : IsClosed S₂ := by
    refine IsClosed.union ?_ ?_
    · split_ifs
      · exact hSLc
      · exact isClosed_empty
    · split_ifs
      · exact hSRc
      · exact isClosed_empty
  have hS₂sub : S₂ ⊆ SL ∪ SR := by
    refine union_subset_union ?_ ?_
    · split_ifs
      · exact subset_rfl
      · exact empty_subset _
    · split_ifs
      · exact subset_rfl
      · exact empty_subset _
  set K₂ : Set (Fin 2 → ℝ) :=
    whitneyHalf ∩ {y | r / 8 ≤ y 1 ∧ y 0 ^ 2 + y 1 ^ 2 ≤ (1 - r / 8) ^ 2} with hK₂def
  have hK₂cl : IsClosed K₂ :=
    hHcl.inter ((isClosed_le continuous_const h1c).inter (isClosed_le hnc continuous_const))
  set Kb : Set (Fin 2 → ℝ) := K₂ ∩ whitneyBand (r / 4) with hKbdef
  have hKbcl : IsClosed Kb := hK₂cl.inter (hBcl _)
  set 𝒪 : Set ((Fin 2 → ℝ) × M) :=
    {z | z.1 ∈ K₂ → z.2 ∉ S₂} ∩ {z | z.1 ∈ Kb → z.2 ∉ SL ∪ SR} with h𝒪def
  have h𝒪 : IsOpen 𝒪 := by
    have e1 : {z : (Fin 2 → ℝ) × M | z.1 ∈ K₂ → z.2 ∉ S₂} = (K₂ ×ˢ S₂)ᶜ := by
      ext z
      simp [mem_prod]
    have e2 : {z : (Fin 2 → ℝ) × M | z.1 ∈ Kb → z.2 ∉ SL ∪ SR} = (Kb ×ˢ (SL ∪ SR))ᶜ := by
      ext z
      exact ⟨fun h hz => h hz.1 hz.2, fun h h1 h2 => h ⟨h1, h2⟩⟩
    rw [h𝒪def, e1, e2]
    exact (hK₂cl.prod hS₂c).isOpen_compl.inter (hKbcl.prod (hSLc.union hSRc)).isOpen_compl
  have hKb_avoid : ∀ y ∈ Kb, ψ₁ y ∉ SL ∪ SR := by
    rintro y ⟨⟨hyH, hy1, hy2⟩, hyB⟩
    have hyN' : y ∈ N' := hN' hyB
    have hyN : y ∈ N := (hN'N hyN').1
    rw [hψ₁ψ₀ y hyN']
    rintro (hL | hR)
    · have := (hcol.memA y hyN).1 hL
      linarith
    · have := (hcol.memB y hyN).1 hR
      have : (1 - r / 8) ^ 2 < 1 := by nlinarith
      linarith
  have hgraph : ∀ y ∈ W₁, (y, ψ₁ y) ∈ 𝒪 := by
    intro y _
    refine ⟨fun hyK₂ => ?_, fun hyKb => hKb_avoid y hyKb⟩
    by_cases hyB : y ∈ whitneyBand (r / 4)
    · exact fun h => hKb_avoid y ⟨hyK₂, hyB⟩ (hS₂sub h)
    · rintro (hL | hR)
      · split_ifs at hL with h
        · exact havoidL h y hyK₂.1 hyB hL
        · exact hL
      · split_ifs at hR with h
        · exact havoidR h y hyK₂.1 hyB hR
        · exact hR
  have hreg : ∀ y ∈ W₁, ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f (ψ₁ y) := by
    intro y hy hcr
    have hfy : f (ψ₁ y) = c := hψ₁c y hy
    have hpI := D.f_mem_Ioo p hp
    have hqI := D.f_mem_Ioo q hq
    have hstrip : ψ₁ y ∈ f ⁻¹' Icc a b := by
      change f (ψ₁ y) ∈ Icc a b
      rw [hfy]
      exact ⟨by linarith [hpI.1], by linarith [hqI.2]⟩
    have hball : ∀ x hx, ψ₁ y ∉ (D.chart x hx).χ '' {z | morseNorm n z < (D.chart x hx).r₀} := by
      intro x hx
      exact hv.2.2.2.2.2.2 (ψ₁ y) (by rw [hfy]; exact ⟨hc₁.le, hc₂.le⟩) x hx
    have h1 := D.unit (ψ₁ y) hstrip hball
    unfold DifferentialGeometry.Topology.Morse.IsCriticalPointAt at hcr
    rw [hcr] at h1
    simp at h1
  obtain ⟨ψ, hψs, hψc, hψU, hψ𝒪, hψQK, hψT⟩ :=
    exists_whitney_generic_position h6 hf hW₁ hψ₁ hψ₁c hreg hQc hQW hemb hKc hUo hKU hUW hTc hT hd
      h𝒪 hgraph
  refine ⟨W₁, N' ∩ {y | y 1 < r / 6 ∨ (1 - r / 6) ^ 2 < y 0 ^ 2 + y 1 ^ 2}, ψ, hW₁, hHW₁, hψs,
    hψc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hN'o.inter ((isOpen_lt h1c continuous_const).union (isOpen_lt continuous_const hnc))
  · rintro y ⟨hyH, hy⟩
    have h48 : (1 - r / 4) ^ 2 ≤ (1 - r / 8) ^ 2 := by nlinarith
    have h68 : (1 - r / 6) ^ 2 < (1 - r / 8) ^ 2 := by nlinarith
    refine ⟨hN' ⟨hyH, ?_⟩, ?_⟩
    · rcases hy with hy | hy
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rcases hy with hy | hy
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
  · rintro y ⟨hy, _⟩
    exact hN'N hy
  · rintro y ⟨hy, hy'⟩
    have hyU : y ∉ U := by
      rintro ⟨_, h1, h2⟩
      rcases hy' with h | h <;> linarith
    rw [hψU y hyU, hψ₁ψ₀ y hy]
  · intro y hy
    exact hψQK.1 y (hHQK hy)
  · exact hψQK.2.mono hHQK
  · intro y hyH hyB
    have hyB' : ¬ (y 1 ≤ r / 8 ∨ (1 - r / 8) ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2) := fun h => hyB ⟨hyH, h⟩
    rw [not_or, not_le, not_le] at hyB'
    have hyK₂ : y ∈ K₂ := ⟨hyH, hyB'.1.le, hyB'.2.le⟩
    have hg := hψ𝒪 y (hHW₁ hyH)
    by_cases hy4 : y ∈ whitneyBand (r / 4)
    · have := hg.2 ⟨hyK₂, hy4⟩
      exact ⟨fun h => this (Or.inl h), fun h => this (Or.inr h)⟩
    · have hy4' : ¬ (y 1 ≤ r / 4 ∨ (1 - r / 4) ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2) :=
        fun h => hy4 ⟨hyH, h⟩
      rw [not_or, not_le, not_le] at hy4'
      have hyK : y ∈ K := ⟨hyH, hy4'.1.le, hy4'.2.le⟩
      have hnT := hψT y hyK
      have hnS₂ := hg.1 hyK₂
      refine ⟨fun hL => ?_, fun hR => ?_⟩
      · by_cases h : ℓ + 4 ≤ n
        · exact hnT (Or.inl (by simpa [h] using hL))
        · have h' : ℓ + 3 = n := by omega
          exact hnS₂ (Or.inl (by simpa [h'] using hL))
      · by_cases h : 3 ≤ ℓ
        · exact hnT (Or.inr (by simpa [h] using hR))
        · have h' : ℓ = 2 := by omega
          exact hnS₂ (Or.inr (by simpa [h'] using hR))


theorem whitneyDisc_of_embedding (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {p q : M} (hp : p ∈ crit) (hq : q ∈ crit) {ε c : ℝ} (hv : D.sardValid ε p hq hp)
    {x₁ x₂ : M} {r : ℝ} (hr : 0 < r) (hr4 : r < 1 / 4) {N : Set (Fin 2 → ℝ)}
    {ψ₀ : (Fin 2 → ℝ) → M} (hN : whitneyBand r ⊆ N)
    (hcol : D.IsWhitneyCollar c hp hq ε x₁ x₂ N ψ₀) {W₂ N'' : Set (Fin 2 → ℝ)}
    {ψ : (Fin 2 → ℝ) → M} (hW₂ : IsOpen W₂) (hHW₂ : whitneyHalf ⊆ W₂)
    (hψ : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ ψ W₂) (hψc : ∀ y ∈ W₂, f (ψ y) = c)
    (hN''o : IsOpen N'') (hN'' : whitneyBand (r / 8) ⊆ N'') (hN''N : N'' ⊆ N ∩ W₂)
    (hψψ₀ : ∀ y ∈ N'', ψ y = ψ₀ y)
    (himm : ∀ y ∈ whitneyHalf, Function.Injective (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I ψ y))
    (hinj : InjOn ψ whitneyHalf)
    (havoid : ∀ y ∈ whitneyHalf, y ∉ whitneyBand (r / 8) →
      ψ y ∉ D.leftSphere q hq ε c ∧ ψ y ∉ D.rightSphere p hp ε c) :
    Nonempty (D.WhitneyDisc c hp hq ε x₁ x₂) := by
  classical
  have _hf := hf
  have _hv := hv
  have _hN := hN
  have _hW₂ := hW₂
  set K : Set (Fin 2 → ℝ) := whitneyHalf \ N'' with hKdef
  have hHc : IsCompact whitneyHalf := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have h1 : IsClosed {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≤ 1} :=
        isClosed_le (by fun_prop) continuous_const
      have h2 : IsClosed {y : Fin 2 → ℝ | 0 ≤ y 1} := isClosed_le continuous_const (by fun_prop)
      exact h1.inter h2
    · refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset ?_
      intro y hy
      obtain ⟨hy1, hy2⟩ := hy
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs, abs_le]
      fin_cases i
      · simp only [Fin.zero_eta]
        constructor <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      · simp only [Fin.mk_one]
        constructor <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  have hKc : IsCompact K := hHc.diff hN''o
  have hψcont : ContinuousOn ψ W₂ := hψ.continuousOn
  have hψKc : IsClosed (ψ '' K) :=
    (hKc.image_of_continuousOn (hψcont.mono (fun y hy => hHW₂ hy.1))).isClosed
  have hoff : ∀ y ∈ whitneyHalf, y ∉ whitneyBand (r / 8) →
      y 0 ^ 2 + y 1 ^ 2 < 1 ∧ 0 < y 1 := by
    intro y hy hyb
    have h' : ¬ (y 1 ≤ r / 8 ∨ (1 - r / 8) ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2) := fun h => hyb ⟨hy, h⟩
    simp only [not_or, not_le] at h'
    obtain ⟨ha, hb⟩ := h'
    refine ⟨?_, by linarith⟩
    have : (1 - r / 8) ^ 2 ≤ 1 := by nlinarith
    linarith
  set A : Set (Fin 2 → ℝ) := N'' ∩ ψ ⁻¹' (ψ '' K)ᶜ with hAdef
  set B : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 < 1 ∧ 0 < y 1} with hBdef
  have hAo : IsOpen A :=
    (hψcont.mono (fun y hy => (hN''N hy).2)).isOpen_inter_preimage hN''o hψKc.isOpen_compl
  have hBo : IsOpen B := by
    have h1 : IsOpen {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    have h2 : IsOpen {y : Fin 2 → ℝ | 0 < y 1} := isOpen_lt continuous_const (by fun_prop)
    exact h1.inter h2
  have hBH : B ⊆ whitneyHalf := fun y hy => ⟨hy.1.le, hy.2.le⟩
  have hAN : A ⊆ N'' := fun y hy => hy.1
  set W : Set (Fin 2 → ℝ) := A ∪ B with hWdef
  have hWo : IsOpen W := hAo.union hBo
  have hHW : whitneyHalf ⊆ W := by
    intro y hy
    by_cases hyN : y ∈ N''
    · left
      refine ⟨hyN, ?_⟩
      rintro ⟨y', hy'K, hyy'⟩
      have : y' = y := hinj hy'K.1 hy hyy'
      exact hy'K.2 (this ▸ hyN)
    · right
      exact hoff y hy (fun hb => hyN (hN'' hb))
  have hWW₂ : W ⊆ W₂ := by
    rintro y (hy | hy)
    · exact (hN''N hy.1).2
    · exact hHW₂ (hBH hy)
  have hWoff : ∀ y ∈ W, y ∉ N'' → y ∈ B := by
    rintro y (hy | hy) hyN
    · exact absurd hy.1 hyN
    · exact hy
  have hWoffBand : ∀ y ∈ W, y ∉ N'' → y ∉ whitneyBand (r / 8) :=
    fun y _ hyN hb => hyN (hN'' hb)
  have hev : ∀ y ∈ N'', ψ =ᶠ[𝓝 y] ψ₀ := fun y hy =>
    Filter.eventually_of_mem (hN''o.mem_nhds hy) hψψ₀
  have hcorner : ∀ σ : ℝ, σ ^ 2 = 1 → ψ ![σ, 0] = ψ₀ ![σ, 0] := by
    intro σ hσ
    apply hψψ₀
    apply hN''
    refine ⟨⟨?_, ?_⟩, Or.inl ?_⟩
    · simp [hσ]
    · simp
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      positivity
  refine ⟨{
    W := W
    isOpen_W := hWo
    half_subset := hHW
    ψ := ψ
    smooth := hψ.mono hWW₂
    immersion := ?_
    inj := ?_
    level := fun y hy => hψc y (hWW₂ hy)
    memA := ?_
    memB := ?_
    transA := ?_
    transB := ?_
    corner₁ := ?_
    corner₂ := ?_ }⟩
  · intro y hy
    by_cases hyN : y ∈ N''
    · have hEq := Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, Fin 2 → ℝ)) (I' := I) (hev y hyN)
      intro u v huv
      rw [hEq] at huv
      exact hcol.immersion y (hN''N hyN).1 huv
    · exact himm y (hBH (hWoff y hy hyN))
  · intro y hy y' hy' hyy'
    by_cases hyH : y ∈ whitneyHalf
    · by_cases hy'H : y' ∈ whitneyHalf
      · exact hinj hyH hy'H hyy'
      · have hy'N : y' ∈ N'' := by
          by_contra hy'N
          exact hy'H (hBH (hWoff y' hy' hy'N))
        by_cases hyN : y ∈ N''
        · have := hcol.inj (hN''N hyN).1 (hN''N hy'N).1
            (by rw [← hψψ₀ y hyN, ← hψψ₀ y' hy'N]; exact hyy')
          exact this
        · rcases hy' with hy'A | hy'B
          · exact absurd ⟨y, ⟨hyH, hyN⟩, hyy'⟩ hy'A.2
          · exact absurd (hBH hy'B) hy'H
    · have hyN : y ∈ N'' := by
        by_contra hyN
        exact hyH (hBH (hWoff y hy hyN))
      by_cases hy'N : y' ∈ N''
      · exact hcol.inj (hN''N hyN).1 (hN''N hy'N).1
          (by rw [← hψψ₀ y hyN, ← hψψ₀ y' hy'N]; exact hyy')
      · have hy'H : y' ∈ whitneyHalf := hBH (hWoff y' hy' hy'N)
        rcases hy with hyA | hyB
        · exact absurd ⟨y', ⟨hy'H, hy'N⟩, hyy'.symm⟩ hyA.2
        · exact absurd (hBH hyB) hyH
  · intro y hy
    by_cases hyN : y ∈ N''
    · rw [hψψ₀ y hyN]
      exact hcol.memA y (hN''N hyN).1
    · have hyB := hWoff y hy hyN
      have hav := havoid y (hBH hyB) (hWoffBand y hy hyN)
      constructor
      · intro h; exact absurd h hav.1
      · intro h; exact absurd h (ne_of_gt hyB.2)
  · intro y hy
    by_cases hyN : y ∈ N''
    · rw [hψψ₀ y hyN]
      exact hcol.memB y (hN''N hyN).1
    · have hyB := hWoff y hy hyN
      have hav := havoid y (hBH hyB) (hWoffBand y hy hyN)
      constructor
      · intro h; exact absurd h hav.2
      · intro h; exact absurd h (ne_of_lt hyB.1)
  · intro y hy hy1
    have hyN : y ∈ N'' := by
      by_contra hyN
      have := (hWoff y hy hyN).2
      linarith
    have hEq : (fun y => D.leftCoord q hq ε (ψ y)) =ᶠ[𝓝 y]
        (fun y => D.leftCoord q hq ε (ψ₀ y)) :=
      (hev y hyN).mono (fun z hz => by simp only [hz])
    rw [hEq.fderiv_eq]
    exact hcol.transA y (hN''N hyN).1 hy1
  · intro y hy hy1
    have hyN : y ∈ N'' := by
      by_contra hyN
      have := (hWoff y hy hyN).1
      linarith
    have hEq : (fun y => D.rightCoord p hp ε (ψ y)) =ᶠ[𝓝 y]
        (fun y => D.rightCoord p hp ε (ψ₀ y)) :=
      (hev y hyN).mono (fun z hz => by simp only [hz])
    rw [hEq.fderiv_eq]
    exact hcol.transB y (hN''N hyN).1 hy1
  · rw [hcorner (-1) (by norm_num)]
    exact hcol.corner₁
  · rw [hcorner 1 (by norm_num)]
    exact hcol.corner₂


end GradientLikeStrip

end DifferentialGeometry.Topology
end

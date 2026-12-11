module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.TietzeExtension
public import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.Defs
public import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleLevels
public import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.FrameExtension

@[expose] public section

set_option autoImplicit false

open Set Filter
open DifferentialGeometry.Topology.Morse.Attachment.ModelCell (morseNorm morseNormalForm negPart posPart
  recombine)
open scoped Manifold ContDiff _root_.Topology

noncomputable section

namespace DifferentialGeometry.Topology
variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

def whitneyBdry : Set (Fin 2 → ℝ) := whitneyHalf ∩ {y | y 1 = 0 ∨ y 0 ^ 2 + y 1 ^ 2 = 1}

theorem exists_normalFrame_boundary {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓm : ℓ + 2 ≤ m)
    {T : (Fin 2 → ℝ) → Fin 2 → (Fin m → ℝ)} {SL : (Fin 2 → ℝ) → Fin ℓ → (Fin m → ℝ)}
    {SR : (Fin 2 → ℝ) → Fin (m - ℓ) → (Fin m → ℝ)} (hW : IsWhitneyFrame hℓ hℓm T SL SR) :
    ∃ Fb : (Fin 2 → ℝ) → Fin (m - 2) → (Fin m → ℝ), ContinuousOn Fb whitneyBdry ∧
      (∀ y ∈ whitneyBdry, LinearIndependent ℝ (Fin.append (T y) (Fb y))) ∧
      (∀ y ∈ whitneyHalf, y 1 = 0 → ∀ (j : Fin (m - 2)) (hj : (j : ℕ) + 1 < ℓ),
        Fb y j = SL y ⟨(j : ℕ) + 1, hj⟩) ∧
      ∀ y ∈ whitneyHalf, y 0 ^ 2 + y 1 ^ 2 = 1 → ∀ j : Fin (m - 2), ℓ ≤ (j : ℕ) + 1 →
        Fb y j = SR y ⟨(j : ℕ) + 2 - ℓ, by have := j.isLt; omega⟩ := by
  classical
  obtain ⟨contT, indT, contL, contR, indL, headL, indR, headR, hsign, hdetne⟩ := hW
  set K1 : Set (Fin 1 → ℝ) := Icc (fun _ => -1) (fun _ => 1) with hK1def
  have hK1 : IsCompact K1 := isCompact_Icc
  have hK1c : Convex ℝ K1 := convex_Icc _ _
  have hpath : ∀ (S : Set (Fin m)) (Q : (Fin 1 → ℝ) → Fin m → Fin m → ℝ), ContinuousOn Q K1 →
      (∀ y ∈ K1, LinearIndependent ℝ (fun j : {j // j ∉ S} => Q y j)) →
      ∀ Q₀ Q₁ : Fin m → Fin m → ℝ, (∀ j, j ∉ S → Q₀ j = Q (fun _ => -1) j) →
      (∀ j, j ∉ S → Q₁ j = Q (fun _ => 1) j) →
      0 < (Matrix.of Q₀).det * (Matrix.of Q₁).det →
      ∃ N : (Fin 1 → ℝ) → Fin m → Fin m → ℝ, ContinuousOn N K1 ∧ N (fun _ => -1) = Q₀ ∧
        N (fun _ => 1) = Q₁ ∧ (∀ y ∈ K1, ∀ j, j ∉ S → N y j = Q y j) ∧
        ∀ y ∈ K1, LinearIndependent ℝ (N y) := by
    intro S Q hQc hQi Q₀ Q₁ hQ₀ hQ₁ hdet
    let Bm : (Fin 1 → ℝ) → Matrix {j // j ∉ S} (Fin m) ℝ := fun y => Matrix.of fun i => Q y i
    let G : (Fin 1 → ℝ) → Matrix {j // j ∉ S} {j // j ∉ S} ℝ := fun y => Bm y * (Bm y).transpose
    let Gi : (Fin 1 → ℝ) → Matrix {j // j ∉ S} {j // j ∉ S} ℝ :=
      fun y => (G y).det⁻¹ • (G y).adjugate
    let Pm : (Fin 1 → ℝ) → Matrix (Fin m) (Fin m) ℝ := fun y => 1 - (Bm y).transpose * (Gi y * Bm y)
    have hBsum : ∀ y (g : {j // j ∉ S} → ℝ), Matrix.mulVec (Bm y).transpose g = ∑ i, g i • Q y i := by
      intro y g
      funext k
      simp [Bm, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    have hGdet : ∀ y ∈ K1, (G y).det ≠ 0 := by
      intro y hy h0
      obtain ⟨g, hg0, hg⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      have h1 : Matrix.mulVec (Bm y).transpose g = 0 := by
        have h2 : (Matrix.mulVec (Bm y).transpose g) ⬝ᵥ (Matrix.mulVec (Bm y).transpose g) = 0 := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
          have : Matrix.mulVec (G y) g = 0 := hg
          simp only [G] at this
          rw [this, zero_dotProduct]
        exact dotProduct_self_eq_zero.1 h2
      rw [hBsum] at h1
      exact hg0 (funext (Fintype.linearIndependent_iff.1 (hQi y hy) g h1))
    have hGGi : ∀ y ∈ K1, G y * Gi y = 1 := by
      intro y hy
      simp only [Gi, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ (hGdet y hy),
        one_smul]
    have hGiG : ∀ y ∈ K1, Gi y * G y = 1 := by
      intro y hy
      simp only [Gi, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ (hGdet y hy),
        one_smul]
    have hBP : ∀ y ∈ K1, Bm y * Pm y = 0 := by
      intro y hy
      simp only [Pm, Matrix.mul_sub, Matrix.mul_one]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
      change Bm y - G y * Gi y * Bm y = 0
      rw [hGGi y hy, Matrix.one_mul, sub_self]
    have hPB : ∀ y ∈ K1, Pm y * (Bm y).transpose = 0 := by
      intro y hy
      simp only [Pm, Matrix.sub_mul, Matrix.one_mul]
      rw [Matrix.mul_assoc, Matrix.mul_assoc]
      change (Bm y).transpose - (Bm y).transpose * (Gi y * G y) = 0
      rw [hGiG y hy, Matrix.mul_one, sub_self]
    have hPP : ∀ y ∈ K1, Pm y * Pm y = Pm y := by
      intro y hy
      conv_lhs => rw [show Pm y * Pm y = Pm y - (Bm y).transpose * (Gi y * (Bm y * Pm y)) by
        simp only [Pm, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]]
      rw [hBP y hy, Matrix.mul_zero, Matrix.mul_zero, sub_zero]
    have hQr : Continuous (fun y : K1 => Q y) := hQc.domRestrict
    have hBc : Continuous (fun y : K1 => Bm y) :=
      continuous_pi fun i => continuous_pi fun k =>
        (continuous_apply k).comp ((continuous_apply (i : Fin m)).comp hQr)
    have hGc : Continuous (fun y : K1 => G y) := hBc.matrix_mul hBc.matrix_transpose
    have hGic : Continuous (fun y : K1 => Gi y) :=
      (hGc.matrix_det.inv₀ (fun y => hGdet y y.2)).smul hGc.matrix_adjugate
    have hPmc : Continuous (fun y : K1 => Pm y) :=
      continuous_const.sub (hBc.matrix_transpose.matrix_mul (hGic.matrix_mul hBc))
    let P : (Fin 1 → ℝ) → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := fun y =>
      LinearMap.toContinuousLinearMap (Matrix.toLin' (Pm y))
    have hPapp : ∀ y v, P y v = Matrix.mulVec (Pm y) v := fun y v => rfl
    have hPc : ContinuousOn P K1 := by
      rw [continuousOn_clm_apply]
      intro v
      simp only [hPapp]
      exact continuousOn_iff_continuous_domRestrict.2 (hPmc.matrix_mulVec continuous_const)
    have hPidem : ∀ y ∈ K1, (P y).comp (P y) = P y := by
      intro y hy
      ext1 v
      rw [ContinuousLinearMap.comp_apply, hPapp, hPapp, Matrix.mulVec_mulVec, hPP y hy]
    have hcard : Fintype.card {j // j ∉ S} + Fintype.card {j // j ∈ S} = m := by
      have h1 := Fintype.card_subtype_compl (fun j : Fin m => j ∈ S)
      have h2 := Fintype.card_subtype_le (fun j : Fin m => j ∈ S)
      simp only [Fintype.card_fin] at h1 h2
      omega
    have hPrank : ∀ y ∈ K1, Module.finrank ℝ
        (LinearMap.range (P y : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))) = Fintype.card {j // j ∈ S} := by
      intro y hy
      have hcoe : (P y : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) = Matrix.toLin' (Pm y) := rfl
      have hker : LinearMap.ker (Matrix.toLin' (Pm y)) =
          LinearMap.range (Matrix.toLin' (Bm y).transpose) := by
        ext v
        rw [LinearMap.mem_ker, LinearMap.mem_range, Matrix.toLin'_apply]
        constructor
        · intro hv
          refine ⟨Matrix.mulVec (Gi y) (Matrix.mulVec (Bm y) v), ?_⟩
          rw [Matrix.toLin'_apply]
          have h : Matrix.mulVec (Pm y) v = v - Matrix.mulVec
              ((Bm y).transpose) (Matrix.mulVec (Gi y) (Matrix.mulVec (Bm y) v)) := by
            simp only [Pm, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
          rw [hv] at h
          exact (sub_eq_zero.1 h.symm).symm
        · rintro ⟨c, rfl⟩
          rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hPB y hy, Matrix.zero_mulVec]
      have hinj : Function.Injective (Matrix.toLin' (Bm y).transpose) := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro c hc
        rw [Matrix.toLin'_apply] at hc
        have h1 : Matrix.mulVec (G y) c = 0 := by
          simp only [G]
          rw [← Matrix.mulVec_mulVec, hc, Matrix.mulVec_zero]
        have h2 := congrArg (Matrix.mulVec (Gi y)) h1
        rwa [Matrix.mulVec_mulVec, hGiG y hy, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
      have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (Pm y))
      rw [hker, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
        Module.finrank_fin_fun] at h
      rw [hcoe]
      omega
    obtain ⟨E, hEc, hE⟩ := exists_frame_of_projections hK1 hK1c P hPc hPidem hPrank
    have hK1mem : ∀ y : Fin 1 → ℝ, y ∈ K1 ↔ y 0 ∈ Icc (-1 : ℝ) 1 := by
      intro y
      simp only [hK1def, mem_Icc, Pi.le_def, Fin.forall_fin_one]
    have hy₀ : (fun _ : Fin 1 => (-1 : ℝ)) ∈ K1 := (hK1mem _).2 ⟨le_rfl, by norm_num⟩
    have hy₁ : (fun _ : Fin 1 => (1 : ℝ)) ∈ K1 := (hK1mem _).2 ⟨by norm_num, le_rfl⟩
    set eS := Fintype.equivFin {j // j ∈ S} with heS
    let Eh : (Fin 1 → ℝ) → Fin m → Fin m → ℝ := fun y j =>
      if h : j ∈ S then E y (eS ⟨j, h⟩) else Q y j
    have hEperp : ∀ y ∈ K1, ∀ k, Matrix.mulVec (Bm y) (E y k) = 0 := by
      intro y hy k
      obtain ⟨v, hv⟩ := LinearMap.mem_range.1 ((hE y hy).2 k)
      rw [← hv]
      change Matrix.mulVec (Bm y) (Matrix.mulVec (Pm y) v) = 0
      rw [Matrix.mulVec_mulVec, hBP y hy, Matrix.zero_mulVec]
    have hEhi : ∀ y ∈ K1, LinearIndependent ℝ (Eh y) := by
      intro y hy
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [← Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ S)] at hc
      have h1 : ∑ i : {j // j ∈ S}, c i • Eh y i = ∑ i : {j // j ∈ S}, c i • E y (eS i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Eh, i.2, ↓reduceDIte]
      have h2 : ∑ i : {j // j ∉ S}, c i • Eh y i = ∑ i : {j // j ∉ S}, c i • Q y i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Eh, i.2, ↓reduceDIte]
      rw [h1, h2] at hc
      set u := ∑ i : {j // j ∉ S}, c i • Q y i with hu
      set w := ∑ i : {j // j ∈ S}, c i • E y (eS i) with hw
      have hBw : Matrix.mulVec (Bm y) w = 0 := by
        simp only [hw, Matrix.mulVec_sum, Matrix.mulVec_smul, hEperp y hy, smul_zero,
          Finset.sum_const_zero]
      have hu0 : u = 0 := by
        have huw : u = -w := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact hc
        have hBu : Matrix.mulVec (Bm y) u = 0 := by
          rw [huw, Matrix.mulVec_neg, hBw, neg_zero]
        have hu' : u = Matrix.mulVec (Bm y).transpose (fun i => c i) := by rw [hBsum]
        have h3 : u ⬝ᵥ u = 0 := by
          rw [show u ⬝ᵥ u = Matrix.mulVec (Bm y).transpose (fun i => c i) ⬝ᵥ u from by rw [← hu'],
            dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hBu,
            zero_dotProduct]
        exact dotProduct_self_eq_zero.1 h3
      have hcfix : ∀ i : {j // j ∉ S}, c i = 0 :=
        Fintype.linearIndependent_iff.1 (hQi y hy) (fun i => c i) hu0
      have hw0 : w = 0 := by rw [hu0, add_zero] at hc; exact hc
      have hcfree : ∀ i : {j // j ∈ S}, c i = 0 :=
        Fintype.linearIndependent_iff.1 ((hE y hy).1.comp eS eS.injective) (fun i => c i) hw0
      intro j
      by_cases hj : j ∈ S
      · exact hcfree ⟨j, hj⟩
      · exact hcfix ⟨j, hj⟩
    have hEhc : ContinuousOn Eh K1 := by
      refine continuousOn_pi.2 fun j => ?_
      by_cases hj : j ∈ S
      · simp only [Eh, hj, ↓reduceDIte]
        exact continuousOn_pi.1 hEc _
      · simp only [Eh, hj, ↓reduceDIte]
        exact continuousOn_pi.1 hQc j
    let dE : (Fin 1 → ℝ) → ℝ := fun y => (Matrix.of (Eh y)).det
    have hdEc : ContinuousOn dE K1 :=
      continuousOn_iff_continuous_domRestrict.2
        (Continuous.matrix_det (A := fun y : K1 => Matrix.of (Eh y)) hEhc.domRestrict)
    have hdE0 : ∀ y ∈ K1, dE y ≠ 0 := by
      intro y hy
      have hu : IsUnit (Matrix.of (Eh y)) := Matrix.linearIndependent_row_iff_isUnit.1 (hEhi y hy)
      exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
    have hdEpos : 0 < dE (fun _ => -1) * dE (fun _ => 1) := by
      let f : ℝ → ℝ := fun s => dE (fun _ => s)
      have hmap : ∀ s ∈ Icc (-1 : ℝ) 1, (fun _ : Fin 1 => s) ∈ K1 := fun s hs => (hK1mem _).2 hs
      have hf : ContinuousOn f (Icc (-1) 1) :=
        hdEc.comp (continuous_pi fun _ => continuous_id).continuousOn hmap
      have hf0 : ∀ s ∈ Icc (-1 : ℝ) 1, f s ≠ 0 := fun s hs => hdE0 _ (hmap s hs)
      rcases lt_or_gt_of_ne (hf0 (-1) ⟨le_rfl, by norm_num⟩) with h1 | h1 <;>
        rcases lt_or_gt_of_ne (hf0 1 ⟨by norm_num, le_rfl⟩) with h2 | h2
      · exact mul_pos_of_neg_of_neg h1 h2
      · exfalso
        obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (by norm_num) hf ⟨h1.le, h2.le⟩
        exact hf0 s hs hs0
      · exfalso
        obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' (by norm_num) hf ⟨h2.le, h1.le⟩
        exact hf0 s hs hs0
      · exact mul_pos h1 h2
    set E₀ : Matrix (Fin m) (Fin m) ℝ := Matrix.of (Eh (fun _ => -1)) with hE₀def
    set E₁ : Matrix (Fin m) (Fin m) ℝ := Matrix.of (Eh (fun _ => 1)) with hE₁def
    have hE₀u : IsUnit E₀.det := isUnit_iff_ne_zero.2 (hdE0 _ hy₀)
    have hE₁u : IsUnit E₁.det := isUnit_iff_ne_zero.2 (hdE0 _ hy₁)
    set W₀ : Matrix (Fin m) (Fin m) ℝ := Matrix.of Q₀ * E₀⁻¹ with hW₀def
    set W₁ : Matrix (Fin m) (Fin m) ℝ := Matrix.of Q₁ * E₁⁻¹ with hW₁def
    have hW₀E : W₀ * E₀ = Matrix.of Q₀ := by
      rw [hW₀def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hE₀u, Matrix.mul_one]
    have hW₁E : W₁ * E₁ = Matrix.of Q₁ := by
      rw [hW₁def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hE₁u, Matrix.mul_one]
    have hW₀fix : ∀ i, i ∉ S → ∀ j, W₀ i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
      intro i hi j
      have hrow : ∀ k, Matrix.of Q₀ i k = E₀ i k := by
        intro k
        simp [hE₀def, Eh, hi, hQ₀ i hi]
      have h : W₀ i j = (E₀ * E₀⁻¹) i j := by
        simp only [hW₀def, Matrix.mul_apply, hrow]
      rw [h, Matrix.mul_nonsing_inv _ hE₀u]
    have hW₁fix : ∀ i, i ∉ S → ∀ j, W₁ i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
      intro i hi j
      have hrow : ∀ k, Matrix.of Q₁ i k = E₁ i k := by
        intro k
        simp [hE₁def, Eh, hi, hQ₁ i hi]
      have h : W₁ i j = (E₁ * E₁⁻¹) i j := by
        simp only [hW₁def, Matrix.mul_apply, hrow]
      rw [h, Matrix.mul_nonsing_inv _ hE₁u]
    have hdetW : ∀ W : Matrix (Fin m) (Fin m) ℝ,
        (∀ i, i ∉ S → ∀ j, W i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j) →
        W.det = (W.toSquareBlockProp (fun j => j ∈ S)).det := by
      intro W hW
      rw [Matrix.twoBlockTriangular_det W (fun j => j ∈ S)]
      · have h1 : W.toSquareBlockProp (fun j => ¬ j ∈ S) = 1 := by
          ext i j
          rw [Matrix.toSquareBlockProp_def, Matrix.of_apply, hW i i.2, Matrix.one_apply,
            Matrix.one_apply]
          simp [Subtype.ext_iff]
        rw [h1, Matrix.det_one, mul_one]
      · intro i hi j hj
        rw [hW i hi, Matrix.one_apply_ne]
        rintro rfl
        exact hi hj
    set Y₀ := W₀.toSquareBlockProp (fun j => j ∈ S) with hY₀def
    set Y₁ := W₁.toSquareBlockProp (fun j => j ∈ S) with hY₁def
    have hY : 0 < Y₀.det * Y₁.det := by
      rw [← hdetW W₀ hW₀fix, ← hdetW W₁ hW₁fix]
      have h : W₀.det * W₁.det =
          ((Matrix.of Q₀).det * (Matrix.of Q₁).det) * (dE (fun _ => -1) * dE (fun _ => 1))⁻¹ := by
        simp only [hW₀def, hW₁def, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
          dE, hE₀def, hE₁def, mul_inv]
        ring
      rw [h]
      exact mul_pos hdet (inv_pos.2 hdEpos)
    have hjoinpos : ∀ Y₀ Y₁ : Matrix {j // j ∈ S} {j // j ∈ S} ℝ, 0 < Y₀.det → 0 < Y₁.det →
        ∃ Z : ℝ → Matrix {j // j ∈ S} {j // j ∈ S} ℝ, Continuous Z ∧ Z 0 = Y₀ ∧ Z 1 = Y₁ ∧
          ∀ t, 0 < (Z t).det := by
      intro Y₀ Y₁ h₀ h₁
      have hJ := joinedIn_det_pos (A := Y₀.submatrix eS.symm eS.symm)
        (B := Y₁.submatrix eS.symm eS.symm) (by rwa [Matrix.det_submatrix_equiv_self])
        (by rwa [Matrix.det_submatrix_equiv_self])
      refine ⟨fun t => (hJ.somePath.extend t).submatrix eS eS,
        hJ.somePath.continuous_extend.matrix_submatrix _ _, ?_, ?_, fun t => ?_⟩
      · simp only [Path.extend_zero, Matrix.submatrix_submatrix, Equiv.symm_comp_self,
          Matrix.submatrix_id_id]
      · simp only [Path.extend_one, Matrix.submatrix_submatrix, Equiv.symm_comp_self,
          Matrix.submatrix_id_id]
      · rw [Matrix.det_submatrix_equiv_self]
        exact hJ.somePath_mem _
    have hjoin : ∀ Y₀ Y₁ : Matrix {j // j ∈ S} {j // j ∈ S} ℝ, 0 < Y₀.det * Y₁.det →
        ∃ Z : ℝ → Matrix {j // j ∈ S} {j // j ∈ S} ℝ, Continuous Z ∧ Z 0 = Y₀ ∧ Z 1 = Y₁ ∧
          ∀ t, (Z t).det ≠ 0 := by
      intro Y₀ Y₁ h
      have hne : Y₀.det ≠ 0 := fun h0 => by rw [h0, zero_mul] at h; exact lt_irrefl _ h
      rcases lt_or_gt_of_ne hne with h0 | h0
      · have h1 : Y₁.det < 0 := by
          by_contra hc
          have hc' := not_lt.1 hc
          nlinarith
        obtain ⟨i₀⟩ : Nonempty {j // j ∈ S} := by
          by_contra hn
          rw [not_nonempty_iff] at hn
          rw [Matrix.det_isEmpty] at h0
          norm_num at h0
        let D : Matrix {j // j ∈ S} {j // j ∈ S} ℝ :=
          Matrix.diagonal fun i => if i = i₀ then -1 else 1
        have hDD : D * D = 1 := by
          simp only [D, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1
          funext i
          split_ifs <;> norm_num
        have hDdet : D.det = -1 := by
          simp [D, Matrix.det_diagonal, Finset.prod_ite_eq']
        obtain ⟨Z, hZc, hZ0, hZ1, hZd⟩ := hjoinpos (D * Y₀) (D * Y₁)
          (by rw [Matrix.det_mul, hDdet]; linarith) (by rw [Matrix.det_mul, hDdet]; linarith)
        refine ⟨fun t => D * Z t, continuous_const.matrix_mul hZc, ?_, ?_, fun t => ?_⟩
        · simp only [hZ0, ← Matrix.mul_assoc, hDD, Matrix.one_mul]
        · simp only [hZ1, ← Matrix.mul_assoc, hDD, Matrix.one_mul]
        · rw [Matrix.det_mul, hDdet]
          have := hZd t
          intro h'
          linarith
      · have h1 : 0 < Y₁.det := by
          by_contra hc
          have hc' := not_lt.1 hc
          nlinarith
        obtain ⟨Z, hZc, hZ0, hZ1, hZd⟩ := hjoinpos Y₀ Y₁ h0 h1
        exact ⟨Z, hZc, hZ0, hZ1, fun t => (hZd t).ne'⟩
    obtain ⟨Z, hZc, hZ0, hZ1, hZd⟩ := hjoin Y₀ Y₁ hY
    let W : ℝ → Matrix (Fin m) (Fin m) ℝ := fun t => Matrix.of fun i j =>
      if hi : i ∈ S then (if hj : j ∈ S then Z t ⟨i, hi⟩ ⟨j, hj⟩ else (1 - t) * W₀ i j + t * W₁ i j)
      else (1 : Matrix (Fin m) (Fin m) ℝ) i j
    have hWfix : ∀ t, ∀ i, i ∉ S → ∀ j, W t i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
      intro t i hi j
      simp [W, hi]
    have hWblock : ∀ t, (W t).toSquareBlockProp (fun j => j ∈ S) = Z t := by
      intro t
      ext i j
      simp [W, Matrix.toSquareBlockProp_def]
    have hWdet : ∀ t, (W t).det ≠ 0 := fun t => by
      rw [hdetW _ (hWfix t), hWblock]
      exact hZd t
    have hW0 : W 0 = W₀ := by
      ext i j
      by_cases hi : i ∈ S
      · by_cases hj : j ∈ S
        · simp [W, hi, hj, hZ0, hY₀def, Matrix.toSquareBlockProp_def]
        · simp [W, hi, hj]
      · simp [W, hi, hW₀fix i hi j]
    have hW1 : W 1 = W₁ := by
      ext i j
      by_cases hi : i ∈ S
      · by_cases hj : j ∈ S
        · simp [W, hi, hj, hZ1, hY₁def, Matrix.toSquareBlockProp_def]
        · simp [W, hi, hj]
      · simp [W, hi, hW₁fix i hi j]
    have hWc : Continuous W := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      by_cases hi : i ∈ S
      · by_cases hj : j ∈ S
        · simp only [W, Matrix.of_apply, hi, hj, ↓reduceDIte]
          exact (continuous_apply _).comp ((continuous_apply _).comp hZc)
        · simp only [W, Matrix.of_apply, hi, hj, ↓reduceDIte]
          fun_prop
      · simp only [W, Matrix.of_apply, hi, ↓reduceDIte]
        exact continuous_const
    let tp : (Fin 1 → ℝ) → ℝ := fun y => (y 0 + 1) / 2
    have htp : Continuous tp := by fun_prop
    refine ⟨fun y i j => (W (tp y) * Matrix.of (Eh y)) i j, ?_, ?_, ?_, ?_, ?_⟩
    · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
      simp only [Matrix.mul_apply, Matrix.of_apply]
      refine continuousOn_finsetSum _ fun k _ => ContinuousOn.mul ?_ ?_
      · exact (((continuous_apply k).comp ((continuous_apply i).comp hWc)).comp htp).continuousOn
      · exact continuousOn_pi.1 (continuousOn_pi.1 hEhc k) j
    · funext i j
      have h : tp (fun _ => -1) = 0 := by simp [tp]
      simp only [h, hW0]
      rw [← hE₀def, hW₀E]
      rfl
    · funext i j
      have h : tp (fun _ => 1) = 1 := by norm_num [tp]
      simp only [h, hW1]
      rw [← hE₁def, hW₁E]
      rfl
    · intro y hy j hj
      funext k
      change (W (tp y) * Matrix.of (Eh y)) j k = Q y j k
      have h : (W (tp y) * Matrix.of (Eh y)) j k = ((1 : Matrix (Fin m) (Fin m) ℝ) * Matrix.of (Eh y)) j k := by
        simp only [Matrix.mul_apply, hWfix _ j hj]
      rw [h, Matrix.one_mul]
      simp [Eh, hj]
    · intro y hy
      have hd : (W (tp y) * Matrix.of (Eh y)).det ≠ 0 := by
        rw [Matrix.det_mul]
        exact mul_ne_zero (hWdet _) (hdE0 y hy)
      exact Matrix.linearIndependent_row_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd))
  have hK1mem : ∀ y : Fin 1 → ℝ, y ∈ K1 ↔ y 0 ∈ Icc (-1 : ℝ) 1 := by
    intro y
    simp only [hK1def, mem_Icc, Pi.le_def, Fin.forall_fin_one]
  obtain ⟨cm, hcm⟩ : ∃ c : Fin 2 → ℝ, c = ![-1, 0] := ⟨_, rfl⟩
  obtain ⟨cp, hcp⟩ : ∃ c : Fin 2 → ℝ, c = ![1, 0] := ⟨_, rfl⟩
  rw [← hcm, ← hcp] at hsign
  rw [← hcm] at hdetne
  have hcm0 : cm 0 = -1 := by simp [hcm]
  have hcm1 : cm 1 = 0 := by simp [hcm]
  have hcp0 : cp 0 = 1 := by simp [hcp]
  have hcp1 : cp 1 = 0 := by simp [hcp]
  let pD : (Fin 1 → ℝ) → Fin 2 → ℝ := fun y => ![y 0, 0]
  let pC : (Fin 1 → ℝ) → Fin 2 → ℝ := fun y => ![y 0, Real.sqrt (1 - y 0 ^ 2)]
  have hpDc : Continuous pD := by fun_prop
  have hpCc : Continuous pC := by fun_prop
  have hsq : ∀ y ∈ K1, y 0 ^ 2 ≤ 1 := by
    intro y hy
    rw [hK1mem] at hy
    rw [sq_le_one_iff_abs_le_one, abs_le]
    exact hy
  have hpDK : ∀ y ∈ K1, pD y ∈ whitneyHalf ∧ pD y 1 = 0 := by
    intro y hy
    have := hsq y hy
    have e0 : pD y 0 = y 0 := by simp [pD]
    have e1 : pD y 1 = 0 := by simp [pD]
    refine ⟨⟨?_, ?_⟩, e1⟩
    · rw [e0, e1]; linarith
    · rw [e1]
  have hpCK : ∀ y ∈ K1, pC y ∈ whitneyHalf ∧ pC y 0 ^ 2 + pC y 1 ^ 2 = 1 := by
    intro y hy
    have h1 := hsq y hy
    have h2 : pC y 1 ^ 2 = 1 - y 0 ^ 2 := by
      simp only [pC, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact Real.sq_sqrt (by linarith)
    have h3 : pC y 0 = y 0 := by simp [pC]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h2, h3]; linarith
    · simp only [pC, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact Real.sqrt_nonneg _
    · rw [h2, h3]; ring
  have hpDm : pD (fun _ => -1) = cm := by
    funext i; fin_cases i <;> simp [pD, hcm]
  have hpDp : pD (fun _ => 1) = cp := by
    funext i; fin_cases i <;> simp [pD, hcp]
  have hpCm : pC (fun _ => -1) = cm := by
    funext i; fin_cases i <;> simp [pC, hcm]
  have hpCp : pC (fun _ => 1) = cp := by
    funext i; fin_cases i <;> simp [pC, hcp]
  let R : (Fin 2 → ℝ) → Fin m → Fin m → ℝ := fun c j =>
    if h : (j : ℕ) < ℓ then SL c ⟨j, h⟩ else SR c ⟨(j : ℕ) - ℓ, by have := j.isLt; omega⟩
  have hR : ∀ c, (Matrix.of (R c)).det = (blockMat (SL c) (SR c)).det := by
    intro c
    rw [← Matrix.det_transpose (blockMat (SL c) (SR c))]
    congr 1
    ext i j
    by_cases h : (i : ℕ) < ℓ <;> simp [R, blockMat, Matrix.transpose_apply, h]
  have hdetrow : ∀ (R₀ R' : Fin m → Fin m → ℝ) (i₀ : Fin m) (a : ℝ),
      (∀ i, i ≠ i₀ → R' i = R₀ i) → R' i₀ = a • R₀ i₀ →
      (Matrix.of R').det = a * (Matrix.of R₀).det := by
    intro R₀ R' i₀ a h1 h2
    have h : Matrix.of R' = (Matrix.of R₀).updateRow i₀ (a • (Matrix.of R₀) i₀) := by
      ext i k
      rw [Matrix.updateRow_apply]
      by_cases h : i = i₀
      · subst h
        simp [h2]
      · simp [h, h1 i h]
    rw [h, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  have hprod : 0 < -(blockMat (SL cm) (SR cm)).det * (blockMat (SL cp) (SR cp)).det := by
    set a := (blockMat (SL cm) (SR cm)).det
    set b := (blockMat (SL cp) (SR cp)).det
    rcases lt_or_gt_of_ne hdetne with ha | ha <;> rcases lt_trichotomy b 0 with hb | hb | hb
    · rw [sign_neg ha, sign_neg hb] at hsign; exact absurd hsign (by decide)
    · rw [sign_neg ha, hb, sign_zero] at hsign; exact absurd hsign (by decide)
    · nlinarith
    · nlinarith
    · rw [sign_pos ha, hb, sign_zero] at hsign; exact absurd hsign (by decide)
    · rw [sign_pos ha, sign_pos hb] at hsign; exact absurd hsign (by decide)
  have hcmH : cm ∈ whitneyHalf := by
    refine ⟨?_, ?_⟩ <;> simp [hcm0, hcm1]
  have hcpH : cp ∈ whitneyHalf := by
    refine ⟨?_, ?_⟩ <;> simp [hcp0, hcp1]
  let SD : Set (Fin m) := {j | ℓ < (j : ℕ)}
  let QD : (Fin 1 → ℝ) → Fin m → Fin m → ℝ := fun y j =>
    if h : (j : ℕ) < ℓ then SL (pD y) ⟨j, h⟩ else if (j : ℕ) = ℓ then T (pD y) 1 else 0
  let QDe : (Fin 2 → ℝ) → Fin m → Fin m → ℝ := fun c j =>
    if h : (j : ℕ) < ℓ then SL c ⟨j, h⟩ else if (j : ℕ) = ℓ then T c 1
      else SR c ⟨(j : ℕ) - ℓ, by have := j.isLt; omega⟩
  have hQDc : ContinuousOn QD K1 := by
    refine continuousOn_pi.2 fun j => ?_
    by_cases h : (j : ℕ) < ℓ
    · simp only [QD, h, ↓reduceDIte]
      exact continuousOn_pi.1 (contL.comp hpDc.continuousOn
        (fun y hy => ⟨(hpDK y hy).1, (hpDK y hy).2⟩)) ⟨j, h⟩
    · by_cases h' : (j : ℕ) = ℓ
      · simp only [QD, h, ↓reduceDIte]
        simp only [h', ↓reduceIte]
        exact continuousOn_pi.1 (contT.comp hpDc.continuousOn (fun y hy => (hpDK y hy).1)) 1
      · simp only [QD, h, ↓reduceDIte]
        simp only [h', ↓reduceIte]
        exact continuousOn_const
  have hQDi : ∀ y ∈ K1, LinearIndependent ℝ (fun j : {j // j ∉ SD} => QD y j) := by
    intro y hy
    have hp := hpDK y hy
    have hind := indL (pD y) hp.1 hp.2
    let φ : {j // j ∉ SD} → Fin (ℓ + 1) := fun j =>
      if h : ((j : Fin m) : ℕ) < ℓ then Fin.succ ⟨j, h⟩ else 0
    have hφ : Function.Injective φ := by
      intro a b hab
      have ha : ¬ ℓ < ((a : Fin m) : ℕ) := a.2
      have hb : ¬ ℓ < ((b : Fin m) : ℕ) := b.2
      simp only [φ] at hab
      apply Subtype.ext
      apply Fin.ext
      split_ifs at hab with h1 h2 h2
      · have := congrArg Fin.val hab
        simp at this
        omega
      · exact absurd hab (Fin.succ_ne_zero _)
      · exact absurd hab.symm (Fin.succ_ne_zero _)
      · omega
    have heq : (fun j : {j // j ∉ SD} => QD y j) =
        (Fin.cons (T (pD y) 1) (SL (pD y)) : Fin (ℓ + 1) → Fin m → ℝ) ∘ φ := by
      funext j
      have hj : ¬ ℓ < ((j : Fin m) : ℕ) := j.2
      by_cases h : ((j : Fin m) : ℕ) < ℓ
      · simp only [QD, φ, h, ↓reduceDIte, Function.comp_apply, Fin.cons_succ]
      · have h' : ((j : Fin m) : ℕ) = ℓ := by omega
        simp only [QD, φ, h, ↓reduceDIte, Function.comp_apply, Fin.cons_zero]
        simp only [h', ↓reduceIte]
    rw [heq]
    exact hind.comp φ hφ
  have hQD0 : ∀ j, j ∉ SD → QDe cm j = QD (fun _ => -1) j := by
    intro j hj
    have hj' : ¬ ℓ < (j : ℕ) := hj
    by_cases h : (j : ℕ) < ℓ
    · simp [QDe, QD, h, hpDm]
    · have h' : (j : ℕ) = ℓ := by omega
      simp [QDe, QD, h', hpDm]
  have hQD1 : ∀ j, j ∉ SD → QDe cp j = QD (fun _ => 1) j := by
    intro j hj
    have hj' : ¬ ℓ < (j : ℕ) := hj
    by_cases h : (j : ℕ) < ℓ
    · simp [QDe, QD, h, hpDp]
    · have h' : (j : ℕ) = ℓ := by omega
      simp [QDe, QD, h', hpDp]
  have hQDedet : ∀ c : Fin 2 → ℝ, c ∈ whitneyHalf → c 1 = 0 → c 0 ^ 2 = 1 →
      (Matrix.of (QDe c)).det = c 0 * (blockMat (SL c) (SR c)).det := by
    intro c hc hc1 hc0
    rw [← hR]
    refine hdetrow (R c) (QDe c) ⟨ℓ, by omega⟩ (c 0) (fun i hi => ?_) ?_
    · have hi' : (i : ℕ) ≠ ℓ := fun h => hi (Fin.ext h)
      by_cases h : (i : ℕ) < ℓ
      · simp [QDe, R, h]
      · simp [QDe, R, h, hi']
    · have hh := headR c hc (by rw [hc1]; linarith)
      have hl : ¬ ℓ < ℓ := lt_irrefl ℓ
      simp only [QDe, R, hl, ↓reduceDIte, ↓reduceIte, Nat.sub_self]
      rw [hh, hc1]
      funext k
      simp only [neg_zero, zero_smul, zero_add, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← sq, hc0, one_mul]
  have hDdet : 0 < (Matrix.of (QDe cm)).det * (Matrix.of (QDe cp)).det := by
    rw [hQDedet cm hcmH hcm1 (by rw [hcm0]; norm_num),
      hQDedet cp hcpH hcp1 (by rw [hcp0]; norm_num), hcm0, hcp0]
    linarith
  obtain ⟨ND, hNDc, hND0, hND1, hNDfix, hNDi⟩ :=
    hpath SD QD hQDc hQDi (QDe cm) (QDe cp) hQD0 hQD1 hDdet
  let SC : Set (Fin m) := {j | 0 < (j : ℕ) ∧ (j : ℕ) < ℓ}
  let ρ : (Fin 2 → ℝ) → Fin m → ℝ := fun c => c 0 • T c 0 + c 1 • T c 1
  let QC : (Fin 1 → ℝ) → Fin m → Fin m → ℝ := fun y j =>
    if (j : ℕ) = 0 then ρ (pC y)
      else if h : ℓ ≤ (j : ℕ) then SR (pC y) ⟨(j : ℕ) - ℓ, by have := j.isLt; omega⟩ else 0
  let QCe : (Fin 2 → ℝ) → Fin m → Fin m → ℝ := fun c j =>
    if (j : ℕ) = 0 then ρ c
      else if h : ℓ ≤ (j : ℕ) then SR c ⟨(j : ℕ) - ℓ, by have := j.isLt; omega⟩
        else SL c ⟨j, by omega⟩
  have hTC : ContinuousOn (fun y => T (pC y)) K1 :=
    contT.comp hpCc.continuousOn (fun y hy => (hpCK y hy).1)
  have hQCc : ContinuousOn QC K1 := by
    refine continuousOn_pi.2 fun j => ?_
    by_cases h : (j : ℕ) = 0
    · simp only [QC, h, ↓reduceIte, ρ]
      exact ((((continuous_apply 0).comp hpCc).continuousOn).smul (continuousOn_pi.1 hTC 0)).add
        ((((continuous_apply 1).comp hpCc).continuousOn).smul (continuousOn_pi.1 hTC 1))
    · by_cases h' : ℓ ≤ (j : ℕ)
      · simp only [QC, h, h', ↓reduceDIte, ↓reduceIte]
        exact continuousOn_pi.1 (contR.comp hpCc.continuousOn
          (fun y hy => ⟨(hpCK y hy).1, (hpCK y hy).2⟩)) _
      · simp only [QC, h, h', ↓reduceDIte, ↓reduceIte]
        exact continuousOn_const
  have hQCi : ∀ y ∈ K1, LinearIndependent ℝ (fun j : {j // j ∉ SC} => QC y j) := by
    intro y hy
    have hp := hpCK y hy
    have hind := indR (pC y) hp.1 hp.2
    let φ : {j // j ∉ SC} → Fin (m - ℓ + 1) := fun j =>
      if ((j : Fin m) : ℕ) = 0 then 0
        else Fin.succ ⟨((j : Fin m) : ℕ) - ℓ, by have := (j : Fin m).isLt; omega⟩
    have hφ : Function.Injective φ := by
      intro a b hab
      have ha : ¬ (0 < ((a : Fin m) : ℕ) ∧ ((a : Fin m) : ℕ) < ℓ) := a.2
      have hb : ¬ (0 < ((b : Fin m) : ℕ) ∧ ((b : Fin m) : ℕ) < ℓ) := b.2
      simp only [φ] at hab
      apply Subtype.ext
      apply Fin.ext
      split_ifs at hab with h1 h2 h2
      · omega
      · exact absurd hab.symm (Fin.succ_ne_zero _)
      · exact absurd hab (Fin.succ_ne_zero _)
      · have := congrArg Fin.val hab
        simp at this
        omega
    have heq : (fun j : {j // j ∉ SC} => QC y j) =
        (Fin.cons (pC y 0 • T (pC y) 0 + pC y 1 • T (pC y) 1) (SR (pC y)) :
          Fin (m - ℓ + 1) → Fin m → ℝ) ∘ φ := by
      funext j
      have hj : ¬ (0 < ((j : Fin m) : ℕ) ∧ ((j : Fin m) : ℕ) < ℓ) := j.2
      by_cases h : ((j : Fin m) : ℕ) = 0
      · simp only [QC, φ, h, ↓reduceIte, ρ, Function.comp_apply, Fin.cons_zero]
      · have h' : ℓ ≤ ((j : Fin m) : ℕ) := by omega
        simp only [QC, φ, h, h', ↓reduceIte, ↓reduceDIte, Function.comp_apply, Fin.cons_succ]
    rw [heq]
    exact hind.comp φ hφ
  have hQC0 : ∀ j, j ∉ SC → QCe cm j = QC (fun _ => -1) j := by
    intro j hj
    have hj' : ¬ (0 < (j : ℕ) ∧ (j : ℕ) < ℓ) := hj
    by_cases h : (j : ℕ) = 0
    · simp [QCe, QC, h, hpCm]
    · have h' : ℓ ≤ (j : ℕ) := by omega
      simp [QCe, QC, h, h', hpCm]
  have hQC1 : ∀ j, j ∉ SC → QCe cp j = QC (fun _ => 1) j := by
    intro j hj
    have hj' : ¬ (0 < (j : ℕ) ∧ (j : ℕ) < ℓ) := hj
    by_cases h : (j : ℕ) = 0
    · simp [QCe, QC, h, hpCp]
    · have h' : ℓ ≤ (j : ℕ) := by omega
      simp [QCe, QC, h, h', hpCp]
  have hQCedet : ∀ c : Fin 2 → ℝ, c ∈ whitneyHalf → c 1 = 0 →
      (Matrix.of (QCe c)).det = c 0 * (blockMat (SL c) (SR c)).det := by
    intro c hc hc1
    rw [← hR]
    refine hdetrow (R c) (QCe c) ⟨0, by omega⟩ (c 0) (fun i hi => ?_) ?_
    · have hi' : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      by_cases h : ℓ ≤ (i : ℕ)
      · have h2 : ¬ (i : ℕ) < ℓ := by omega
        simp [QCe, R, h, hi', h2]
      · have h2 : (i : ℕ) < ℓ := by omega
        simp [QCe, R, h, hi', h2]
    · have hh := headL c hc hc1
      have hl : (0 : ℕ) < ℓ := by omega
      simp only [QCe, R, hl, ↓reduceDIte, ↓reduceIte, ρ]
      rw [hh, hc1, zero_smul, add_zero]
  have hCdet : 0 < (Matrix.of (QCe cm)).det * (Matrix.of (QCe cp)).det := by
    rw [hQCedet cm hcmH hcm1, hQCedet cp hcpH hcp1, hcm0, hcp0]
    linarith
  obtain ⟨NC, hNCc, hNC0, hNC1, hNCfix, hNCi⟩ :=
    hpath SC QC hQCc hQCi (QCe cm) (QCe cp) hQC0 hQC1 hCdet
  let yt : (Fin 2 → ℝ) → Fin 1 → ℝ := fun y _ => y 0
  have hyt : Continuous yt := by fun_prop
  have hytK : ∀ y ∈ whitneyHalf, yt y ∈ K1 := by
    intro y hy
    rw [hK1mem]
    have h1 : y 0 ^ 2 ≤ 1 := by nlinarith [hy.1, sq_nonneg (y 1)]
    rw [sq_le_one_iff_abs_le_one, abs_le] at h1
    exact h1
  have hcorner : ∀ y ∈ whitneyHalf, y 1 = 0 → y 0 ^ 2 + y 1 ^ 2 = 1 →
      (y = cm ∧ yt y = fun _ => -1) ∨ (y = cp ∧ yt y = fun _ => 1) := by
    intro y hy hy1 hyc
    rw [hy1] at hyc
    have h : (y 0 - 1) * (y 0 + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h with h | h
    · right
      have h0 : y 0 = 1 := by linarith
      refine ⟨?_, funext fun _ => h0⟩
      funext i; fin_cases i
      · simp [hcp, h0]
      · simp [hcp, hy1]
    · left
      have h0 : y 0 = -1 := by linarith
      refine ⟨?_, funext fun _ => h0⟩
      funext i; fin_cases i
      · simp [hcm, h0]
      · simp [hcm, hy1]
  have hcornerL : ∀ y ∈ whitneyHalf, y 1 = 0 → y 0 ^ 2 + y 1 ^ 2 = 1 →
      ∀ (j : Fin (m - 2)) (h : (j : ℕ) + 1 < ℓ),
        SL y ⟨(j : ℕ) + 1, h⟩ = NC (yt y) ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩ := by
    intro y hy hy1 hyc j h
    have h1 : ¬ ((j : ℕ) + 1 = 0) := by omega
    have h2 : ¬ (ℓ ≤ (j : ℕ) + 1) := by omega
    rcases hcorner y hy hy1 hyc with ⟨rfl, hy'⟩ | ⟨rfl, hy'⟩
    · rw [hy', hNC0]
      simp [QCe, h2]
    · rw [hy', hNC1]
      simp [QCe, h2]
  have hcornerR : ∀ y ∈ whitneyHalf, y 1 = 0 → y 0 ^ 2 + y 1 ^ 2 = 1 →
      ∀ (j : Fin (m - 2)), ℓ ≤ (j : ℕ) + 1 →
        ND (yt y) ⟨(j : ℕ) + 2, by have := j.isLt; omega⟩ =
          SR y ⟨(j : ℕ) + 2 - ℓ, by have := j.isLt; omega⟩ := by
    intro y hy hy1 hyc j h
    have h1 : ¬ ((j : ℕ) + 2 < ℓ) := by omega
    have h2 : ¬ ((j : ℕ) + 2 = ℓ) := by omega
    rcases hcorner y hy hy1 hyc with ⟨rfl, hy'⟩ | ⟨rfl, hy'⟩
    · rw [hy', hND0]
      simp [QDe, h1, h2]
    · rw [hy', hND1]
      simp [QDe, h1, h2]
  set Fb : (Fin 2 → ℝ) → Fin (m - 2) → (Fin m → ℝ) := fun y j =>
    if y 1 = 0 then
      (if h : (j : ℕ) + 1 < ℓ then SL y ⟨(j : ℕ) + 1, h⟩
        else ND (yt y) ⟨(j : ℕ) + 2, by have := j.isLt; omega⟩)
    else (if h : (j : ℕ) + 1 < ℓ then NC (yt y) ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩
        else SR y ⟨(j : ℕ) + 2 - ℓ, by have := j.isLt; omega⟩) with hFb
  have hHc : IsClosed whitneyHalf := by
    have e : whitneyHalf = {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≤ 1} ∩ {y | 0 ≤ y 1} := rfl
    rw [e]
    exact (isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le continuous_const (by fun_prop))
  refine ⟨Fb, ?_, ?_, ?_, ?_⟩
  · refine continuousOn_pi.2 fun j => ?_
    have hbd : whitneyBdry = (whitneyHalf ∩ {y | y 1 = 0}) ∪
        (whitneyHalf ∩ {y | y 0 ^ 2 + y 1 ^ 2 = 1}) := by
      ext y
      constructor
      · rintro ⟨hH, h | h⟩
        exacts [Or.inl ⟨hH, h⟩, Or.inr ⟨hH, h⟩]
      · rintro (⟨hH, h⟩ | ⟨hH, h⟩)
        exacts [⟨hH, Or.inl h⟩, ⟨hH, Or.inr h⟩]
    rw [hbd]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (hHc.inter (isClosed_eq (continuous_apply 1) continuous_const))
      (hHc.inter (isClosed_eq (by fun_prop) continuous_const))
    · have hEq : EqOn (fun y => Fb y j) (fun y => if h : (j : ℕ) + 1 < ℓ then SL y ⟨(j : ℕ) + 1, h⟩
          else ND (yt y) ⟨(j : ℕ) + 2, by have := j.isLt; omega⟩)
          (whitneyHalf ∩ {y | y 1 = 0}) := by
        intro y hy
        have hy1 : y 1 = 0 := hy.2
        simp only [hFb, hy1, ↓reduceIte]
      refine ContinuousOn.congr ?_ hEq
      by_cases h : (j : ℕ) + 1 < ℓ
      · simp only [h, ↓reduceDIte]
        exact continuousOn_pi.1 contL _
      · simp only [h, ↓reduceDIte]
        exact (continuousOn_pi.1 hNDc _).comp hyt.continuousOn (fun y hy => hytK y hy.1)
    · have hEq : EqOn (fun y => Fb y j) (fun y => if h : (j : ℕ) + 1 < ℓ then
          NC (yt y) ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩
          else SR y ⟨(j : ℕ) + 2 - ℓ, by have := j.isLt; omega⟩)
          (whitneyHalf ∩ {y | y 0 ^ 2 + y 1 ^ 2 = 1}) := by
        intro y hy
        have hyc : y 0 ^ 2 + y 1 ^ 2 = 1 := hy.2
        by_cases hy1 : y 1 = 0
        · by_cases h : (j : ℕ) + 1 < ℓ
          · simp only [hFb, hy1, h, ↓reduceIte, ↓reduceDIte]
            exact hcornerL y hy.1 hy1 hyc j h
          · simp only [hFb, hy1, h, ↓reduceIte, ↓reduceDIte]
            exact hcornerR y hy.1 hy1 hyc j (by omega)
        · simp only [hFb, hy1, ↓reduceIte]
      refine ContinuousOn.congr ?_ hEq
      by_cases h : (j : ℕ) + 1 < ℓ
      · simp only [h, ↓reduceDIte]
        exact (continuousOn_pi.1 hNCc _).comp hyt.continuousOn (fun y hy => hytK y hy.1)
      · simp only [h, ↓reduceDIte]
        exact continuousOn_pi.1 contR _
  · intro y hy
    have hyH : y ∈ whitneyHalf := hy.1
    set V := Submodule.span ℝ (Set.range (Fin.append (T y) (Fb y))) with hV
    have hT0 : T y 0 ∈ V := Submodule.subset_span ⟨Fin.castAdd (m - 2) 0, by simp⟩
    have hT1 : T y 1 ∈ V := Submodule.subset_span ⟨Fin.castAdd (m - 2) 1, by simp⟩
    have hF : ∀ j, Fb y j ∈ V := fun j => Submodule.subset_span ⟨Fin.natAdd 2 j, by simp⟩
    have key : ∀ N : Fin m → Fin m → ℝ, LinearIndependent ℝ N → (∀ i, N i ∈ V) → ⊤ ≤ V := by
      intro N hN hNV
      rw [← hN.span_eq_top_of_card_eq_finrank' (by simp)]
      exact Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hNV i)
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · by_cases hy1 : y 1 = 0
      · have hyD : pD (yt y) = y := by
          funext i; fin_cases i
          · simp [pD, yt]
          · simp [pD, hy1]
        refine key (ND (yt y)) (hNDi _ (hytK y hyH)) fun i => ?_
        by_cases hi : (i : ℕ) ≤ ℓ
        · rw [hNDfix _ (hytK y hyH) i (by simp [SD]; omega)]
          by_cases h : (i : ℕ) < ℓ
          · simp only [QD, h, ↓reduceDIte, hyD]
            by_cases h0 : (i : ℕ) = 0
            · have e : (⟨i, h⟩ : Fin ℓ) = ⟨0, by omega⟩ := Fin.ext h0
              rw [e, headL y hyH hy1]
              exact hT0
            · have hF' := hF ⟨(i : ℕ) - 1, by omega⟩
              have e : (⟨(i : ℕ) - 1 + 1, by omega⟩ : Fin ℓ) = ⟨i, h⟩ := Fin.ext (by simp; omega)
              have h' : ((i : ℕ) - 1) + 1 < ℓ := by omega
              simp only [hFb, hy1, ↓reduceIte, h', ↓reduceDIte] at hF'
              rw [e] at hF'
              exact hF'
          · have h' : (i : ℕ) = ℓ := by omega
            simp only [QD, h, ↓reduceDIte]
            simp only [h', ↓reduceIte, hyD]
            exact hT1
        · have hF' := hF ⟨(i : ℕ) - 2, by omega⟩
          have h' : ¬ ((i : ℕ) - 2 + 1 < ℓ) := by omega
          have e : (⟨(i : ℕ) - 2 + 2, by omega⟩ : Fin m) = i := Fin.ext (by simp; omega)
          simp only [hFb, hy1, ↓reduceIte, h', ↓reduceDIte] at hF'
          rw [e] at hF'
          exact hF'
      · have hyc : y 0 ^ 2 + y 1 ^ 2 = 1 := by
          rcases hy.2 with h | h
          · exact absurd h hy1
          · exact h
        have hyC : pC (yt y) = y := by
          funext i; fin_cases i
          · simp [pC, yt]
          · simp only [pC, yt, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
            rw [show 1 - y 0 ^ 2 = y 1 ^ 2 by linarith]
            exact Real.sqrt_sq hyH.2
        refine key (NC (yt y)) (hNCi _ (hytK y hyH)) fun i => ?_
        by_cases h0 : (i : ℕ) = 0
        · rw [hNCfix _ (hytK y hyH) i (by simp [SC]; omega)]
          simp only [QC, h0, ↓reduceIte, ρ, hyC]
          exact V.add_mem (V.smul_mem _ hT0) (V.smul_mem _ hT1)
        · by_cases hl : (i : ℕ) < ℓ
          · have hF' := hF ⟨(i : ℕ) - 1, by omega⟩
            have h' : ((i : ℕ) - 1) + 1 < ℓ := by omega
            have e : (⟨(i : ℕ) - 1 + 1, by omega⟩ : Fin m) = i := Fin.ext (by simp; omega)
            simp only [hFb, hy1, ↓reduceIte, h', ↓reduceDIte] at hF'
            rw [e] at hF'
            exact hF'
          · rw [hNCfix _ (hytK y hyH) i (by simp [SC]; omega)]
            have hl' : ℓ ≤ (i : ℕ) := by omega
            simp only [QC, h0, hl', ↓reduceIte, ↓reduceDIte, hyC]
            by_cases hle : (i : ℕ) = ℓ
            · have e : (⟨(i : ℕ) - ℓ, by omega⟩ : Fin (m - ℓ)) = ⟨0, by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [e, headR y hyH hyc]
              exact V.add_mem (V.smul_mem _ hT0) (V.smul_mem _ hT1)
            · have hF' := hF ⟨(i : ℕ) - 2, by omega⟩
              have h' : ¬ ((i : ℕ) - 2 + 1 < ℓ) := by omega
              have e : (⟨(i : ℕ) - 2 + 2 - ℓ, by omega⟩ : Fin (m - ℓ)) =
                  ⟨(i : ℕ) - ℓ, by omega⟩ := Fin.ext (by simp; omega)
              simp only [hFb, hy1, ↓reduceIte, h', ↓reduceDIte] at hF'
              rw [e] at hF'
              exact hF'
    · simp only [Fintype.card_fin, Module.finrank_fin_fun]
      omega
  · intro y hy hy1 j hj
    simp only [hFb, hy1, hj, ↓reduceIte, ↓reduceDIte]
  · intro y hy hyc j hj
    have h : ¬ ((j : ℕ) + 1 < ℓ) := by omega
    by_cases hy1 : y 1 = 0
    · simp only [hFb, hy1, h, ↓reduceIte, ↓reduceDIte]
      exact hcornerR y hy hy1 hyc j hj
    · simp only [hFb, hy1, h, ↓reduceIte, ↓reduceDIte]

theorem exists_normalFrame_euclid {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓm : ℓ + 2 ≤ m)
    (hext : ℓ + 3 ≤ m ∨ 3 ≤ ℓ) {T : (Fin 2 → ℝ) → Fin 2 → (Fin m → ℝ)}
    (hT : ContinuousOn T whitneyHalf) (hTi : ∀ y ∈ whitneyHalf, LinearIndependent ℝ (T y))
    (Fb : (Fin 2 → ℝ) → Fin (m - 2) → (Fin m → ℝ)) (hFb : ContinuousOn Fb whitneyBdry)
    (hFbi : ∀ y ∈ whitneyBdry, LinearIndependent ℝ (Fin.append (T y) (Fb y))) :
    ∃ Fr : (Fin 2 → ℝ) → Fin (m - 2) → (Fin m → ℝ), ContinuousOn Fr whitneyHalf ∧
      (∀ y ∈ whitneyHalf, LinearIndependent ℝ (Fin.append (T y) (Fr y))) ∧
      (∀ y ∈ whitneyHalf, y 1 = 0 → ∀ j : Fin (m - 2), (j : ℕ) + 1 < ℓ → Fr y j = Fb y j) ∧
      ∀ y ∈ whitneyHalf, y 0 ^ 2 + y 1 ^ 2 = 1 → ∀ j : Fin (m - 2), ℓ ≤ (j : ℕ) + 1 →
        Fr y j = Fb y j := by
  classical
  have hBH : whitneyBdry ⊆ whitneyHalf := fun y hy => hy.1
  have hHcl : IsClosed whitneyHalf := by
    have : whitneyHalf = {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≤ 1} ∩ {y | 0 ≤ y 1} := rfl
    rw [this]
    exact (isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le continuous_const (continuous_apply 1))
  have hBcl : IsClosed whitneyBdry := by
    have : whitneyBdry = whitneyHalf ∩ ({y : Fin 2 → ℝ | y 1 = 0} ∪
        {y | y 0 ^ 2 + y 1 ^ 2 = 1}) := rfl
    rw [this]
    exact hHcl.inter ((isClosed_eq (continuous_apply 1) continuous_const).union
      (isClosed_eq (by fun_prop) continuous_const))
  have hHcpt : IsCompact whitneyHalf := by
    refine Metric.isCompact_of_isClosed_isBounded hHcl ?_
    refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset ?_
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    have := hy.1
    fin_cases i
    · simp only [Fin.zero_eta]; nlinarith [sq_nonneg (y 1)]
    · simp only [Fin.mk_one]; nlinarith [sq_nonneg (y 0)]
  have hHconv : Convex ℝ whitneyHalf := by
    intro a ha b hb s t hs ht hst
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have ht' : t = 1 - s := by linarith
      subst ht'
      nlinarith [mul_nonneg hs ht, mul_nonneg (mul_nonneg hs ht) (sq_nonneg (a 0 - b 0)),
        mul_nonneg (mul_nonneg hs ht) (sq_nonneg (a 1 - b 1))]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      positivity
  have triv : ∀ (s : ℕ) (S : (Fin 2 → ℝ) → Fin s → (Fin m → ℝ)), ContinuousOn S whitneyHalf →
      (∀ y ∈ whitneyHalf, LinearIndependent ℝ (S y)) →
      ∃ E : (Fin 2 → ℝ) → Fin (m - s) → (Fin m → ℝ), ContinuousOn E whitneyHalf ∧
        ∀ y ∈ whitneyHalf, LinearIndependent ℝ (Fin.append (S y) (E y)) := by
    intro s S hSc hSi
    let Sm : (Fin 2 → ℝ) → Matrix (Fin m) (Fin s) ℝ := fun y => Matrix.of fun i j => S y j i
    let G : (Fin 2 → ℝ) → Matrix (Fin s) (Fin s) ℝ := fun y => (Sm y).transpose * Sm y
    let Rm : (Fin 2 → ℝ) → Matrix (Fin s) (Fin s) ℝ := fun y => (G y).det⁻¹ • (G y).adjugate
    let Q : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ := fun y => Sm y * Rm y * (Sm y).transpose
    let P : (Fin 2 → ℝ) → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := fun y =>
      LinearMap.toContinuousLinearMap (Matrix.toLin' (1 - Q y))
    have hPapp : ∀ y v, P y v = Matrix.mulVec (1 - Q y) v := fun y v => rfl
    have hSmv : ∀ y (c : Fin s → ℝ), Matrix.mulVec (Sm y) c = ∑ j, c j • S y j := by
      intro y c
      ext i
      simp [Sm, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    have hdet : ∀ y ∈ whitneyHalf, (G y).det ≠ 0 := by
      intro y hy h0
      obtain ⟨g, hg0, hg⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      have h1 : Matrix.mulVec (Sm y) g ⬝ᵥ Matrix.mulVec (Sm y) g = 0 := by
        have : g ⬝ᵥ Matrix.mulVec (G y) g = 0 := by rw [hg, dotProduct_zero]
        rw [← this]
        simp only [G, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [dotProduct_self_eq_zero, hSmv] at h1
      exact hg0 (funext (Fintype.linearIndependent_iff.1 (hSi y hy) g h1))
    have hRG : ∀ y ∈ whitneyHalf, Rm y * G y = 1 := by
      intro y hy
      simp only [Rm, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ (hdet y hy),
        one_smul]
    have hGR : ∀ y ∈ whitneyHalf, G y * Rm y = 1 := by
      intro y hy
      simp only [Rm, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ (hdet y hy),
        one_smul]
    have hQQ : ∀ y ∈ whitneyHalf, Q y * Q y = Q y := by
      intro y hy
      have : Q y * Q y = Sm y * (Rm y * G y) * Rm y * (Sm y).transpose := by
        simp only [Q, G, Matrix.mul_assoc]
      rw [this, hRG y hy, Matrix.mul_one]
    have hSQ : ∀ y ∈ whitneyHalf, (Sm y).transpose * (1 - Q y) = 0 := by
      intro y hy
      have : (Sm y).transpose * Q y = (G y * Rm y) * (Sm y).transpose := by
        simp only [Q, G, Matrix.mul_assoc]
      rw [Matrix.mul_sub, Matrix.mul_one, this, hGR y hy, Matrix.one_mul, sub_self]
    have hQS : ∀ y ∈ whitneyHalf, Q y * Sm y = Sm y := by
      intro y hy
      have : Q y * Sm y = Sm y * (Rm y * G y) := by simp only [Q, G, Matrix.mul_assoc]
      rw [this, hRG y hy, Matrix.mul_one]
    have hPc : ContinuousOn P whitneyHalf := by
      rw [continuousOn_clm_apply]
      intro v
      simp only [hPapp]
      rw [continuousOn_iff_continuous_domRestrict] at hSc ⊢
      have hSmc : Continuous fun y : whitneyHalf => Sm y :=
        continuous_pi fun i => continuous_pi fun j =>
          (continuous_apply i).comp ((continuous_apply j).comp hSc)
      have hGc : Continuous fun y : whitneyHalf => G y :=
        hSmc.matrix_transpose.matrix_mul hSmc
      have hRc : Continuous fun y : whitneyHalf => Rm y :=
        (hGc.matrix_det.inv₀ fun y => hdet y y.2).smul hGc.matrix_adjugate
      have hQc : Continuous fun y : whitneyHalf => Q y :=
        (hSmc.matrix_mul hRc).matrix_mul hSmc.matrix_transpose
      exact (continuous_const.sub hQc).matrix_mulVec continuous_const
    have hPidem : ∀ y ∈ whitneyHalf, (P y).comp (P y) = P y := by
      intro y hy
      ext1 v
      rw [ContinuousLinearMap.comp_apply, hPapp, hPapp, Matrix.mulVec_mulVec]
      congr 1
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQQ y hy, Matrix.one_mul,
        Matrix.mul_one, Matrix.one_mul]
      abel
    have hSinj : ∀ y ∈ whitneyHalf, Function.Injective (Matrix.toLin' (Sm y)) := by
      intro y hy
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c hc
      rw [Matrix.toLin'_apply, hSmv] at hc
      exact funext (Fintype.linearIndependent_iff.1 (hSi y hy) c hc)
    have hPrank : ∀ y ∈ whitneyHalf,
        Module.finrank ℝ (LinearMap.range (P y : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))) = m - s := by
      intro y hy
      have hker : LinearMap.ker (P y : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) =
          LinearMap.range (Matrix.toLin' (Sm y)) := by
        ext v
        rw [LinearMap.mem_ker, LinearMap.mem_range]
        change P y v = 0 ↔ _
        rw [hPapp]
        constructor
        · intro hv
          refine ⟨Matrix.mulVec (Rm y * (Sm y).transpose) v, ?_⟩
          rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
          exact hv.symm
        · rintro ⟨c, rfl⟩
          rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul,
            hQS y hy, sub_self, Matrix.zero_mulVec]
      have h := LinearMap.finrank_range_add_finrank_ker
        (P y : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))
      rw [hker, LinearMap.finrank_range_of_inj (hSinj y hy), Module.finrank_fin_fun,
        Module.finrank_fin_fun] at h
      omega
    obtain ⟨F, hFc, hF⟩ := exists_frame_of_projections hHcpt hHconv P hPc hPidem hPrank
    have hFo : ∀ y ∈ whitneyHalf, ∀ j, Matrix.mulVec (Sm y).transpose (F y j) = 0 := by
      intro y hy j
      obtain ⟨u, hu⟩ := LinearMap.mem_range.1 ((hF y hy).2 j)
      rw [← hu]
      change Matrix.mulVec (Sm y).transpose (P y u) = 0
      rw [hPapp, Matrix.mulVec_mulVec, hSQ y hy, Matrix.zero_mulVec]
    refine ⟨F, hFc, fun y hy => ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_add] at hg
    simp only [Fin.append_left, Fin.append_right] at hg
    have hsum : Matrix.mulVec (Sm y) (fun i => g (Fin.castAdd (m - s) i)) +
        ∑ j, g (Fin.natAdd s j) • F y j = 0 := by
      rw [hSmv]; exact hg
    have h1 := congrArg (fun w => Matrix.mulVec (Sm y).transpose w) hsum
    simp only [Matrix.mulVec_add, Matrix.mulVec_zero] at h1
    have h2 : Matrix.mulVec (Sm y).transpose (∑ j, g (Fin.natAdd s j) • F y j) = 0 := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Matrix.mulVec_smul, hFo y hy j, smul_zero]
    rw [h2, add_zero, Matrix.mulVec_mulVec] at h1
    have ha0 := Matrix.eq_zero_of_mulVec_eq_zero (hdet y hy) h1
    rw [ha0, Matrix.mulVec_zero, zero_add] at hsum
    have hb0 := Fintype.linearIndependent_iff.1 (hF y hy).1 _ hsum
    intro x
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · exact congrFun ha0 i
    · exact hb0 j
  have coeff : ∀ (r : ℕ) (s : Set (Fin 2 → ℝ)) (Bs : (Fin 2 → ℝ) → Fin r → (Fin m → ℝ)),
      ContinuousOn Bs s → (∀ y ∈ s, LinearIndependent ℝ (Bs y)) → r = m →
      ∀ v : (Fin 2 → ℝ) → (Fin m → ℝ), ContinuousOn v s →
      ∃ c : (Fin 2 → ℝ) → Fin r → ℝ, ContinuousOn c s ∧ ∀ y ∈ s, ∑ a, c y a • Bs y a = v y := by
    intro r s Bs hBc hBi hr v hv
    have hTB : ∀ w : (Fin 2 → ℝ) → (Fin m → ℝ), ContinuousOn w s →
        ContinuousOn (fun y => (⟨(0 : Fin m → ℝ), w y⟩ :
          TangentBundle 𝓘(ℝ, Fin m → ℝ) (Fin m → ℝ))) s := by
      intro w hw
      have h2 : ContinuousOn (fun y => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin m → ℝ)).symm
          ((0 : Fin m → ℝ), w y)) s :=
        (tangentBundleModelSpaceHomeomorph _).symm.continuous.comp_continuousOn
          (continuousOn_const.prodMk hw)
      exact h2.congr fun y _ => rfl
    obtain ⟨c, hc, hcs⟩ := exists_continuousOn_frameCoeff (I := 𝓘(ℝ, Fin m → ℝ))
      (ψ := fun _ => (0 : Fin m → ℝ)) continuousOn_const
      (fun k => hTB _ ((continuousOn_pi.1 hBc) k)) hBi (hTB v hv)
      (fun y hy => by
        rw [(hBi y hy).span_eq_top_of_card_eq_finrank' (by simp [hr])]
        trivial)
    exact ⟨c, hc, hcs⟩
  let hmap : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) :=
    fun y => WithLp.toLp 2 ![y 0, 2 * y 1 - Real.sqrt (1 - y 0 ^ 2)]
  let gmap : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ) :=
    fun z => ![z 0, (z 1 + Real.sqrt (1 - z 0 ^ 2)) / 2]
  have hhc : Continuous hmap := by
    refine (PiLp.continuous_toLp 2 _).comp ?_
    refine continuous_pi fun i => ?_
    fin_cases i
    · simpa using continuous_apply 0
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact (continuous_const.mul (continuous_apply 1)).sub
        (continuous_const.sub ((continuous_apply 0).pow 2)).sqrt
  have hgc : Continuous gmap := by
    have h0 : Continuous fun z : EuclideanSpace ℝ (Fin 2) => z 0 :=
      (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
    have h1 : Continuous fun z : EuclideanSpace ℝ (Fin 2) => z 1 :=
      (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
    refine continuous_pi fun i => ?_
    fin_cases i
    · simpa [gmap] using h0
    · simp only [gmap, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact (h1.add (continuous_const.sub (h0.pow 2)).sqrt).div_const 2
  have hgh : ∀ y, gmap (hmap y) = y := by
    intro y
    funext i
    fin_cases i
    · simp [gmap, hmap]
    · simp [gmap, hmap]
  have hnorm : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ = Real.sqrt (z 0 ^ 2 + z 1 ^ 2) := by
    intro z
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
  have hhball : ∀ y ∈ whitneyHalf, hmap y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro y hy
    obtain ⟨h1, h2⟩ := hy
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - y 0 ^ 2 by nlinarith [sq_nonneg (y 1)])
    have hle : y 1 ≤ Real.sqrt (1 - y 0 ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    have hs0 := Real.sqrt_nonneg (1 - y 0 ^ 2)
    rw [mem_closedBall_zero_iff, hnorm, Real.sqrt_le_one]
    simp only [hmap, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  have hhsph : ∀ y ∈ whitneyBdry, hmap y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro y hy
    obtain ⟨⟨h1, h2⟩, h3⟩ := hy
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - y 0 ^ 2 by nlinarith [sq_nonneg (y 1)])
    rw [mem_sphere_zero_iff_norm, hnorm, Real.sqrt_eq_one]
    simp only [hmap, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases h3 with h3 | h3
    · have h3' : y 1 = 0 := h3
      rw [h3']; nlinarith
    · have h3' : y 0 ^ 2 + y 1 ^ 2 = 1 := h3
      have he : Real.sqrt (1 - y 0 ^ 2) = y 1 := by
        rw [show 1 - y 0 ^ 2 = y 1 ^ 2 by linarith, Real.sqrt_sq h2]
      rw [he]; nlinarith
  have hgB : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, gmap z ∈ whitneyBdry := by
    intro z hz
    rw [mem_sphere_zero_iff_norm, hnorm, Real.sqrt_eq_one] at hz
    have he : Real.sqrt (1 - z 0 ^ 2) = |z 1| := by
      rw [show 1 - z 0 ^ 2 = z 1 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    simp only [whitneyBdry, whitneyHalf, gmap, mem_inter_iff, mem_ofPred_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, he]
    rcases le_total 0 (z 1) with h | h
    · rw [abs_of_nonneg h]
      refine ⟨⟨by nlinarith, by linarith⟩, Or.inr (by nlinarith)⟩
    · rw [abs_of_nonpos h]
      refine ⟨⟨by nlinarith, by linarith⟩, Or.inl (by ring)⟩
  obtain ⟨E1, hE1c, hE1i⟩ := triv 2 T hT hTi
  have main : ∀ (k : ℕ) (ι : Fin k → Fin (m - 2)), Function.Injective ι → k + 2 ≤ m - 2 →
      ∀ (R : Set (Fin 2 → ℝ)) (ρ : (Fin 2 → ℝ) → (Fin 2 → ℝ)), R ⊆ whitneyBdry →
      ContinuousOn ρ whitneyHalf → MapsTo ρ whitneyHalf R → (∀ y ∈ R, ρ y = y) →
      ∃ Fr : (Fin 2 → ℝ) → Fin (m - 2) → (Fin m → ℝ), ContinuousOn Fr whitneyHalf ∧
        (∀ y ∈ whitneyHalf, LinearIndependent ℝ (Fin.append (T y) (Fr y))) ∧
        (∀ y ∈ whitneyBdry, ∀ i, Fr y (ι i) = Fb y (ι i)) ∧ ∀ y ∈ R, Fr y = Fb y := by
    intro k ι hι hk R ρ hRB hρc hρm hρid
    have stepA : ∃ Fr1 : (Fin 2 → ℝ) → Fin k → (Fin m → ℝ), ContinuousOn Fr1 whitneyHalf ∧
        (∀ y ∈ whitneyHalf, LinearIndependent ℝ (Fin.append (T y) (Fr1 y))) ∧
        ∀ y ∈ whitneyBdry, ∀ i, Fr1 y i = Fb y (ι i) := by
      let B1 : (Fin 2 → ℝ) → Fin (2 + (m - 2)) → (Fin m → ℝ) := fun y => Fin.append (T y) (E1 y)
      have hB1c : ContinuousOn B1 whitneyHalf := by
        refine continuousOn_pi.2 fun x => ?_
        refine Fin.addCases (fun a => ?_) (fun i => ?_) x
        · simp only [B1, Fin.append_left]
          exact continuousOn_pi.1 hT a
        · simp only [B1, Fin.append_right]
          exact continuousOn_pi.1 hE1c i
      have hc : ∀ i : Fin k, ∃ c : (Fin 2 → ℝ) → Fin (2 + (m - 2)) → ℝ,
          ContinuousOn c whitneyBdry ∧ ∀ y ∈ whitneyBdry, ∑ a, c y a • B1 y a = Fb y (ι i) :=
        fun i => coeff _ whitneyBdry B1 (hB1c.mono hBH) (fun y hy => hE1i y (hBH hy)) (by omega)
          (fun y => Fb y (ι i)) (continuousOn_pi.1 hFb (ι i))
      choose c hcc hce using hc
      let Φ1 : (Fin 2 → ℝ) → (Fin (2 + (m - 2)) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
        fun y => Fintype.linearCombination ℝ (B1 y)
      have hΦ1e : ∀ w a, Φ1 w (Pi.single a 1) = B1 w a := by
        intro w a
        simp [Φ1]
      have hΦ1ker : ∀ w ∈ whitneyHalf, LinearMap.ker (Φ1 w) = ⊥ := fun w hw =>
        LinearMap.ker_eq_bot.2
          (linearIndependent_iff_injective_fintypeLinearCombination.1 (hE1i w hw))
      have hsingle : ∀ (a : Fin 2) (b : Fin (m - 2)),
          (Pi.single (Fin.castAdd (m - 2) a) (1 : ℝ) : Fin (2 + (m - 2)) → ℝ)
            (Fin.natAdd 2 b) = 0 := by
        intro a b
        refine Pi.single_eq_of_ne ?_ _
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      let nrm : Fin k → (Fin 2 → ℝ) → Fin (m - 2) → ℝ := fun i y b => c i y (Fin.natAdd 2 b)
      have hnrmc : ∀ i, ContinuousOn (nrm i) whitneyBdry := fun i =>
        continuousOn_pi.2 fun b => continuousOn_pi.1 (hcc i) (Fin.natAdd 2 b)
      have hnrmi : ∀ y ∈ whitneyBdry, LinearIndependent ℝ (fun i => nrm i y) := by
        intro y hy
        let e : Fin (2 + k) → Fin (2 + (m - 2)) :=
          Fin.append (Fin.castAdd (m - 2)) (fun i => Fin.natAdd 2 (ι i))
        have he : Function.Injective e := by
          intro x x' hxx
          induction x using Fin.addCases with
          | left a =>
            induction x' using Fin.addCases with
            | left a' =>
              simp only [e, Fin.append_left] at hxx
              rw [Fin.castAdd_injective _ _ hxx]
            | right i' =>
              simp only [e, Fin.append_left, Fin.append_right] at hxx
              have := congrArg Fin.val hxx
              simp at this
              omega
          | right i =>
            induction x' using Fin.addCases with
            | left a' =>
              simp only [e, Fin.append_left, Fin.append_right] at hxx
              have := congrArg Fin.val hxx
              simp at this
              omega
            | right i' =>
              simp only [e, Fin.append_right] at hxx
              rw [hι (Fin.natAdd_injective _ _ hxx)]
        have hind2 : LinearIndependent ℝ (Fin.append (T y) (Fb y) ∘ e) := (hFbi y hy).comp e he
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hw : ∀ b, ∑ i, g i * c i y (Fin.natAdd 2 b) = 0 := by
          intro b
          have := congrFun hg b
          simpa [nrm, Finset.sum_apply] using this
        have hΦw : ∑ a, (∑ i, g i * c i y a) • B1 y a = ∑ i, g i • Fb y (ι i) := by
          simp_rw [Finset.sum_smul, mul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.smul_sum, hce i y hy]
        have hΦw2 : ∑ a, (∑ i, g i * c i y a) • B1 y a =
            ∑ a : Fin 2, (∑ i, g i * c i y (Fin.castAdd (m - 2) a)) • T y a := by
          rw [Fin.sum_univ_add]
          simp only [hw, zero_smul, Finset.sum_const_zero, add_zero, B1, Fin.append_left]
        have h0 := Fintype.linearIndependent_iff.1 hind2
          (Fin.append (fun a => -(∑ i, g i * c i y (Fin.castAdd (m - 2) a))) g) (by
            rw [Fin.sum_univ_add]
            simp only [Function.comp_apply, e, Fin.append_left, Fin.append_right, neg_smul,
              Finset.sum_neg_distrib]
            rw [← hΦw2, hΦw]
            abel)
        intro i
        simpa using h0 (Fin.natAdd 2 i)
      let Fl : EuclideanSpace ℝ (Fin 2) → Fin k → EuclideanSpace ℝ (Fin (m - 2)) :=
        fun z i => WithLp.toLp 2 (nrm i (gmap z))
      have hFlc : ContinuousOn Fl (Metric.sphere 0 1) := by
        refine continuousOn_pi.2 fun i => ?_
        exact (PiLp.continuous_toLp 2 _).comp_continuousOn
          ((hnrmc i).comp hgc.continuousOn hgB)
      have hFli : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          LinearIndependent ℝ (Fl z) := by
        intro z hz
        exact (hnrmi (gmap z) (hgB z hz)).map'
          (WithLp.linearEquiv 2 ℝ (Fin (m - 2) → ℝ)).symm.toLinearMap (LinearEquiv.ker _)
      obtain ⟨Gx, hGxc, hGxi, hGxe⟩ := exists_frame_extension hk Fl hFlc hFli
      let W1 : (Fin 2 → ℝ) → Fin k → Fin (m - 2) → ℝ := fun y i => WithLp.ofLp (Gx (hmap y) i)
      have hW1c : ∀ i b, ContinuousOn (fun y => W1 y i b) whitneyHalf := by
        intro i b
        exact ((continuous_apply b).comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn
          ((continuousOn_pi.1 hGxc i).comp hhc.continuousOn hhball)
      have hW1i : ∀ y ∈ whitneyHalf, LinearIndependent ℝ (W1 y) := by
        intro y hy
        exact (hGxi (hmap y) (hhball y hy)).map'
          (WithLp.linearEquiv 2 ℝ (Fin (m - 2) → ℝ)).toLinearMap (LinearEquiv.ker _)
      have hW1B : ∀ y ∈ whitneyBdry, ∀ i, W1 y i = nrm i y := by
        intro y hy i
        simp only [W1]
        rw [hGxe _ (hhsph y hy)]
        simp only [Fl, hgh]
      let τ0 : (Fin 2 → ℝ) → Fin k → Fin 2 → ℝ := fun y i a => c i y (Fin.castAdd (m - 2) a)
      have hτ0c : ContinuousOn τ0 whitneyBdry :=
        continuousOn_pi.2 fun i => continuousOn_pi.2 fun a =>
          continuousOn_pi.1 (hcc i) (Fin.castAdd (m - 2) a)
      obtain ⟨τg, hτg⟩ := ContinuousMap.exists_restrict_eq hBcl
        ⟨whitneyBdry.domRestrict τ0, hτ0c.domRestrict⟩
      have hτe : ∀ y ∈ whitneyBdry, τg y = τ0 y := by
        intro y hy
        have := congrArg (fun f => f ⟨y, hy⟩) hτg
        exact this
      refine ⟨fun y i => Φ1 y (Fin.append (τg y i) (W1 y i)), ?_, ?_, ?_⟩
      · refine continuousOn_pi.2 fun i => ?_
        simp only [Φ1, Fintype.linearCombination_apply]
        refine continuousOn_finsetSum _ fun x _ => ?_
        have hx : ContinuousOn (fun y => Fin.append (τg y i) (W1 y i) x) whitneyHalf := by
          refine Fin.addCases (fun a => ?_) (fun b => ?_) x
          · simp only [Fin.append_left]
            exact ((continuous_apply a).comp ((continuous_apply i).comp τg.continuous)).continuousOn
          · simp only [Fin.append_right]
            exact hW1c i b
        exact hx.smul (continuousOn_pi.1 hB1c x)
      · intro y hy
        let γ : Fin (2 + k) → (Fin (2 + (m - 2)) → ℝ) :=
          Fin.append (fun a => Pi.single (Fin.castAdd (m - 2) a) 1)
            (fun i => Fin.append (τg y i) (W1 y i))
        have hγ : LinearIndependent ℝ γ := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          have hev : ∀ p, ∑ x, g x * γ x p = 0 := by
            intro p
            have := congrFun hg p
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
            exact this
          have hnat : ∀ i, g (Fin.natAdd 2 i) = 0 := by
            have hW : ∑ i, g (Fin.natAdd 2 i) • W1 y i = 0 := by
              funext b
              have := hev (Fin.natAdd 2 b)
              rw [Fin.sum_univ_add] at this
              simp only [γ, Fin.append_left, Fin.append_right, hsingle, mul_zero,
                Finset.sum_const_zero, zero_add] at this
              simpa [Finset.sum_apply] using this
            exact Fintype.linearIndependent_iff.1 (hW1i y hy) _ hW
          have hcast : ∀ a, g (Fin.castAdd k a) = 0 := by
            intro a
            have := hev (Fin.castAdd (m - 2) a)
            rw [Fin.sum_univ_add] at this
            simp only [γ, Fin.append_left, Fin.append_right, hnat, zero_mul,
              Finset.sum_const_zero, add_zero] at this
            rw [Finset.sum_eq_single a] at this
            · simpa using this
            · intro b _ hb
              rw [Pi.single_eq_of_ne, mul_zero]
              intro h
              exact hb (Fin.castAdd_injective _ _ h).symm
            · simp
          intro x
          exact Fin.addCases (fun a => hcast a) (fun i => hnat i) x
        have hy_eq : Fin.append (T y) (fun i => Φ1 y (Fin.append (τg y i) (W1 y i))) =
            Φ1 y ∘ γ := by
          funext x
          refine Fin.addCases (fun a => ?_) (fun i => ?_) x
          · simp only [Function.comp_apply, γ, Fin.append_left, hΦ1e, B1]
          · simp only [Function.comp_apply, γ, Fin.append_right]
        rw [hy_eq]
        exact hγ.map' _ (hΦ1ker y hy)
      · intro y hy i
        change Φ1 y (Fin.append (τg y i) (W1 y i)) = Fb y (ι i)
        rw [hτe y hy, hW1B y hy i]
        have : Fin.append (τ0 y i) (nrm i y) = c i y := Fin.append_castAdd_natAdd
        rw [this]
        simp only [Φ1, Fintype.linearCombination_apply]
        exact hce i y hy
    obtain ⟨Fr1, hFr1c, hFr1i, hFr1B⟩ := stepA
    let S2 : (Fin 2 → ℝ) → Fin (2 + k) → (Fin m → ℝ) := fun y => Fin.append (T y) (Fr1 y)
    have hS2c : ContinuousOn S2 whitneyHalf := by
      refine continuousOn_pi.2 fun x => ?_
      refine Fin.addCases (fun a => ?_) (fun i => ?_) x
      · simp only [S2, Fin.append_left]
        exact continuousOn_pi.1 hT a
      · simp only [S2, Fin.append_right]
        exact continuousOn_pi.1 hFr1c i
    obtain ⟨E2, hE2c, hE2i⟩ := triv (2 + k) S2 hS2c hFr1i
    let B2 : (Fin 2 → ℝ) → Fin ((2 + k) + (m - (2 + k))) → (Fin m → ℝ) :=
      fun y => Fin.append (S2 y) (E2 y)
    have hB2c : ContinuousOn B2 whitneyHalf := by
      refine continuousOn_pi.2 fun x => ?_
      refine Fin.addCases (fun a => ?_) (fun i => ?_) x
      · simp only [B2, Fin.append_left]
        exact continuousOn_pi.1 hS2c a
      · simp only [B2, Fin.append_right]
        exact continuousOn_pi.1 hE2c i
    have hα : ∀ j : Fin (m - 2), ∃ c : (Fin 2 → ℝ) → Fin ((2 + k) + (m - (2 + k))) → ℝ,
        ContinuousOn c R ∧ ∀ y ∈ R, ∑ a, c y a • B2 y a = Fb y j := fun j =>
      coeff _ R B2 (hB2c.mono (hRB.trans hBH)) (fun y hy => hE2i y (hBH (hRB hy))) (by omega)
        (fun y => Fb y j) ((continuousOn_pi.1 hFb j).mono hRB)
    choose α hαc hαe using hα
    let β : (Fin 2 → ℝ) → Fin (m - 2) → Fin ((2 + k) + (m - (2 + k))) → ℝ := fun y j =>
      if h : ∃ i, ι i = j then Pi.single (Fin.castAdd (m - (2 + k)) (Fin.natAdd 2 h.choose)) 1
      else α j (ρ y)
    let Φ : (Fin 2 → ℝ) → (Fin ((2 + k) + (m - (2 + k))) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
      fun y => Fintype.linearCombination ℝ (B2 y)
    have hΦe : ∀ w a, Φ w (Pi.single a 1) = B2 w a := by
      intro w a
      simp [Φ]
    have hΦker : ∀ w ∈ whitneyHalf, LinearMap.ker (Φ w) = ⊥ := fun w hw =>
      LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 (hE2i w hw))
    have hβblock : ∀ y i, β y (ι i) = Pi.single (Fin.castAdd (m - (2 + k)) (Fin.natAdd 2 i)) 1 := by
      intro y i
      have h : ∃ i', ι i' = ι i := ⟨i, rfl⟩
      simp only [β, h, ↓reduceDIte]
      rw [hι h.choose_spec]
    have hΦblock : ∀ y ∈ whitneyBdry, ∀ i, Φ y (β y (ι i)) = Fb y (ι i) := by
      intro y hy i
      rw [hβblock, hΦe]
      simp only [B2, S2, Fin.append_left, Fin.append_right]
      exact hFr1B y hy i
    have hΦrest : ∀ y ∈ R, ∀ w, ∀ j, (¬ ∃ i, ι i = j) → ρ w = y → Φ y (β w j) = Fb y j := by
      intro y hy w j h hw
      simp only [β, h, ↓reduceDIte, hw]
      simp only [Φ, Fintype.linearCombination_apply]
      exact hαe j y hy
    have hβc : ∀ j a, ContinuousOn (fun y => β y j a) whitneyHalf := by
      intro j a
      by_cases h : ∃ i, ι i = j
      · simp only [β, h, ↓reduceDIte]
        exact continuousOn_const
      · simp only [β, h, ↓reduceDIte]
        exact (continuousOn_pi.1 (hαc j) a).comp hρc hρm
    refine ⟨fun y j => Φ y (β y j), ?_, ?_, ?_, ?_⟩
    · refine continuousOn_pi.2 fun j => ?_
      simp only [Φ, Fintype.linearCombination_apply]
      exact continuousOn_finsetSum _ fun a _ => (hβc j a).smul (continuousOn_pi.1 hB2c a)
    · intro y hy
      have hz : ρ y ∈ R := hρm hy
      have hzB : ρ y ∈ whitneyBdry := hRB hz
      let γ : Fin (2 + (m - 2)) → (Fin ((2 + k) + (m - (2 + k))) → ℝ) :=
        Fin.append (fun a => Pi.single (Fin.castAdd (m - (2 + k)) (Fin.castAdd k a)) 1) (β y)
      have hz_eq : Φ (ρ y) ∘ γ = Fin.append (T (ρ y)) (Fb (ρ y)) := by
        funext x
        refine Fin.addCases (fun a => ?_) (fun j => ?_) x
        · simp only [Function.comp_apply, γ, Fin.append_left, hΦe, B2, S2]
        · simp only [Function.comp_apply, γ, Fin.append_right]
          by_cases h : ∃ i, ι i = j
          · obtain ⟨i, rfl⟩ := h
            rw [hβblock, ← hβblock (ρ y) i]
            exact hΦblock _ hzB i
          · exact hΦrest _ hz y j h rfl
      have hγ : LinearIndependent ℝ γ :=
        LinearIndependent.of_comp (Φ (ρ y)) (by rw [hz_eq]; exact hFbi _ hzB)
      have hy_eq : Fin.append (T y) (fun j => Φ y (β y j)) = Φ y ∘ γ := by
        funext x
        refine Fin.addCases (fun a => ?_) (fun j => ?_) x
        · simp only [Function.comp_apply, γ, Fin.append_left, hΦe, B2, S2]
        · simp only [Function.comp_apply, γ, Fin.append_right]
      rw [hy_eq]
      exact hγ.map' _ (hΦker y hy)
    · intro y hy i
      exact hΦblock y hy i
    · intro y hy
      funext j
      by_cases h : ∃ i, ι i = j
      · obtain ⟨i, rfl⟩ := h
        exact hΦblock y (hRB hy) i
      · exact hΦrest y hy y j h (hρid y hy)
  rcases hext with h3 | h3
  · let ι : Fin (ℓ - 1) → Fin (m - 2) := fun i => ⟨i, by have := i.isLt; omega⟩
    have hι : Function.Injective ι := by
      intro a b hab
      exact Fin.ext (by simpa [ι] using congrArg Fin.val hab)
    let R : Set (Fin 2 → ℝ) := whitneyHalf ∩ {y | y 0 ^ 2 + y 1 ^ 2 = 1}
    let ρ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y => ![y 0, Real.sqrt (1 - y 0 ^ 2)]
    have hRB : R ⊆ whitneyBdry := fun y hy => ⟨hy.1, Or.inr hy.2⟩
    have hρc : ContinuousOn ρ whitneyHalf := by
      refine Continuous.continuousOn ?_
      refine continuous_pi fun i => ?_
      fin_cases i
      · simpa [ρ] using continuous_apply 0
      · simp only [ρ]
        exact (continuous_const.sub ((continuous_apply 0).pow 2)).sqrt
    have hρm : MapsTo ρ whitneyHalf R := by
      intro y hy
      have h1 : y 0 ^ 2 ≤ 1 := by nlinarith [hy.1, sq_nonneg (y 1)]
      have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - y 0 ^ 2 by linarith)
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp [ρ, hs]
      · simp [ρ, Real.sqrt_nonneg]
      · simp [ρ, hs]
    have hρid : ∀ y ∈ R, ρ y = y := by
      intro y hy
      have h2 : y 0 ^ 2 + y 1 ^ 2 = 1 := hy.2
      have h1 : 1 - y 0 ^ 2 = y 1 ^ 2 := by linarith
      funext i
      fin_cases i
      · simp [ρ]
      · simp [ρ, h1, Real.sqrt_sq hy.1.2]
    obtain ⟨Fr, hFrc, hFri, hFrB, hFrR⟩ :=
      main (ℓ - 1) ι hι (by omega) R ρ hRB hρc hρm hρid
    refine ⟨Fr, hFrc, hFri, ?_, ?_⟩
    · intro y hy hy1 j hj
      have := hFrB y ⟨hy, Or.inl hy1⟩ ⟨j, by omega⟩
      simpa [ι] using this
    · intro y hy hy1 j _
      rw [hFrR y ⟨hy, hy1⟩]
  · let ι : Fin (m - ℓ - 1) → Fin (m - 2) := fun i => ⟨i + (ℓ - 1), by have := i.isLt; omega⟩
    have hι : Function.Injective ι := by
      intro a b hab
      exact Fin.ext (by have := congrArg Fin.val hab; simp [ι] at this; omega)
    let R : Set (Fin 2 → ℝ) := whitneyHalf ∩ {y | y 1 = 0}
    let ρ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y => ![y 0, 0]
    have hRB : R ⊆ whitneyBdry := fun y hy => ⟨hy.1, Or.inl hy.2⟩
    have hρc : ContinuousOn ρ whitneyHalf := by
      refine Continuous.continuousOn ?_
      refine continuous_pi fun i => ?_
      fin_cases i
      · simpa [ρ] using continuous_apply 0
      · simp only [ρ]
        exact continuous_const
    have hρm : MapsTo ρ whitneyHalf R := by
      intro y hy
      have h1 : y 0 ^ 2 ≤ 1 := by nlinarith [hy.1, sq_nonneg (y 1)]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simpa [ρ] using h1
      · simp [ρ]
      · simp [ρ]
    have hρid : ∀ y ∈ R, ρ y = y := by
      intro y hy
      funext i
      fin_cases i
      · simp [ρ]
      · simp [ρ, show y 1 = 0 from hy.2]
    obtain ⟨Fr, hFrc, hFri, hFrB, hFrR⟩ :=
      main (m - ℓ - 1) ι hι (by omega) R ρ hRB hρc hρm hρid
    refine ⟨Fr, hFrc, hFri, ?_, ?_⟩
    · intro y hy hy1 j _
      rw [hFrR y ⟨hy, hy1⟩]
    · intro y hy hy1 j hj
      have := hFrB y ⟨hy, Or.inr hy1⟩ ⟨(j : ℕ) - (ℓ - 1), by have := j.isLt; omega⟩
      have hj' : ι ⟨(j : ℕ) - (ℓ - 1), by have := j.isLt; omega⟩ = j := by
        ext; simp [ι]; omega
      rwa [hj'] at this

end DifferentialGeometry.Topology
end

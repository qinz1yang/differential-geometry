module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic
public import DifferentialGeometry.Analysis.Convex.MatrixRayleigh
public import DifferentialGeometry.Analysis.Convex.SupportFunction

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Convex

open Filter
open DifferentialGeometry.Analysis.InnerProductSpace
open scoped BigOperators Matrix.Norms.Frobenius

def spectralRegion (φ : ℝ → ℝ) : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  {A | A.IsHermitian ∧ A.trace ≥ φ (max (-minimumRayleighQuotient3 A) 0)}

def spectralRegionEuclidean (φ : ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin 3 × Fin 3)) :=
  {A | euclideanToMatrix A ∈ spectralRegion φ}

theorem mem_spectralRegionEuclidean_iff {φ : ℝ → ℝ}
    (A : EuclideanSpace ℝ (Fin 3 × Fin 3)) :
    A ∈ spectralRegionEuclidean φ ↔ euclideanToMatrix A ∈ spectralRegion φ :=
  Iff.rfl

theorem diagonal_mem_setOf_trace_ge_barrier {φ : ℝ → ℝ} {X : ℝ}
    (hX : 0 ≤ X) (hφ : -3 * X ≤ φ X) :
    Matrix.diagonal ![φ X + 2 * X, -X, -X] ∈
      {A : Matrix (Fin 3) (Fin 3) ℝ | A.IsHermitian ∧
        A.trace ≥ φ (max (-minimumRayleighQuotient3 A) 0)} := by
  refine ⟨Matrix.isHermitian_diagonal _, ?_⟩
  have h21 : -X ≤ φ X + 2 * X := by nlinarith
  have hmin : minimumRayleighQuotient3
      (Matrix.diagonal ![φ X + 2 * X, -X, -X]) = -X :=
    minimumRayleighQuotient3_diagonal_eq_last (φ X + 2 * X) (-X) (-X) h21 le_rfl
  have htrace : (Matrix.diagonal ![φ X + 2 * X, -X, -X]).trace = φ X := by
    rw [Matrix.trace_diagonal, Fin.sum_univ_three]
    change (φ X + 2 * X) + (-X) + (-X) = φ X
    ring
  rw [hmin, htrace]
  have hmax : max (-(-X)) 0 = X := by
    rw [neg_neg, max_eq_left hX]
  rw [hmax]

theorem spectralRegion_conj_mem {φ : ℝ → ℝ}
    {A Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q * Q.transpose = 1) (hA : A ∈ spectralRegion φ) :
    Q.transpose * A * Q ∈ spectralRegion φ := by
  rcases hA with ⟨hAh, hbar⟩
  have hB : (Q.transpose * A * Q).IsHermitian := by
    have hconj : (Q.conjTranspose * A * Q).IsHermitian :=
      Matrix.isHermitian_conjTranspose_mul_mul Q hAh
    simpa using hconj
  refine ⟨hB, ?_⟩
  have htrace : (Q.transpose * A * Q).trace = A.trace := by
    have hcyc := Matrix.trace_mul_cycle Q.transpose A Q
    rw [hQ] at hcyc
    simpa [Matrix.one_mul] using hcyc
  have hchar : (Q.transpose * A * Q).charpoly = A.charpoly := by
    have hmul := Matrix.charpoly_mul_comm Q.transpose (A * Q)
    rw [show Q.transpose * (A * Q) = Q.transpose * A * Q by
      simp [Matrix.mul_assoc]] at hmul
    rw [hmul]
    rw [show (A * Q) * Q.transpose = A * (Q * Q.transpose) by
      simp [Matrix.mul_assoc]]
    rw [hQ, Matrix.mul_one]
  have heig := eigenvalues₀_eq_of_charpoly_eq_real hB hAh hchar
  rw [minimumRayleighQuotient3_eq_min_eigenvalue hB, htrace, heig,
    ← minimumRayleighQuotient3_eq_min_eigenvalue hAh]
  exact hbar

theorem spectralRegion_orthogonal_conj {φ : ℝ → ℝ}
    {A Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ1 : Q.transpose * Q = 1) (hQ2 : Q * Q.transpose = 1) :
    A ∈ spectralRegion φ ↔ Q.transpose * A * Q ∈ spectralRegion φ := by
  constructor
  · intro hA
    exact spectralRegion_conj_mem hQ2 hA
  · intro hB
    have hQ2' : Q.transpose * Q.transpose.transpose = 1 := by
      simpa using hQ1
    have hconj := spectralRegion_conj_mem (φ := φ)
      (A := Q.transpose * A * Q) (Q := Q.transpose) hQ2' hB
    have hmat : Q * (Q.transpose * A * Q) * Q.transpose = A := by
      rw [show Q * (Q.transpose * A * Q) * Q.transpose =
          ((Q * Q.transpose) * A) * (Q * Q.transpose) by
        repeat rw [Matrix.mul_assoc]]
      rw [hQ2]
      simp only [Matrix.one_mul, Matrix.mul_one]
    simpa [Matrix.transpose_transpose, hmat] using hconj

theorem inner_le_eigen_bound_of_isHermitian
    {S A : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.IsHermitian) (hA : A.IsHermitian) :
    inner ℝ (matrixToEuclidean S) (matrixToEuclidean A) ≤
      hS.eigenvalues₀ 0 * A.trace +
        (2 * hS.eigenvalues₀ 0 - hS.eigenvalues₀ 1 - hS.eigenvalues₀ 2) *
          max (-minimumRayleighQuotient3 A) 0 := by
  rcases hermitian_orthogonal_diagonalization hS with ⟨O, hO, hdiag⟩
  let n : Fin 3 → ℝ := fun i => hS.eigenvalues₀ i
  have hn : Antitone n := by
    intro i j hij
    exact hS.eigenvalues₀_antitone hij
  let B : Matrix (Fin 3) (Fin 3) ℝ := O.transpose * A * O
  have hB : B.IsHermitian := by
    have hconj : (O.conjTranspose * A * O).IsHermitian :=
      Matrix.isHermitian_conjTranspose_mul_mul O hA
    simpa [B] using hconj
  have hdiag' : O.transpose * S * O = Matrix.diagonal n := by
    change O.transpose * S * O = Matrix.diagonal (fun i => hS.eigenvalues₀ i)
    exact hdiag
  have hinner : inner ℝ (matrixToEuclidean S) (matrixToEuclidean A) =
      inner ℝ (matrixToEuclidean (Matrix.diagonal n)) (matrixToEuclidean B) := by
    rw [inner_matrixToEuclidean_orthogonal_conj S A O hO]
    rw [hdiag']
  have htrace : B.trace = A.trace := by
    have hcyc := Matrix.trace_mul_cycle O.transpose A O
    rw [hO] at hcyc
    simpa [B] using hcyc
  have heig : hB.eigenvalues₀ = hA.eigenvalues₀ :=
    eigenvalues₀_orthogonal_conj hA hO
  have hmin : minimumRayleighQuotient3 B = minimumRayleighQuotient3 A := by
    rw [minimumRayleighQuotient3_eq_min_eigenvalue hB,
      minimumRayleighQuotient3_eq_min_eigenvalue hA]
    exact congrFun heig 2
  have h := inner_diag_le_eigen_bound hn B hB
  rw [hinner]
  rw [← minimumRayleighQuotient3_eq_min_eigenvalue hB] at h
  rw [htrace, hmin] at h
  change inner ℝ (matrixToEuclidean (Matrix.diagonal n)) (matrixToEuclidean B) ≤
    n 0 * A.trace + (2 * n 0 - n 1 - n 2) * max (-minimumRayleighQuotient3 A) 0
  exact h

theorem convex_setOf_trace_ge_max_const_barrier {c : ℝ} {ψ : ℝ → ℝ} {x0 : ℝ}
    (hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) ψ)
    (hmono : MonotoneOn (fun x : ℝ => max c (ψ x)) (Set.Ici x0))
    (hle : ∀ x ∈ Set.Icc 0 x0, ψ x ≤ -3 * x) :
    Convex ℝ {A : Matrix (Fin 3) (Fin 3) ℝ | A.IsHermitian ∧
      A.trace ≥ max c (ψ (max (-minimumRayleighQuotient3 A) 0))} := by
  rw [convex_iff_forall_pos]
  intro A hA B hB a b ha hb hab
  rcases hA with ⟨hAh, hAb⟩
  rcases hB with ⟨hBh, hBb⟩
  let C : Matrix (Fin 3) (Fin 3) ℝ := a • A + b • B
  have hCh : C.IsHermitian := by
    have hA' : A.transpose = A := by simpa [Matrix.IsHermitian] using hAh
    have hB' : B.transpose = B := by simpa [Matrix.IsHermitian] using hBh
    change (a • A + b • B).conjTranspose = a • A + b • B
    simp [hA', hB']
  have hX : max (-minimumRayleighQuotient3 C) 0 ≤
      a * max (-minimumRayleighQuotient3 A) 0 +
        b * max (-minimumRayleighQuotient3 B) 0 := by
    have hconvX := (convex_neg_part_minimumRayleighQuotient3).2
      (x := A) (y := B) (by trivial) (by trivial) ha.le hb.le hab
    simpa [C, smul_eq_mul] using hconvX
  have htrC : C.trace = a * A.trace + b * B.trace := by
    simp [C, Matrix.trace_add, Matrix.trace_smul]
  have hmaxconv : max c (ψ (a * max (-minimumRayleighQuotient3 A) 0 +
        b * max (-minimumRayleighQuotient3 B) 0)) ≤
      a * max c (ψ (max (-minimumRayleighQuotient3 A) 0)) +
        b * max c (ψ (max (-minimumRayleighQuotient3 B) 0)) := by
    have hsup : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => max c (ψ x)) :=
      (convexOn_const c (convex_Ici 0)).sup hconv
    have hxA : max (-minimumRayleighQuotient3 A) 0 ∈ Set.Ici (0 : ℝ) := by
      rw [Set.mem_Ici]
      exact le_max_right _ _
    have hxB : max (-minimumRayleighQuotient3 B) 0 ∈ Set.Ici (0 : ℝ) := by
      rw [Set.mem_Ici]
      exact le_max_right _ _
    have h := hsup.2 hxA hxB ha.le hb.le hab
    simpa [smul_eq_mul] using h
  have hconv_le : max c (ψ (a * max (-minimumRayleighQuotient3 A) 0 +
        b * max (-minimumRayleighQuotient3 B) 0)) ≤ C.trace := by
    rw [htrC]
    exact hmaxconv.trans (add_le_add
      (mul_le_mul_of_nonneg_left hAb ha.le)
      (mul_le_mul_of_nonneg_left hBb hb.le))
  have hmain : max c (ψ (max (-minimumRayleighQuotient3 C) 0)) ≤ C.trace := by
    by_cases hx0 : x0 ≤ max (-minimumRayleighQuotient3 C) 0
    · have hmono' := hmono hx0 (hx0.trans hX) hX
      exact hmono'.trans hconv_le
    · have hlt : max (-minimumRayleighQuotient3 C) 0 < x0 := lt_of_not_ge hx0
      have hX0 : 0 ≤ max (-minimumRayleighQuotient3 C) 0 := le_max_right _ _
      have hleψ : ψ (max (-minimumRayleighQuotient3 C) 0) ≤
          -3 * max (-minimumRayleighQuotient3 C) 0 :=
        hle _ ⟨hX0, le_of_lt hlt⟩
      have hc_le : c ≤ C.trace :=
        (le_max_left c (ψ (a * max (-minimumRayleighQuotient3 A) 0 +
          b * max (-minimumRayleighQuotient3 B) 0))).trans hconv_le
      have hthree : -3 * max (-minimumRayleighQuotient3 C) 0 ≤ C.trace := by
        simpa using neg_three_mul_neg_part_minimumRayleighQuotient3_le_trace hCh
      exact max_le hc_le (hleψ.trans hthree)
  exact ⟨hCh, hmain⟩

private theorem bddAbove_linear_of_superlinear {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hsuper : Tendsto (fun X : ℝ => φ X / X) atTop atTop) {n c : ℝ} (hn : n < 0) :
    BddAbove {x : ℝ | ∃ X : ℝ, 0 ≤ X ∧ x = n * φ X + c * X} := by
  have hn0 : n ≠ 0 := ne_of_lt hn
  have htail : ∀ᶠ X : ℝ in atTop, n * φ X + c * X ≤ 0 := by
    have hK : ∀ᶠ X : ℝ in atTop, (-c) / n ≤ φ X / X :=
      hsuper.eventually_ge_atTop ((-c) / n)
    filter_upwards [hK, eventually_gt_atTop (0 : ℝ)] with X hX hX0
    have hmul : X * ((-c) / n) ≤ X * (φ X / X) :=
      mul_le_mul_of_nonneg_left hX hX0.le
    have hright : X * (φ X / X) = φ X := by
      rw [mul_comm]
      exact div_mul_cancel₀ (φ X) hX0.ne'
    have hφX : ((-c) / n) * X ≤ φ X := by
      rw [hright] at hmul
      linarith
    have hmul2 := mul_le_mul_of_nonpos_left hφX hn.le
    have hcoef : n * (((-c) / n) * X) = (-c) * X := by
      calc
        n * (((-c) / n) * X) = (n * ((-c) / n)) * X := by ring
        _ = (-c) * X := by
          rw [mul_comm n ((-c) / n), div_mul_cancel₀ (-c) hn0]
    rw [hcoef] at hmul2
    nlinarith
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.1 htail
  have hsum : Continuous (fun X : ℝ => n * φ X + c * X) :=
    (continuous_const.mul hφ).add (continuous_const.mul continuous_id)
  have hbdd := isCompact_Icc.bddAbove_image (hsum.continuousOn (s := Set.Icc 0 X₁))
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨max C 0, ?_⟩
  rintro x ⟨X, hX, rfl⟩
  by_cases hle : X ≤ X₁
  · exact (hC ⟨X, ⟨hX, hle⟩, rfl⟩).trans (le_max_left _ _)
  · have hX₁le : X₁ ≤ X := le_of_lt (lt_of_not_ge hle)
    exact (hX₁ X hX₁le).trans (le_max_right _ _)

theorem isClosed_setOf_trace_ge_barrier {T : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : ContinuousOn (fun p : ℝ × ℝ => φ p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.Ici (0 : ℝ))) :
    IsClosed {p : ℝ × Matrix (Fin 3) (Fin 3) ℝ | p.1 ∈ Set.Icc 0 T ∧
      p.2.IsHermitian ∧
      p.2.trace ≥ φ p.1 (max (-minimumRayleighQuotient3 p.2) 0)} := by
  let D : Set (ℝ × Matrix (Fin 3) (Fin 3) ℝ) :=
    {q | q.1 ∈ Set.Icc 0 T ∧ q.2.IsHermitian}
  let Xfun : ℝ × Matrix (Fin 3) (Fin 3) ℝ → ℝ :=
    fun q => max (-minimumRayleighQuotient3 q.2) 0
  let g : ℝ × Matrix (Fin 3) (Fin 3) ℝ → ℝ :=
    fun q => q.2.trace - φ q.1 (Xfun q)
  have hDclosed : IsClosed D := by
    have h1 : IsClosed {q : ℝ × Matrix (Fin 3) (Fin 3) ℝ | q.1 ∈ Set.Icc 0 T} :=
      isClosed_Icc.preimage continuous_fst
    have h2 : IsClosed {q : ℝ × Matrix (Fin 3) (Fin 3) ℝ | q.2.IsHermitian} := by
      have hEq : IsClosed {q : ℝ × Matrix (Fin 3) (Fin 3) ℝ | q.2.transpose = q.2} :=
        isClosed_eq (continuous_snd.matrix_transpose) continuous_snd
      convert hEq using 1
      ext q
      simp [Matrix.IsHermitian]
    exact h1.inter h2
  have hXcont : Continuous Xfun := by
    dsimp [Xfun]
    exact (continuous_minimumRayleighQuotient3.comp continuous_snd).neg.max
      (continuous_const (y := (0 : ℝ)))
  have hmap : ContinuousOn (fun q : ℝ × Matrix (Fin 3) (Fin 3) ℝ => (q.1, Xfun q)) D :=
    (continuous_fst.prodMk hXcont).continuousOn
  have hmaps : Set.MapsTo (fun q : ℝ × Matrix (Fin 3) (Fin 3) ℝ => (q.1, Xfun q))
      D (Set.Icc 0 T ×ˢ Set.Ici (0 : ℝ)) := by
    intro q hq
    have hX0 : Xfun q ∈ Set.Ici (0 : ℝ) := by
      rw [Set.mem_Ici]
      dsimp [Xfun]
      exact le_max_right _ _
    exact ⟨hq.1, hX0⟩
  have hφcomp : ContinuousOn (fun q : ℝ × Matrix (Fin 3) (Fin 3) ℝ =>
      φ q.1 (Xfun q)) D := hφ.comp hmap hmaps
  have htrace : ContinuousOn (fun q : ℝ × Matrix (Fin 3) (Fin 3) ℝ => q.2.trace) D :=
    continuous_snd.matrix_trace.continuousOn
  have hg : ContinuousOn g D := htrace.sub hφcomp
  have hS : {p : ℝ × Matrix (Fin 3) (Fin 3) ℝ | p.1 ∈ Set.Icc 0 T ∧
      p.2.IsHermitian ∧
      p.2.trace ≥ φ p.1 (max (-minimumRayleighQuotient3 p.2) 0)} =
      D ∩ g ⁻¹' Set.Ici (0 : ℝ) := by
    ext p
    constructor
    · intro hp
      exact ⟨⟨hp.1, hp.2.1⟩, sub_nonneg.mpr hp.2.2⟩
    · intro hp
      exact ⟨hp.1.1, hp.1.2, sub_nonneg.mp hp.2⟩
  rw [hS]
  exact hg.preimage_isClosed_of_isClosed hDclosed isClosed_Ici

theorem exists_mem_setOf_trace_ge_barrier_dist_le {φ : ℝ → ℝ → ℝ} {tau' : ℝ}
    {q : Matrix (Fin 3) (Fin 3) ℝ} (hq : q.IsHermitian) :
    ∃ q' : Matrix (Fin 3) (Fin 3) ℝ, q'.IsHermitian ∧
      q'.trace ≥ φ tau' (max (-minimumRayleighQuotient3 q') 0) ∧
      ‖matrixToEuclidean (q' - q)‖ ≤
        9 * max (φ tau' (max (-minimumRayleighQuotient3 q) 0) - q.trace) 0 := by
  let X : ℝ := max (-minimumRayleighQuotient3 q) 0
  let s : ℝ := q.trace
  let c : ℝ := max (φ tau' X - s) 0
  have hcge0 : 0 ≤ c := by
    dsimp [c]
    exact le_max_right _ _
  let lam : Fin 3 → ℝ := fun i => hq.eigenvalues₀ i
  let d : Fin 3 → ℝ := ![lam 0 + c, lam 1 + c, lam 2]
  rcases hermitian_orthogonal_diagonalization hq with ⟨O, hO, hdiag⟩
  have hO' : O.transpose * O = 1 := matrixTransposeMul_orthogonal O hO
  let q' : Matrix (Fin 3) (Fin 3) ℝ := O * Matrix.diagonal d * O.transpose
  have hdanti : Antitone d := by
    have h10 : lam 1 ≤ lam 0 := hq.eigenvalues₀_antitone (by decide : (0 : Fin 3) ≤ 1)
    have h20 : lam 2 ≤ lam 0 := hq.eigenvalues₀_antitone (by decide : (0 : Fin 3) ≤ 2)
    have h21 : lam 2 ≤ lam 1 := hq.eigenvalues₀_antitone (by decide : (1 : Fin 3) ≤ 2)
    have hc : 0 ≤ c := le_max_right _ _
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢ <;> linarith
  have hDherm : (Matrix.diagonal d).IsHermitian := Matrix.isHermitian_diagonal d
  have heigD : (Matrix.isHermitian_diagonal d).eigenvalues₀ = d :=
    diagonal_eigenvalues₀_eq_of_antitone d hdanti
  have hq'herm : q'.IsHermitian := by
    have hconj : ((O.transpose).conjTranspose * Matrix.diagonal d * O.transpose).IsHermitian :=
      Matrix.isHermitian_conjTranspose_mul_mul O.transpose hDherm
    simpa [q'] using hconj
  have hdiag' : O.transpose * q * O = Matrix.diagonal lam := by
    change O.transpose * q * O = Matrix.diagonal (fun i => hq.eigenvalues₀ i)
    exact hdiag
  have hqeq : q = O * Matrix.diagonal lam * O.transpose := by
    calc
      q = O * (O.transpose * q * O) * O.transpose := by
        rw [show O * (O.transpose * q * O) * O.transpose =
            (O * O.transpose) * q * (O * O.transpose) by
          repeat rw [Matrix.mul_assoc]]
        rw [hO]
        simp
      _ = O * Matrix.diagonal lam * O.transpose := by rw [hdiag']
  have htraceq : q.trace = lam 0 + lam 1 + lam 2 := by
    have htrace : q.trace = ∑ i : Fin 3, hq.eigenvalues i :=
      Matrix.IsHermitian.trace_eq_sum_eigenvalues hq
    have hperm : (∑ i : Fin 3, hq.eigenvalues i) = ∑ j : Fin 3, lam j := by
      let e : Fin 3 ≃ Fin 3 := Fintype.equivOfCardEq (Fintype.card_fin 3)
      have hstep : (∑ i : Fin 3, hq.eigenvalues i) =
          ∑ i : Fin 3, lam (e.symm i) := by
        simp [Matrix.IsHermitian.eigenvalues, e, lam]
        rfl
      rw [hstep]
      refine Finset.sum_bij (fun i _hi => e.symm i) (fun a ha => by simp) ?inj ?surj ?h
      · intro a₁ ha₁ a₂ ha₂ h
        exact e.symm.injective h
      · intro b hb
        exact ⟨e b, by simp, by simp⟩
      · intro a ha
        rfl
    rw [htrace, hperm, Fin.sum_univ_three]
  have htraceq' : q'.trace = s + 2 * c := by
    dsimp [q']
    have hcyc := Matrix.trace_mul_cycle O (Matrix.diagonal d) O.transpose
    rw [hcyc, hO', Matrix.one_mul, Matrix.trace_diagonal, Fin.sum_univ_three]
    dsimp [d, s]
    rw [htraceq]
    ring
  have hminq : minimumRayleighQuotient3 q = lam 2 := by
    rw [minimumRayleighQuotient3_eq_min_eigenvalue hq]
    rfl
  have hchar' : q'.charpoly = (Matrix.diagonal d).charpoly := by
    dsimp [q']
    exact charpoly_orthogonal_conj (S := Matrix.diagonal d) (O := O.transpose)
      (by simpa using hO')
  have heig' : hq'herm.eigenvalues₀ = (Matrix.isHermitian_diagonal d).eigenvalues₀ :=
    eigenvalues₀_eq_of_charpoly_eq_real hq'herm hDherm hchar'
  have hmin' : minimumRayleighQuotient3 q' = lam 2 := by
    rw [minimumRayleighQuotient3_eq_min_eigenvalue hq'herm, heig', heigD]
    dsimp [d]
  have hX' : max (-minimumRayleighQuotient3 q') 0 = X := by
    dsimp [X]
    rw [hmin', hminq]
  refine ⟨q', hq'herm, ?_, ?_⟩
  · rw [htraceq', hX']
    dsimp [c, s, X]
    by_cases h : φ tau' (max (-minimumRayleighQuotient3 q) 0) ≤ q.trace
    · rw [max_eq_right (sub_nonpos.mpr h)]
      linarith
    · have h' : q.trace < φ tau' (max (-minimumRayleighQuotient3 q) 0) := lt_of_not_ge h
      rw [max_eq_left (sub_nonneg.mpr h'.le)]
      linarith
  · have hsub : q' - q = O * (Matrix.diagonal d - Matrix.diagonal lam) * O.transpose := by
      dsimp [q']
      rw [hqeq]
      noncomm_ring
    have hO₂sq : ‖O‖ ^ 2 = (3 : ℝ) := by
      rw [Matrix.frobenius_norm_def, sq]
      rw [← Real.sqrt_eq_rpow]
      have hS : 0 ≤ (∑ i : Fin 3, ∑ j : Fin 3, ‖O i j‖ ^ (2 : ℝ)) :=
        Finset.sum_nonneg (fun i hi => Finset.sum_nonneg (fun j hj => by positivity))
      rw [← sq, Real.sq_sqrt hS]
      have hsum : (∑ i : Fin 3, ∑ j : Fin 3, ‖O i j‖ ^ (2 : ℝ)) =
          (∑ i : Fin 3, (O * O.transpose) i i) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        calc
          (∑ j : Fin 3, ‖O i j‖ ^ (2 : ℝ)) = ∑ j : Fin 3, O i j * O i j := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            simp [Real.norm_eq_abs, pow_two]
          _ = ∑ j : Fin 3, O i j * (O.transpose j i) := by rfl
          _ = (O * O.transpose) i i :=
            (Matrix.mul_apply (M := O) (N := O.transpose) (k := i) (i := i)).symm
      have ht : (∑ i : Fin 3, (O * O.transpose) i i) = (3 : ℝ) := by
        rw [hO]
        simp
      rw [hsum, ht]
    have hOle : ‖O‖ ≤ 2 := by nlinarith [hO₂sq, norm_nonneg O]
    have hOtle : ‖O.transpose‖ ≤ 2 := by
      rw [Matrix.frobenius_norm_transpose]
      exact hOle
    have hd_norm : ‖Matrix.diagonal d - Matrix.diagonal lam‖ ≤ 2 * c := by
      rw [Matrix.diagonal_sub]
      have hD : d - lam = ![c, c, 0] := by
        funext i
        fin_cases i <;> simp [d]
      change ‖Matrix.diagonal (d - lam)‖ ≤ 2 * c
      rw [hD, Matrix.frobenius_norm_diagonal]
      have hsum : (∑ i : Fin 3, ‖(![c, c, 0] : Fin 3 → ℝ) i‖ ^ 2) = 2 * c ^ 2 := by
        rw [Fin.sum_univ_three]
        simp [sq_abs, Real.norm_eq_abs]
        ring
      have hcge : 0 ≤ c := le_max_right _ _
      have hnorm : ‖WithLp.toLp 2 (![c, c, 0] : Fin 3 → ℝ)‖ =
          Real.sqrt (2 * c ^ 2) := by
        rw [PiLp.norm_eq_of_L2]
        rw [show (∑ i : Fin 3,
            ‖(WithLp.toLp 2 (![c, c, 0] : Fin 3 → ℝ)).ofLp i‖ ^ 2) =
            (∑ i : Fin 3, ‖(![c, c, 0] : Fin 3 → ℝ) i‖ ^ 2) by simp]
        rw [hsum, Real.sqrt_eq_rpow]
      rw [hnorm]
      have h₁ : Real.sqrt (2 * c ^ 2) ≤ Real.sqrt ((2 * c) ^ 2) :=
        (Real.sqrt_le_sqrt_iff (by positivity : 0 ≤ (2 * c) ^ 2)).2 (by nlinarith)
      rwa [Real.sqrt_sq (by positivity : 0 ≤ 2 * c)] at h₁
    have hnorm : ‖q' - q‖ ≤ 9 * c := by
      rw [hsub]
      calc
        ‖O * (Matrix.diagonal d - Matrix.diagonal lam) * O.transpose‖
            ≤ ‖O * (Matrix.diagonal d - Matrix.diagonal lam)‖ * ‖O.transpose‖ :=
              Matrix.frobenius_norm_mul _ _
        _ ≤ (‖O‖ * ‖Matrix.diagonal d - Matrix.diagonal lam‖) * ‖O.transpose‖ := by
              exact mul_le_mul_of_nonneg_right
                (Matrix.frobenius_norm_mul O _) (norm_nonneg _)
        _ ≤ (2 * (2 * c)) * 2 := by
              exact mul_le_mul (mul_le_mul hOle hd_norm (norm_nonneg _) (by positivity))
                hOtle (by positivity) (by positivity)
        _ ≤ 9 * c := by nlinarith [hcge0]
    calc
      ‖matrixToEuclidean (q' - q)‖ = ‖q' - q‖ := matrixToEuclidean_norm _
      _ ≤ 9 * c := hnorm
      _ = 9 * max (φ tau' (max (-minimumRayleighQuotient3 q) 0) - q.trace) 0 := by
        rfl

theorem finiteSupportDirections_setOf_trace_ge_barrier {φ : ℝ → ℝ}
    (hφ : Continuous φ)
    (hsuper : Tendsto (fun X : ℝ => φ X / X) atTop atTop)
    (v : EuclideanSpace ℝ (Fin 3 × Fin 3)) :
    v ∈ finiteSupportDirections {A : EuclideanSpace ℝ (Fin 3 × Fin 3) |
      (euclideanToMatrix A).IsHermitian ∧
      (euclideanToMatrix A).trace ≥
        φ (max (-minimumRayleighQuotient3 (euclideanToMatrix A)) 0)} ↔
      (euclideanMatrixSymmetrization_isHermitian v).eigenvalues₀ 0 < 0 ∨
        euclideanMatrixSymmetrization v = 0 := by
  let S : Matrix (Fin 3) (Fin 3) ℝ := euclideanMatrixSymmetrization v
  have hS : S.IsHermitian := euclideanMatrixSymmetrization_isHermitian v
  let n : Fin 3 → ℝ := fun i => hS.eigenvalues₀ i
  have hnanti : Antitone n := by
    intro i j hij
    exact hS.eigenvalues₀_antitone hij
  have htransfer : v ∈ finiteSupportDirections (spectralRegionEuclidean φ) ↔
      BddAbove {x : ℝ | ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A ∈ spectralRegion φ ∧
        x = inner ℝ (matrixToEuclidean S) (matrixToEuclidean A)} := by
    constructor
    · intro hv
      rcases hv with ⟨C, hC⟩
      refine ⟨C, ?_⟩
      rintro x ⟨A, hA, rfl⟩
      have hinner := inner_matrixToEuclidean_symm v A hA.1
      have hAle : inner ℝ v (matrixToEuclidean A) ≤ C :=
        hC ⟨matrixToEuclidean A, (mem_spectralRegionEuclidean_iff _).2 hA, rfl⟩
      rwa [hinner] at hAle
    · intro hb
      rcases hb with ⟨C, hC⟩
      refine ⟨C, ?_⟩
      rintro x ⟨B, hB, rfl⟩
      have hA : euclideanToMatrix B ∈ spectralRegion φ :=
        (mem_spectralRegionEuclidean_iff B).1 hB
      have hinner := inner_matrixToEuclidean_symm v (euclideanToMatrix B) hA.1
      have hle : inner ℝ (matrixToEuclidean S) (matrixToEuclidean (euclideanToMatrix B)) ≤ C :=
        hC ⟨euclideanToMatrix B, hA, rfl⟩
      rwa [← hinner] at hle
  have hrot : BddAbove {x : ℝ | ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
        A ∈ spectralRegion φ ∧
        x = inner ℝ (matrixToEuclidean S) (matrixToEuclidean A)} ↔
      BddAbove {x : ℝ | ∃ B : Matrix (Fin 3) (Fin 3) ℝ,
        B ∈ spectralRegion φ ∧
        x = inner ℝ (matrixToEuclidean (Matrix.diagonal n)) (matrixToEuclidean B)} := by
    rcases hermitian_orthogonal_diagonalization hS with ⟨O, hO, hdiag⟩
    have hO' : O.transpose * O = 1 := matrixTransposeMul_orthogonal O hO
    have hdiag' : O.transpose * S * O = Matrix.diagonal n := by
      change O.transpose * S * O = Matrix.diagonal (fun i => hS.eigenvalues₀ i)
      exact hdiag
    have hset : {x : ℝ | ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A ∈ spectralRegion φ ∧
        x = inner ℝ (matrixToEuclidean S) (matrixToEuclidean A)} =
        {x : ℝ | ∃ B : Matrix (Fin 3) (Fin 3) ℝ, B ∈ spectralRegion φ ∧
        x = inner ℝ (matrixToEuclidean (Matrix.diagonal n)) (matrixToEuclidean B)} := by
      ext x
      constructor
      · rintro ⟨A, hA, rfl⟩
        refine ⟨O.transpose * A * O, spectralRegion_conj_mem hO hA, ?_⟩
        rw [inner_matrixToEuclidean_orthogonal_conj S A O hO, hdiag']
      · rintro ⟨B, hB, rfl⟩
        refine ⟨O * B * O.transpose, ?_, ?_⟩
        · have h := spectralRegion_conj_mem (Q := O.transpose) hO' hB
          simpa using h
        · rw [inner_matrixToEuclidean_orthogonal_conj S (O * B * O.transpose) O hO]
          rw [hdiag']
          have hmat : O.transpose * (O * B * O.transpose) * O = B := by
            rw [show O.transpose * (O * B * O.transpose) * O =
                ((O.transpose * O) * B) * (O.transpose * O) by
              repeat rw [Matrix.mul_assoc]]
            rw [hO']
            simp
          rw [hmat]
    rw [hset]
  have hdiag_bdd : BddAbove {x : ℝ | ∃ B : Matrix (Fin 3) (Fin 3) ℝ,
        B ∈ spectralRegion φ ∧
        x = inner ℝ (matrixToEuclidean (Matrix.diagonal n)) (matrixToEuclidean B)} ↔
      n 0 < 0 ∨ S = 0 := by
    constructor
    · intro hb
      by_contra h
      push Not at h
      rcases h with ⟨hn0, hSne⟩
      rcases hb with ⟨C, hC⟩
      have h10 : n 1 ≤ n 0 := hnanti (by decide : (0 : Fin 3) ≤ 1)
      have h20 : n 2 ≤ n 0 := hnanti (by decide : (0 : Fin 3) ≤ 2)
      let c : ℝ := 2 * n 0 - n 1 - n 2
      have hF : Tendsto (fun s : ℝ => n 0 * φ s + c * s) atTop atTop := by
        by_cases hn0pos : 0 < n 0
        · have hK : ∀ᶠ s : ℝ in atTop, ((1 - c) / n 0) ≤ φ s / s :=
            hsuper.eventually_ge_atTop ((1 - c) / n 0)
          have hev : ∀ᶠ s : ℝ in atTop, s ≤ n 0 * φ s + c * s := by
            filter_upwards [hK, eventually_gt_atTop (0 : ℝ)] with s hs hs0
            have hmul : s * ((1 - c) / n 0) ≤ s * (φ s / s) :=
              mul_le_mul_of_nonneg_left hs hs0.le
            have hright : s * (φ s / s) = φ s := by
              rw [mul_comm]
              exact div_mul_cancel₀ (φ s) hs0.ne'
            have hφs : ((1 - c) / n 0) * s ≤ φ s := by
              rw [hright] at hmul
              linarith
            have hmul2 := mul_le_mul_of_nonneg_left hφs hn0pos.le
            have hcoef : n 0 * (((1 - c) / n 0) * s) = (1 - c) * s := by
              calc
                n 0 * (((1 - c) / n 0) * s) = (n 0 * ((1 - c) / n 0)) * s := by ring
                _ = (1 - c) * s := by
                  rw [mul_comm (n 0) ((1 - c) / n 0), div_mul_cancel₀ (1 - c) hn0pos.ne']
            rw [hcoef] at hmul2
            nlinarith
          exact tendsto_atTop_mono' atTop hev tendsto_id
        · have hn0zero : n 0 = 0 := le_antisymm (le_of_not_gt hn0pos) hn0
          have hsum_nonpos : n 1 + n 2 ≤ 0 := by linarith
          have hsum_ne : n 1 + n 2 ≠ 0 := by
            intro hzero
            have h1eq : n 1 = 0 := by linarith
            have h2eq : n 2 = 0 := by linarith
            have hnzero : n = 0 := by
              funext i
              fin_cases i <;> simp [hn0zero, h1eq, h2eq]
            rcases hermitian_orthogonal_diagonalization hS with ⟨O, hO, hdiag⟩
            have hO' : O.transpose * O = 1 := matrixTransposeMul_orthogonal O hO
            have hdiag' : O.transpose * S * O = Matrix.diagonal n := by
              change O.transpose * S * O = Matrix.diagonal (fun i => hS.eigenvalues₀ i)
              exact hdiag
            apply hSne
            calc
              S = O * (O.transpose * S * O) * O.transpose := by
                rw [show O * (O.transpose * S * O) * O.transpose =
                    (O * O.transpose) * S * (O * O.transpose) by
                  repeat rw [Matrix.mul_assoc]]
                rw [hO]
                simp
              _ = O * Matrix.diagonal n * O.transpose := by rw [hdiag']
              _ = 0 := by
                rw [hnzero]
                simp
          have hsum_neg : n 1 + n 2 < 0 := lt_of_le_of_ne hsum_nonpos hsum_ne
          have hcoefpos : 0 < -(n 1 + n 2) := by linarith
          have hFzero : Tendsto (fun s : ℝ => -(n 1 + n 2) * s) atTop atTop :=
            (tendsto_const_mul_atTop_of_pos hcoefpos).2 tendsto_id
          have hfun : (fun s : ℝ => n 0 * φ s + c * s) =
              fun s : ℝ => -(n 1 + n 2) * s := by
            funext s
            dsimp [c]
            rw [hn0zero]
            ring
          rw [hfun]
          exact hFzero
      have hφnonneg : ∀ᶠ s : ℝ in atTop, 0 ≤ φ s := by
        have hge : ∀ᶠ s : ℝ in atTop, (0 : ℝ) ≤ φ s / s :=
          hsuper.eventually_ge_atTop 0
        filter_upwards [hge, eventually_gt_atTop (0 : ℝ)] with s hs hs0
        have hm := mul_nonneg hs0.le hs
        have hm' : 0 ≤ (φ s / s) * s := by simpa [mul_comm] using hm
        rwa [div_mul_cancel₀ (φ s) hs0.ne'] at hm' 
      have hev : ∀ᶠ s : ℝ in atTop,
          C < n 0 * φ s + c * s ∧ 0 ≤ φ s ∧ 0 ≤ s := by
        filter_upwards [hF.eventually_gt_atTop C, hφnonneg,
          eventually_ge_atTop (0 : ℝ)] with s hsC hsφ hs0
        exact ⟨hsC, hsφ, hs0⟩
      obtain ⟨s, hsC, hsφ, hs0⟩ := hev.exists
      let Bs : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![φ s + 2 * s, -s, -s]
      have hBs : Bs ∈ spectralRegion φ := by
        dsimp [Bs, spectralRegion]
        exact diagonal_mem_setOf_trace_ge_barrier hs0 (by nlinarith)
      have hval : inner ℝ (matrixToEuclidean (Matrix.diagonal n)) (matrixToEuclidean Bs) =
          n 0 * φ s + c * s := by
        rw [inner_diag_diag]
        dsimp [Bs, c]
        rw [Fin.sum_univ_three]
        simp
        ring
      have hle := hC ⟨Bs, hBs, rfl⟩
      rw [hval] at hle
      exact (not_lt_of_ge hle) hsC
    · rintro (hneg | hzero)
      · rcases bddAbove_linear_of_superlinear hφ hsuper hneg
          (c := 2 * n 0 - n 1 - n 2) with ⟨C, hC⟩
        refine ⟨C, ?_⟩
        rintro x ⟨B, hB, rfl⟩
        have hmin : minimumRayleighQuotient3 B = hB.1.eigenvalues₀ 2 :=
          minimumRayleighQuotient3_eq_min_eigenvalue hB.1
        have hle := inner_diag_le_eigen_bound hnanti B hB.1
        rw [← hmin] at hle
        have htrace := hB.2
        have hmul := mul_le_mul_of_nonpos_left htrace hneg.le
        have hXnonneg : 0 ≤ max (-minimumRayleighQuotient3 B) 0 := le_max_right _ _
        have hbound := hC ⟨max (-minimumRayleighQuotient3 B) 0, hXnonneg, rfl⟩
        nlinarith
      · refine ⟨0, ?_⟩
        rintro x ⟨B, hB, rfl⟩
        rcases hermitian_orthogonal_diagonalization hS with ⟨O, hO, hdiag⟩
        have hdiag' : O.transpose * S * O = Matrix.diagonal n := by
          change O.transpose * S * O = Matrix.diagonal (fun i => hS.eigenvalues₀ i)
          exact hdiag
        have hdiagzero : Matrix.diagonal n = 0 := by
          have hz : O.transpose * S * O = 0 := by
            rw [hzero]
            simp
          rwa [hdiag'] at hz
        have hme : matrixToEuclidean (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
          ext ij
          simp [matrixToEuclidean]
        rw [hdiagzero, hme]
        simp
  rw [show v ∈ finiteSupportDirections {A : EuclideanSpace ℝ (Fin 3 × Fin 3) |
      (euclideanToMatrix A).IsHermitian ∧
      (euclideanToMatrix A).trace ≥
        φ (max (-minimumRayleighQuotient3 (euclideanToMatrix A)) 0)} ↔
      v ∈ finiteSupportDirections (spectralRegionEuclidean φ) from iff_of_eq rfl]
  rw [htransfer, hrot, hdiag_bdd]
  constructor
  · rintro (hneg | hzero)
    · exact Or.inl hneg
    · exact Or.inr hzero
  · rintro (hneg | hzero)
    · exact Or.inl hneg
    · exact Or.inr hzero

end DifferentialGeometry.Analysis.Convex

end

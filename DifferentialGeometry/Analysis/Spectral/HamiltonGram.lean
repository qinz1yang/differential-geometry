module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import DifferentialGeometry.Analysis.LinearAlgebra.QuadraticForm.GramFactorization

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Spectral

open scoped BigOperators RealInnerProductSpace
open DifferentialGeometry.Tensor.QuadraticForm

theorem exists_finite_gram_factorization
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace Real V]
    [FiniteDimensional Real V] (T : V →L[Real] V)
    (hT : T.IsPositive) :
    ∃ (m : Nat) (v : Fin m → V),
      T = ∑ i, InnerProductSpace.rankOne Real (v i) (v i) := by
  exact (ContinuousLinearMap.isPositive_iff_eq_sum_rankOne).mp hT

theorem finite_gram_factorization_quadratic
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace Real V]
    [FiniteDimensional Real V] (T : V →L[Real] V)
    (hT : T.IsPositive) :
    ∃ (m : Nat) (v : Fin m → V), ∀ z : V,
      inner Real (T z) z = ∑ i, (inner Real (v i) z) ^ 2 := by
  obtain ⟨m, v, hv⟩ := exists_finite_gram_factorization T hT
  refine ⟨m, v, ?_⟩
  intro z
  rw [hv]
  simp only [sum_apply, InnerProductSpace.rankOne_apply, sum_inner]
  simp_rw [real_inner_smul_left]
  ring_nf

def hamiltonGramK {ι κ : Type*} [Fintype κ]
    (Y : κ → ι → ι → Real) (a b c d : ι) : Real :=
  ∑ r, Y r a b * Y r c d

def hamiltonGramP {ι κ : Type*} [Fintype κ]
    (Y : κ → ι → ι → Real) (X : κ → ι → Real) (a b c : ι) : Real :=
  ∑ r, Y r a b * X r c

def hamiltonGramM {ι κ : Type*} [Fintype κ]
    (X : κ → ι → Real) (a b : ι) : Real :=
  ∑ r, X r a * X r b

def hamiltonGramLinearTerm {ι κ : Type*} [Fintype ι]
    (Y : κ → ι → ι → Real) (X : κ → ι → Real)
    (U : ι → ι → Real) (W : ι → Real) (r : κ) : Real :=
  (∑ a, ∑ b, Y r a b * U a b) + ∑ c, X r c * W c

def hamiltonGramQuadratic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : κ → ι → ι → Real) (X : κ → ι → Real)
    (U : ι → ι → Real) (W : ι → Real) : Real :=
  ∑ r, (hamiltonGramLinearTerm Y X U W r) ^ 2

def hamiltonGramReaction {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : κ → ι → ι → Real) (X : κ → ι → Real)
    (U : ι → ι → Real) (W : ι → Real) : Real :=
  ∑ r, ∑ s,
    ((∑ a, ∑ c, Y r a c * X s c * W a) -
      (∑ a, ∑ c, Y s a c * X r c * W a) -
      2 * (∑ a, ∑ b, ∑ c, Y r a c * Y s b c * U a b)) ^ 2

def hamiltonGramSigma {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : κ → ι → ι → Real) (X : κ → ι → Real)
    (U : ι → ι → Real) (W : ι → Real) (a b : ι) : Real :=
  ∑ r, Y r a b * hamiltonGramLinearTerm Y X U W r

def hamiltonQuadraticForm {ι : Type*} [Fintype ι]
    (K : ι → ι → ι → ι → Real) (P : ι → ι → ι → Real)
    (M : ι → ι → Real) (U : ι → ι → Real) (W : ι → Real) : Real :=
  (∑ a, ∑ b, ∑ c, ∑ d, K a b c d * U a b * U c d) +
    2 * (∑ a, ∑ b, ∑ c, P a b c * U a b * W c) +
    ∑ a, ∑ b, M a b * W a * W b

theorem exists_hamiltonGram_factorization
    {ι : Type*} [Fintype ι]
    (K : ι → ι → ι → ι → Real)
    (P : ι → ι → ι → Real)
    (M : ι → ι → Real)
    (hKPair : ∀ a b c d, K a b c d = K c d a b)
    (hKSkew : ∀ a b c d, K a b c d = -K b a c d)
    (hPSkew : ∀ a b c, P a b c = -P b a c)
    (hMSymm : ∀ a b, M a b = M b a)
    (hQ : ∀ (U : ι → ι → Real) (W : ι → Real),
      0 ≤ hamiltonQuadraticForm K P M U W) :
    ∃ (m : Nat) (Y : Fin m → ι → ι → Real) (X : Fin m → ι → Real),
      (∀ r a b, Y r a b = -Y r b a) ∧
      K = hamiltonGramK Y ∧
      P = hamiltonGramP Y X ∧
      M = hamiltonGramM X := by
  exact exists_gram_factorization K P M hKPair hKSkew hPSkew hMSymm hQ

def hamiltonReactionPolynomial {ι : Type*} [Fintype ι]
    (K : ι → ι → ι → ι → Real) (P : ι → ι → ι → Real)
    (M : ι → ι → Real) (U : ι → ι → Real) (W : ι → Real) : Real :=
  2 * ∑ a, ∑ b, ∑ c, ∑ d, K a c b d * M c d * W a * W b -
    2 * ∑ a, ∑ b, ∑ c, ∑ d, P a c d * P b d c * W a * W b +
    8 * ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
      K a d c e * P d b e * U a b * W c +
    4 * ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
      K a e c f * K b e d f * U a b * U c d

theorem hamiltonGram_quadratic_eq_hamiltonQuadraticForm
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : κ → ι → ι → Real) (X : κ → ι → Real)
    (U : ι → ι → Real) (W : ι → Real) :
    hamiltonGramQuadratic Y X U W =
      hamiltonQuadraticForm (hamiltonGramK Y) (hamiltonGramP Y X)
        (hamiltonGramM X) U W := by
  exact gramQuadratic_eq_blockQuadraticForm Y X U W

theorem hamiltonGramSigma_eq_block
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : κ → ι → ι → Real) (X : κ → ι → Real)
    (U : ι → ι → Real) (W : ι → Real) (a b : ι) :
    hamiltonGramSigma Y X U W a b =
      (∑ c, hamiltonGramP Y X a b c * W c) +
        ∑ c, ∑ d, hamiltonGramK Y a b c d * U c d := by
  unfold hamiltonGramSigma hamiltonGramLinearTerm hamiltonGramP hamiltonGramK
  simp_rw [Finset.sum_mul]
  simp_rw [mul_add, Finset.mul_sum]
  rw [Finset.sum_add_distrib]
  have hX :
      (∑ x, ∑ i, Y x a b * (X x i * W i)) =
        ∑ x, ∑ i, Y i a b * X i x * W x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hU :
      (∑ x, ∑ x_1, ∑ i, Y x a b * (Y x x_1 i * U x_1 i)) =
        ∑ x, ∑ x_1, ∑ i, Y i a b * Y i x x_1 * U x x_1 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x_1 _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hX, hU]
  ring

theorem hamiltonGram_quadratic_nonneg
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : κ → ι → ι → Real) (X : κ → ι → Real)
    (U : ι → ι → Real) (W : ι → Real) :
    0 ≤ hamiltonGramQuadratic Y X U W := by
  exact gramQuadratic_nonneg Y X U W

theorem hamiltonGram_linearTerm_eq_zero_of_quadratic_eq_zero
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : κ → ι → ι → Real) (X : κ → ι → Real)
    (U : ι → ι → Real) (W : ι → Real)
    (hzero : hamiltonGramQuadratic Y X U W = 0) :
    ∀ r, hamiltonGramLinearTerm Y X U W r = 0 := by
  intro r
  have hterms := (Finset.sum_eq_zero_iff_of_nonneg
    (fun s _ => sq_nonneg (hamiltonGramLinearTerm Y X U W s))).mp hzero
  exact sq_eq_zero_iff.mp (hterms r (Finset.mem_univ r))

theorem hamiltonGram_quadratic_eq_zero_iff_linearTerms_eq_zero
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : κ → ι → ι → Real) (X : κ → ι → Real)
    (U : ι → ι → Real) (W : ι → Real) :
    hamiltonGramQuadratic Y X U W = 0 ↔
      ∀ r, hamiltonGramLinearTerm Y X U W r = 0 := by
  constructor
  · exact hamiltonGram_linearTerm_eq_zero_of_quadratic_eq_zero Y X U W
  · intro hterm
    unfold hamiltonGramQuadratic
    apply Finset.sum_eq_zero
    intro r hr
    rw [hterm r]
    simp

theorem hamiltonGram_reaction_nonneg
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : κ → ι → ι → Real) (X : κ → ι → Real)
    (U : ι → ι → Real) (W : ι → Real) :
    0 ≤ hamiltonGramReaction Y X U W := by
  exact gramReaction_nonneg Y X U W

theorem hamiltonGram_reaction_tangent_nonneg
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : κ → ι → ι → Real) (X : κ → ι → Real)
    (U : ι → ι → Real) (W : ι → Real) :
    0 ≤ hamiltonGramQuadratic Y X U W + hamiltonGramReaction Y X U W := by
  exact add_nonneg (hamiltonGram_quadratic_nonneg Y X U W)
    (hamiltonGram_reaction_nonneg Y X U W)

theorem hamiltonGram_reaction_tangent_nonneg_of_quadratic_eq_zero
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : κ → ι → ι → Real) (X : κ → ι → Real)
    (U : ι → ι → Real) (W : ι → Real)
    (hzero : hamiltonGramQuadratic Y X U W = 0) :
    0 ≤ hamiltonGramReaction Y X U W := by
  have h := hamiltonGram_reaction_tangent_nonneg Y X U W
  rw [hzero, zero_add] at h
  exact h

theorem hamiltonGram_sigma_eq_zero_of_quadratic_eq_zero
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : κ → ι → ι → Real) (X : κ → ι → Real)
    (U : ι → ι → Real) (W : ι → Real)
    (hzero : hamiltonGramQuadratic Y X U W = 0) (a b : ι) :
    hamiltonGramSigma Y X U W a b = 0 := by
  have hterm := hamiltonGram_linearTerm_eq_zero_of_quadratic_eq_zero Y X U W hzero
  unfold hamiltonGramSigma
  simp [hterm]

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem exists_gram_factorization_of_posSemidef_block
    (K : V →L[ℝ] V) (P : V →L[ℝ] W) (M : W →L[ℝ] W)
    (hK : IsSelfAdjoint K) (hM : IsSelfAdjoint M)
    (hQ : ∀ (x : V) (y : W),
      0 ≤ inner ℝ (K x) x + 2 * inner ℝ (P x) y + inner ℝ (M y) y) :
    ∃ (m : ℕ) (A : Fin m → V →L[ℝ] ℝ) (B : Fin m → W →L[ℝ] ℝ),
      K = ∑ r, (A r).adjoint ∘L (A r) ∧
      P = ∑ r, (B r).adjoint ∘L (A r) ∧
      M = ∑ r, (B r).adjoint ∘L (B r) := by
  classical
  let L : V × W →L[ℝ] V × W :=
    (K.comp (ContinuousLinearMap.fst ℝ V W) + P.adjoint.comp (ContinuousLinearMap.snd ℝ V W)).prod
      (P.comp (ContinuousLinearMap.fst ℝ V W) + M.comp (ContinuousLinearMap.snd ℝ V W))
  have hL : ∀ (x : V) (y : W), L (x, y) = (K x + P.adjoint y, P x + M y) := by
    intro x y
    simp [L, ContinuousLinearMap.prod_apply]
  let T : WithLp 2 (V × W) →L[ℝ] WithLp 2 (V × W) :=
    (WithLp.linearEquiv 2 ℝ (V × W)).symm.toLinearMap.toContinuousLinearMap ∘L
      L ∘L (WithLp.linearEquiv 2 ℝ (V × W)).toLinearMap.toContinuousLinearMap
  have hT : ∀ (x : V) (y : W),
      T (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (K x + P.adjoint y, P x + M y) := by
    intro x y
    simp [T, hL]
  have hKsymm : ∀ x y : V, inner ℝ (K x) y = inner ℝ x (K y) := fun x y =>
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hK) x y
  have hMsymm : ∀ x y : W, inner ℝ (M x) y = inner ℝ x (M y) := fun x y =>
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hM) x y
  have hTsymm : T.IsSymmetric := by
    intro z₁ z₂
    have hz₁ : z₁ = WithLp.toLp 2 z₁.ofLp := by simp
    have hz₂ : z₂ = WithLp.toLp 2 z₂.ofLp := by simp
    rw [hz₁, hz₂]
    obtain ⟨x₁, y₁⟩ := z₁.ofLp
    obtain ⟨x₂, y₂⟩ := z₂.ofLp
    change inner ℝ (T (WithLp.toLp 2 (x₁, y₁))) (WithLp.toLp 2 (x₂, y₂)) =
      inner ℝ (WithLp.toLp 2 (x₁, y₁)) (T (WithLp.toLp 2 (x₂, y₂)))
    rw [hT x₁ y₁, hT x₂ y₂]
    simp only [WithLp.prod_inner_apply]
    rw [inner_add_left, inner_add_left, inner_add_right, inner_add_right]
    rw [hKsymm x₁ x₂, hMsymm y₁ y₂]
    rw [ContinuousLinearMap.adjoint_inner_left P x₂ y₁,
      ContinuousLinearMap.adjoint_inner_right P x₁ y₂]
    ring
  have hTpos : T.IsPositive := by
    refine ⟨hTsymm, fun z => ?_⟩
    have hz : z = WithLp.toLp 2 z.ofLp := by simp
    rw [hz]
    obtain ⟨x, y⟩ := z.ofLp
    have hinner : T.reApplyInnerSelf (WithLp.toLp 2 (x, y)) =
        inner ℝ (K x) x + 2 * inner ℝ (P x) y + inner ℝ (M y) y := by
      change RCLike.re (inner ℝ (T (WithLp.toLp 2 (x, y))) (WithLp.toLp 2 (x, y))) = _
      rw [hT x y]
      simp only [WithLp.prod_inner_apply, RCLike.re_to_real]
      rw [inner_add_left, inner_add_left]
      rw [ContinuousLinearMap.adjoint_inner_left P x y]
      rw [real_inner_comm (P x) y]
      ring
    rw [hinner]
    exact hQ x y
  obtain ⟨m, u, hu⟩ := (ContinuousLinearMap.isPositive_iff_eq_sum_rankOne).mp hTpos
  have hfun : ∀ z : WithLp 2 (V × W), T z = ∑ i, inner ℝ (u i) z • u i := by
    intro z
    rw [hu]
    simp [InnerProductSpace.rankOne_apply]
  have hKcomp : ∀ x : V, K x = ∑ i, inner ℝ (u i).ofLp.1 x • (u i).ofLp.1 := by
    intro x
    have h := congrArg (fun w : WithLp 2 (V × W) => w.ofLp.1) (hfun (WithLp.toLp 2 (x, 0)))
    rw [hT x 0] at h
    simpa [WithLp.prod_inner_apply, Prod.fst_sum, Prod.snd_sum] using h
  have hPcomp : ∀ x : V, P x = ∑ i, inner ℝ (u i).ofLp.1 x • (u i).ofLp.2 := by
    intro x
    have h := congrArg (fun w : WithLp 2 (V × W) => w.ofLp.2) (hfun (WithLp.toLp 2 (x, 0)))
    rw [hT x 0] at h
    simpa [WithLp.prod_inner_apply, Prod.fst_sum, Prod.snd_sum] using h
  have hMcomp : ∀ y : W, M y = ∑ i, inner ℝ (u i).ofLp.2 y • (u i).ofLp.2 := by
    intro y
    have h := congrArg (fun w : WithLp 2 (V × W) => w.ofLp.2) (hfun (WithLp.toLp 2 (0, y)))
    rw [hT 0 y] at h
    simpa [WithLp.prod_inner_apply, Prod.fst_sum, Prod.snd_sum] using h
  refine ⟨m, fun r => innerSL ℝ (u r).ofLp.1, fun r => innerSL ℝ (u r).ofLp.2, ?_, ?_, ?_⟩
  · ext x
    rw [hKcomp x]
    simp only [sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_innerSL_apply, ContinuousLinearMap.toSpanSingleton_apply,
      innerSL_apply_apply]
  · ext x
    rw [hPcomp x]
    simp only [sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_innerSL_apply, ContinuousLinearMap.toSpanSingleton_apply,
      innerSL_apply_apply]
  · ext y
    rw [hMcomp y]
    simp only [sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_innerSL_apply, ContinuousLinearMap.toSpanSingleton_apply,
      innerSL_apply_apply]

theorem posSemidef_block_of_gram
    {m : ℕ} {K : V →L[ℝ] V} {P : V →L[ℝ] W} {M : W →L[ℝ] W}
    {A : Fin m → V →L[ℝ] ℝ} {B : Fin m → W →L[ℝ] ℝ}
    (hK : K = ∑ r, (A r).adjoint ∘L (A r))
    (hP : P = ∑ r, (B r).adjoint ∘L (A r))
    (hM : M = ∑ r, (B r).adjoint ∘L (B r)) :
    ∀ (x : V) (y : W),
      0 ≤ inner ℝ (K x) x + 2 * inner ℝ (P x) y + inner ℝ (M y) y := by
  intro x y
  have hKx : inner ℝ (K x) x = ∑ r, (A r x) ^ 2 := by
    rw [hK]
    simp only [sum_apply, ContinuousLinearMap.comp_apply, sum_inner,
      ContinuousLinearMap.adjoint_inner_left]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hPx : inner ℝ (P x) y = ∑ r, A r x * B r y := by
    rw [hP]
    simp only [sum_apply, ContinuousLinearMap.comp_apply, sum_inner,
      ContinuousLinearMap.adjoint_inner_left]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [RCLike.inner_apply]
    simp [mul_comm]
  have hMy : inner ℝ (M y) y = ∑ r, (B r y) ^ 2 := by
    rw [hM]
    simp only [sum_apply, ContinuousLinearMap.comp_apply, sum_inner,
      ContinuousLinearMap.adjoint_inner_left]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [hKx, hPx, hMy, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc 0 ≤ ∑ r : Fin m, (A r x + B r y) ^ 2 := Finset.sum_nonneg fun r _ => sq_nonneg _
    _ = ∑ r : Fin m, ((A r) x ^ 2 + 2 * ((A r) x * (B r) y) + ((B r) y) ^ 2) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          ring

end DifferentialGeometry.Analysis.Spectral

module

public import DifferentialGeometry.Analysis.Spectral.BlockAlgebra
public import DifferentialGeometry.Analysis.Spectral.HamiltonGram
public import DifferentialGeometry.Geometry.TensorField.Coordinates.Norm

@[expose] public section

section BlockEvolution


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Spectral

open scoped BigOperators

variable {Idx : Type*} [Fintype Idx]

def hamiltonBlockHeatProduct
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (M : Idx -> Idx -> Real)
    (LK : Idx -> Idx -> Idx -> Idx -> Real)
    (LP : Idx -> Idx -> Idx -> Real)
    (LM : Idx -> Idx -> Real)
    (DK : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (DP : Idx -> Idx -> Idx -> Idx -> Real)
    (DM : Idx -> Idx -> Idx -> Real)
    (DU : Idx -> Idx -> Idx -> Real)
    (DW : Idx -> Real)
    (LU : Idx -> Idx -> Real)
    (LW : Idx -> Real)
    (U : Idx -> Idx -> Real)
    (W : Idx -> Real) : Real :=
  (∑ a, ∑ b, ∑ c, ∑ d, LK a b c d * U a b * U c d) +
    2 * (∑ a, ∑ b, ∑ c, ∑ d, K a b c d * LU a b * U c d) -
    4 * (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
      DK e a b c d * DU e a b * U c d) -
    2 * (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
      K a b c d * DU e a b * DU e c d) +
    2 * (∑ a, ∑ b, ∑ c, LP a b c * U a b * W c) +
    2 * (∑ a, ∑ b, ∑ c, P a b c * LU a b * W c) +
    2 * (∑ a, ∑ b, ∑ c, P a b c * U a b * LW c) -
    4 * (∑ e, ∑ a, ∑ b, ∑ c,
      DP e a b c * DU e a b * W c) -
    4 * (∑ e, ∑ a, ∑ b, ∑ c,
      DP e a b c * U a b * DW e) -
    4 * (∑ e, ∑ a, ∑ b, ∑ c,
      P a b c * DU e a b * DW e) +
    (∑ a, ∑ b, LM a b * W a * W b) +
    (∑ a, ∑ b, M a b * LW a * W b) +
    (∑ a, ∑ b, M a b * W a * LW b) -
    2 * (∑ e, ∑ a, ∑ b, DM e a b * DW e * W b) -
    2 * (∑ e, ∑ a, ∑ b, M a b * DW e * DW e)

def hamiltonBlockRawProduct
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (M : Idx -> Idx -> Real)
    (LK : Idx -> Idx -> Idx -> Idx -> Real)
    (LP : Idx -> Idx -> Idx -> Real)
    (LM : Idx -> Idx -> Real)
    (DK : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (DP : Idx -> Idx -> Idx -> Idx -> Real)
    (DU : Idx -> Idx -> Idx -> Real)
    (LW : Idx -> Real)
    (U : Idx -> Idx -> Real)
    (W : Idx -> Real) : Real :=
  (∑ a, ∑ b, ∑ c, ∑ d,
      LK a b c d * U a b * U c d) +
    2 * (∑ a, ∑ b, ∑ c,
      LP a b c * U a b * W c) +
    2 * (∑ a, ∑ b, ∑ c,
      P a b c * U a b * LW c) -
    4 * (∑ e, ∑ a, ∑ b, ∑ c,
      DP e a b c * DU e a b * W c) +
    (∑ a, ∑ b, LM a b * W a * W b) +
      2 * (∑ a, ∑ b, M a b * LW a * W b) -
    4 * (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
      DK e a b c d * DU e a b * U c d) -
    2 * (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
      K a b c d * DU e a b * DU e c d)

def hamiltonBlockRawKProduct
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (LK : Idx -> Idx -> Idx -> Idx -> Real)
    (DK : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (DU : Idx -> Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) : Real :=
  (∑ a, ∑ b, ∑ c, ∑ d,
      LK a b c d * U a b * U c d) -
    4 * (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
      DK e a b c d * DU e a b * U c d) -
    2 * (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
      K a b c d * DU e a b * DU e c d)

def hamiltonBlockRawPProduct
    (P : Idx -> Idx -> Idx -> Real)
    (LP : Idx -> Idx -> Idx -> Real)
    (DP : Idx -> Idx -> Idx -> Idx -> Real)
    (DU : Idx -> Idx -> Idx -> Real)
    (LW : Idx -> Real)
    (U : Idx -> Idx -> Real)
    (W : Idx -> Real) : Real :=
  2 * (∑ a, ∑ b, ∑ c,
    LP a b c * U a b * W c) +
  2 * (∑ a, ∑ b, ∑ c,
    P a b c * U a b * LW c) -
  4 * (∑ e, ∑ a, ∑ b, ∑ c,
    DP e a b c * DU e a b * W c)

def hamiltonBlockRawMProduct
    (M : Idx -> Idx -> Real)
    (LM : Idx -> Idx -> Real)
    (LW : Idx -> Real)
    (W : Idx -> Real) : Real :=
  (∑ a, ∑ b, LM a b * W a * W b) +
    2 * (∑ a, ∑ b, M a b * LW a * W b)

theorem hamiltonBlockRawProduct_eq_split
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (M : Idx -> Idx -> Real)
    (LK : Idx -> Idx -> Idx -> Idx -> Real)
    (LP : Idx -> Idx -> Idx -> Real)
    (LM : Idx -> Idx -> Real)
    (DK : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (DP : Idx -> Idx -> Idx -> Idx -> Real)
    (DU : Idx -> Idx -> Idx -> Real)
    (LW : Idx -> Real)
    (U : Idx -> Idx -> Real)
    (W : Idx -> Real) :
    hamiltonBlockRawProduct K P M LK LP LM DK DP DU LW U W =
      hamiltonBlockRawKProduct K LK DK DU U +
        hamiltonBlockRawPProduct P LP DP DU LW U W +
        hamiltonBlockRawMProduct M LM LW W := by
  unfold hamiltonBlockRawProduct hamiltonBlockRawKProduct
    hamiltonBlockRawPProduct hamiltonBlockRawMProduct
  ring

theorem hamiltonBlock_heat_product_eq_raw
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (M : Idx -> Idx -> Real)
    (LK : Idx -> Idx -> Idx -> Idx -> Real)
    (LP : Idx -> Idx -> Idx -> Real)
    (LM : Idx -> Idx -> Real)
    (DK : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (DP : Idx -> Idx -> Idx -> Idx -> Real)
    (DM : Idx -> Idx -> Idx -> Real)
    (DU : Idx -> Idx -> Idx -> Real)
    (DW : Idx -> Real)
    (LU : Idx -> Idx -> Real)
    (LW : Idx -> Real)
    (U : Idx -> Idx -> Real)
    (W : Idx -> Real)
    (hDW : ∀ e, DW e = 0)
    (hLU : ∀ a b, LU a b = 0)
    (hM : ∀ a b, M a b = M b a) :
    hamiltonBlockHeatProduct K P M LK LP LM DK DP DM DU DW LU LW U W =
      hamiltonBlockRawProduct K P M LK LP LM DK DP DU LW U W := by
  simp only [hamiltonBlockHeatProduct, hamiltonBlockRawProduct, hDW, hLU,
    zero_mul, mul_zero, Finset.sum_const_zero, sub_zero, add_zero]
  have hswap :
      (∑ a, ∑ b, M a b * W a * LW b) =
        ∑ a, ∑ b, M a b * LW a * W b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hM]
    ring
  rw [hswap]
  ring

theorem hamiltonBlock_heat_product_eq_split
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (M : Idx -> Idx -> Real)
    (LK : Idx -> Idx -> Idx -> Idx -> Real)
    (LP : Idx -> Idx -> Idx -> Real)
    (LM : Idx -> Idx -> Real)
    (DK : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (DP : Idx -> Idx -> Idx -> Idx -> Real)
    (DM : Idx -> Idx -> Idx -> Real)
    (DU : Idx -> Idx -> Idx -> Real)
    (DW : Idx -> Real)
    (LU : Idx -> Idx -> Real)
    (LW : Idx -> Real)
    (U : Idx -> Idx -> Real)
    (W : Idx -> Real)
    (hDW : ∀ e, DW e = 0)
    (hLU : ∀ a b, LU a b = 0)
    (hM : ∀ a b, M a b = M b a) :
    hamiltonBlockHeatProduct K P M LK LP LM DK DP DM DU DW LU LW U W =
      hamiltonBlockRawKProduct K LK DK DU U +
        hamiltonBlockRawPProduct P LP DP DU LW U W +
        hamiltonBlockRawMProduct M LM LW W := by
  rw [hamiltonBlock_heat_product_eq_raw K P M LK LP LM DK DP DM DU DW LU LW U W
    hDW hLU hM, hamiltonBlockRawProduct_eq_split]

def hamiltonBlockSigmaSquare
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) (W : Idx -> Real) : Real :=
  ∑ a, ∑ b, (hamiltonBlockSigma K P U W a b) ^ 2

def hamiltonBlockSigmaSquareExpanded
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) (W : Idx -> Real) : Real :=
  ∑ a, ∑ b,
    ((∑ c, P a b c * W c) ^ 2 +
      2 * (∑ c, P a b c * W c) * (∑ d, ∑ e, K a b d e * U d e) +
      (∑ c, ∑ d, K a b c d * U c d) ^ 2)

theorem hamiltonBlock_sigma_square_expand
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) (W : Idx -> Real) :
    hamiltonBlockSigmaSquare K P U W =
      hamiltonBlockSigmaSquareExpanded K P U W := by
  unfold hamiltonBlockSigmaSquare hamiltonBlockSigma
    hamiltonBlockSigmaSquareExpanded
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

end DifferentialGeometry.Analysis.Spectral

end
end BlockEvolution

section HamiltonGramReaction

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Spectral

open scoped BigOperators
open DifferentialGeometry.Analysis.LinearAlgebra.QuadraticForm

theorem hamiltonGram_reaction_eq_hamiltonReactionPolynomial
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : κ → ι → ι → Real) (X : κ → ι → Real)
    (U : ι → ι → Real) (W : ι → Real)
    (hY : ∀ r a b, Y r a b = -Y r b a)
    (hU : ∀ a b, U a b = -U b a) :
    hamiltonGramReaction Y X U W =
      hamiltonReactionPolynomial (hamiltonGramK Y) (hamiltonGramP Y X)
        (hamiltonGramM X) U W := by
  exact gramReaction_eq_reactionPolynomial Y X U W hY hU

theorem hamiltonReactionPolynomial_nonneg_of_gram
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : κ → ι → ι → Real) (X : κ → ι → Real)
    (U : ι → ι → Real) (W : ι → Real)
    (hY : ∀ r a b, Y r a b = -Y r b a)
    (hU : ∀ a b, U a b = -U b a) :
    0 ≤ hamiltonReactionPolynomial (hamiltonGramK Y) (hamiltonGramP Y X)
      (hamiltonGramM X) U W := by
  rw [← hamiltonGram_reaction_eq_hamiltonReactionPolynomial Y X U W hY hU]
  exact gramReaction_nonneg Y X U W

theorem hamiltonQuadraticForm_add_hamiltonReactionPolynomial_nonneg_of_gram
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : κ → ι → ι → Real) (X : κ → ι → Real)
    (U : ι → ι → Real) (W : ι → Real)
    (hY : ∀ r a b, Y r a b = -Y r b a)
    (hU : ∀ a b, U a b = -U b a) :
    0 ≤ hamiltonQuadraticForm (hamiltonGramK Y) (hamiltonGramP Y X)
      (hamiltonGramM X) U W +
      hamiltonReactionPolynomial (hamiltonGramK Y) (hamiltonGramP Y X)
        (hamiltonGramM X) U W := by
  exact blockQuadraticForm_add_reactionPolynomial_nonneg_of_gram Y X U W hY hU

end DifferentialGeometry.Analysis.Spectral

end
end HamiltonGramReaction


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Spectral

open scoped BigOperators

variable {Idx : Type*} [Fintype Idx]

def hamiltonBlockJ
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (M : Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) (W : Idx -> Real) : Real :=
  2 * (∑ a, ∑ b, ∑ c, ∑ d,
    K a c b d * M c d * W a * W b) -
  2 * (∑ a, ∑ b, ∑ c, ∑ d,
    P a c d * P b d c * W a * W b) +
  8 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
    K a d c e * P d b e * U a b * W c) +
  4 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
    K a e c f * K b e d f * U a b * U c d)

def hamiltonBlockPreSquare
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (M : Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) (W : Idx -> Real) : Real :=
  hamiltonBlockJ K P M U W +
    hamiltonBlockSigmaSquareExpanded K P U W

def hamiltonBlockPreSquareK
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) : Real :=
  4 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
    K a e c f * K b e d f * U a b * U c d) +
    ∑ a, ∑ b, (∑ c, ∑ d, K a b c d * U c d) ^ 2

def hamiltonBlockPreSquareP
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) (W : Idx -> Real) : Real :=
  8 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
    K a d c e * P d b e * U a b * W c) +
    2 * (∑ a, ∑ b,
      (∑ c, P a b c * W c) * (∑ d, ∑ e, K a b d e * U d e))

def hamiltonBlockPreSquareM
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (M : Idx -> Idx -> Real)
    (W : Idx -> Real) : Real :=
  2 * (∑ a, ∑ b, ∑ c, ∑ d,
    K a c b d * M c d * W a * W b) -
  2 * (∑ a, ∑ b, ∑ c, ∑ d,
    P a c d * P b d c * W a * W b) +
  ∑ a, ∑ b, (∑ c, P a b c * W c) ^ 2

theorem hamiltonBlockJ_add_blocks
    (K dK : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (M dM : Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) (W : Idx -> Real) :
    hamiltonBlockJ (fun a b c d => K a b c d + dK a b c d) P
        (fun a b => M a b + dM a b) U W =
      hamiltonBlockJ K P M U W +
        2 * (∑ a, ∑ b, ∑ c, ∑ d,
          K a c b d * dM c d * W a * W b) +
        2 * (∑ a, ∑ b, ∑ c, ∑ d,
          dK a c b d * M c d * W a * W b) +
        2 * (∑ a, ∑ b, ∑ c, ∑ d,
          dK a c b d * dM c d * W a * W b) +
        8 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
          dK a d c e * P d b e * U a b * W c) +
        4 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
          K a e c f * dK b e d f * U a b * U c d) +
        4 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
          dK a e c f * K b e d f * U a b * U c d) +
        4 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
          dK a e c f * dK b e d f * U a b * U c d) := by
  unfold hamiltonBlockJ
  simp only [add_mul, mul_add, Finset.sum_add_distrib]
  ring

theorem hamiltonBlockPreSquare_eq_split
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (M : Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) (W : Idx -> Real) :
    hamiltonBlockPreSquare K P M U W =
      hamiltonBlockPreSquareK K U +
        hamiltonBlockPreSquareP K P U W +
        hamiltonBlockPreSquareM K P M W := by
  unfold hamiltonBlockPreSquare hamiltonBlockJ
    hamiltonBlockSigmaSquareExpanded hamiltonBlockPreSquareK
    hamiltonBlockPreSquareP hamiltonBlockPreSquareM
  simp only [Finset.sum_add_distrib]
  have hmix :
      (∑ a, ∑ b,
        (2 * ∑ c, P a b c * W c) *
            (∑ d, ∑ e, K a b d e * U d e)) =
        2 * (∑ a, ∑ b,
          (∑ c, P a b c * W c) *
            (∑ d, ∑ e, K a b d e * U d e)) := by
    calc
      (∑ a, ∑ b,
          (2 * ∑ c, P a b c * W c) *
              (∑ d, ∑ e, K a b d e * U d e)) =
          ∑ a, ∑ b, 2 *
            ((∑ c, P a b c * W c) *
              (∑ d, ∑ e, K a b d e * U d e)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
      _ = 2 * (∑ a, ∑ b,
          (∑ c, P a b c * W c) *
            (∑ d, ∑ e, K a b d e * U d e)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
  rw [hmix]
  ring

theorem hamiltonBlock_pre_square_eq_j_add_sigma_square
    (K : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (M : Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) (W : Idx -> Real) :
    hamiltonBlockPreSquare K P M U W =
      hamiltonBlockJ K P M U W + hamiltonBlockSigmaSquare K P U W := by
  unfold hamiltonBlockPreSquare
  rw [hamiltonBlock_sigma_square_expand]

theorem hamiltonBlockJ_eq_reaction_polynomial_of_gram
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : κ -> ι -> ι -> Real) (X : κ -> ι -> Real)
    (U : ι -> ι -> Real) (W : ι -> Real) :
    hamiltonBlockJ
        (DifferentialGeometry.Analysis.Spectral.hamiltonGramK Y)
        (DifferentialGeometry.Analysis.Spectral.hamiltonGramP Y X)
        (DifferentialGeometry.Analysis.Spectral.hamiltonGramM X) U W =
      DifferentialGeometry.Analysis.Spectral.hamiltonReactionPolynomial
        (DifferentialGeometry.Analysis.Spectral.hamiltonGramK Y)
        (DifferentialGeometry.Analysis.Spectral.hamiltonGramP Y X)
        (DifferentialGeometry.Analysis.Spectral.hamiltonGramM X) U W := by
  rfl

theorem hamiltonBlockJ_nonneg_of_gram
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : κ -> ι -> ι -> Real) (X : κ -> ι -> Real)
    (U : ι -> ι -> Real) (W : ι -> Real)
    (hY : ∀ r a b, Y r a b = -Y r b a)
    (hU : ∀ a b, U a b = -U b a) :
    0 ≤ hamiltonBlockJ
      (DifferentialGeometry.Analysis.Spectral.hamiltonGramK Y)
      (DifferentialGeometry.Analysis.Spectral.hamiltonGramP Y X)
      (DifferentialGeometry.Analysis.Spectral.hamiltonGramM X) U W := by
  rw [hamiltonBlockJ_eq_reaction_polynomial_of_gram]
  exact DifferentialGeometry.Analysis.Spectral.hamiltonReactionPolynomial_nonneg_of_gram
    Y X U W hY hU

theorem hamiltonBlock_pre_square_nonneg_of_gram
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : κ -> ι -> ι -> Real) (X : κ -> ι -> Real)
    (U : ι -> ι -> Real) (W : ι -> Real)
    (hY : ∀ r a b, Y r a b = -Y r b a)
    (hU : ∀ a b, U a b = -U b a) :
    0 ≤ hamiltonBlockPreSquare
      (DifferentialGeometry.Analysis.Spectral.hamiltonGramK Y)
      (DifferentialGeometry.Analysis.Spectral.hamiltonGramP Y X)
      (DifferentialGeometry.Analysis.Spectral.hamiltonGramM X) U W := by
  rw [hamiltonBlock_pre_square_eq_j_add_sigma_square]
  exact add_nonneg
    (hamiltonBlockJ_nonneg_of_gram Y X U W hY hU)
    (by
      unfold hamiltonBlockSigmaSquare
      exact Finset.sum_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => sq_nonneg _)

theorem hamiltonBlockJ_eq_gram_reaction
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : κ -> ι -> ι -> Real) (X : κ -> ι -> Real)
    (U : ι -> ι -> Real) (W : ι -> Real)
    (hY : ∀ r a b, Y r a b = -Y r b a)
    (hU : ∀ a b, U a b = -U b a) :
    hamiltonBlockJ
        (DifferentialGeometry.Analysis.Spectral.hamiltonGramK Y)
        (DifferentialGeometry.Analysis.Spectral.hamiltonGramP Y X)
        (DifferentialGeometry.Analysis.Spectral.hamiltonGramM X) U W =
      DifferentialGeometry.Analysis.Spectral.hamiltonGramReaction Y X U W := by
  rw [hamiltonBlockJ_eq_reaction_polynomial_of_gram]
  exact (DifferentialGeometry.Analysis.Spectral.hamiltonGram_reaction_eq_hamiltonReactionPolynomial
    Y X U W hY hU).symm

private theorem abs_four_sum_quadratic_le
    (F : Idx -> Idx -> Idx -> Idx -> Real)
    (X : Idx -> Real) (C : Real) (hC : 0 <= C)
    (hF : forall a b c d, |F a b c d| <= C) :
    |∑ a, ∑ b, ∑ c, ∑ d, F a b c d * X a * X b| <=
      C * (Fintype.card Idx : Real) ^ 3 *
        (∑ a, (X a) ^ 2) := by
  classical
  let A : Idx -> Idx -> Real := fun a b => ∑ c, ∑ d, F a b c d
  have hrewrite :
      (∑ a, ∑ b, ∑ c, ∑ d, F a b c d * X a * X b) =
        ∑ a, ∑ b, A a b * X a * X b := by
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp [A]
    simp_rw [Finset.sum_mul]
  rw [hrewrite]
  have hA : forall a b,
      |A a b| <= (Fintype.card Idx : Real) ^ 2 * C := by
    intro a b
    have h :=
      DifferentialGeometry.Geometry.TensorField.Coordinates.abs_double_sum_le_card_mul_card_mul_of_bound
        (fun c d => F a b c d) C (hF a b)
    simpa only [A, pow_two] using h
  have hnonneg : 0 <= (Fintype.card Idx : Real) ^ 2 * C :=
    mul_nonneg (sq_nonneg _) hC
  have hquad := DifferentialGeometry.Geometry.TensorField.Coordinates.abs_quadratic_sum_le
    A X ((Fintype.card Idx : Real) ^ 2 * C) hnonneg hA
  calc
    |∑ a, ∑ b, A a b * X a * X b| <=
        ((Fintype.card Idx : Real) ^ 2 * C) *
          (Fintype.card Idx : Real) * (∑ a, (X a) ^ 2) := hquad
    _ = C * (Fintype.card Idx : Real) ^ 3 *
        (∑ a, (X a) ^ 2) := by ring

private theorem abs_five_sum_matrix_vector_le
    (F : Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) (W : Idx -> Real)
    (C : Real) (hC : 0 <= C)
    (hF : forall a b c d e, |F a b c d e| <= C) :
    |∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
        F a b c d e * U a b * W c| <=
      (C * (Fintype.card Idx : Real) ^ 2) / 2 *
        ((Fintype.card Idx : Real) *
            (∑ a, ∑ b, (U a b) ^ 2) +
          (Fintype.card Idx : Real) ^ 2 *
            (∑ c, (W c) ^ 2)) := by
  classical
  let A : (Idx × Idx) -> Idx -> Real := fun p c =>
    ∑ d, ∑ e, F p.1 p.2 c d e
  let Up : Idx × Idx -> Real := fun p => U p.1 p.2
  have hrewrite :
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
          F a b c d e * U a b * W c) =
        ∑ p, ∑ c, A p c * Up p * W c := by
    calc
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
          F a b c d e * U a b * W c) =
          ∑ p : Idx × Idx, ∑ c, ∑ d, ∑ e,
            F p.1 p.2 c d e * U p.1 p.2 * W c := by
        rw [Fintype.sum_prod_type]
      _ = ∑ p, ∑ c, A p c * Up p * W c := by
        refine Finset.sum_congr rfl fun p _ => ?_
        refine Finset.sum_congr rfl fun c _ => ?_
        dsimp [A, Up]
        simp_rw [Finset.sum_mul]
  rw [hrewrite]
  have hA : forall p c,
      |A p c| <= (Fintype.card Idx : Real) ^ 2 * C := by
    intro p c
    have h :=
      DifferentialGeometry.Geometry.TensorField.Coordinates.abs_double_sum_le_card_mul_card_mul_of_bound
        (fun d e => F p.1 p.2 c d e) C (hF p.1 p.2 c)
    simpa only [A, pow_two] using h
  have hnonneg : 0 <= (Fintype.card Idx : Real) ^ 2 * C :=
    mul_nonneg (sq_nonneg _) hC
  have hbilinear := DifferentialGeometry.Geometry.TensorField.Coordinates.abs_bilinear_sum_le
    A Up W ((Fintype.card Idx : Real) ^ 2 * C) hnonneg hA
  have hUp :
      (∑ p, (Up p) ^ 2) = ∑ a, ∑ b, (U a b) ^ 2 := by
    exact Fintype.sum_prod_type (fun p : Idx × Idx => (Up p) ^ 2)
  rw [hUp, Fintype.card_prod] at hbilinear
  simp only [Nat.cast_mul] at hbilinear
  convert hbilinear using 1
  ring

private theorem abs_six_sum_matrix_quadratic_le
    (F : Idx -> Idx -> Idx -> Idx -> Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) (C : Real) (hC : 0 <= C)
    (hF : forall a b c d e f, |F a b c d e f| <= C) :
    |∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
        F a b c d e f * U a b * U c d| <=
      C * (Fintype.card Idx : Real) ^ 4 *
        (∑ a, ∑ b, (U a b) ^ 2) := by
  classical
  let A : (Idx × Idx) -> (Idx × Idx) -> Real := fun p q =>
    ∑ e, ∑ f, F p.1 p.2 q.1 q.2 e f
  let Up : Idx × Idx -> Real := fun p => U p.1 p.2
  have hrewrite :
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
          F a b c d e f * U a b * U c d) =
        ∑ p, ∑ q, A p q * Up p * Up q := by
    calc
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
          F a b c d e f * U a b * U c d) =
          ∑ p : Idx × Idx, ∑ c, ∑ d, ∑ e, ∑ f,
            F p.1 p.2 c d e f * U p.1 p.2 * U c d := by
        rw [Fintype.sum_prod_type]
      _ = ∑ p : Idx × Idx, ∑ q : Idx × Idx, ∑ e, ∑ f,
            F p.1 p.2 q.1 q.2 e f * U p.1 p.2 * U q.1 q.2 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Fintype.sum_prod_type]
      _ = ∑ p, ∑ q, A p q * Up p * Up q := by
        refine Finset.sum_congr rfl fun p _ => ?_
        refine Finset.sum_congr rfl fun q _ => ?_
        dsimp [A, Up]
        simp_rw [Finset.sum_mul]
  rw [hrewrite]
  have hA : forall p q,
      |A p q| <= (Fintype.card Idx : Real) ^ 2 * C := by
    intro p q
    have h :=
      DifferentialGeometry.Geometry.TensorField.Coordinates.abs_double_sum_le_card_mul_card_mul_of_bound
        (fun e f => F p.1 p.2 q.1 q.2 e f) C
        (hF p.1 p.2 q.1 q.2)
    simpa only [A, pow_two] using h
  have hnonneg : 0 <= (Fintype.card Idx : Real) ^ 2 * C :=
    mul_nonneg (sq_nonneg _) hC
  have hquad := DifferentialGeometry.Geometry.TensorField.Coordinates.abs_quadratic_sum_le
    A Up ((Fintype.card Idx : Real) ^ 2 * C) hnonneg hA
  have hUp :
      (∑ p, (Up p) ^ 2) = ∑ a, ∑ b, (U a b) ^ 2 := by
    exact Fintype.sum_prod_type (fun p : Idx × Idx => (Up p) ^ 2)
  rw [hUp, Fintype.card_prod] at hquad
  simp only [Nat.cast_mul] at hquad
  convert hquad using 1
  ring

theorem hamiltonBlockJ_add_blocks_abs_sub_le
    (K dK : Idx -> Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (M dM : Idx -> Idx -> Real)
    (U : Idx -> Idx -> Real) (W : Idx -> Real)
    (BK BP BM BdK BdM : Real)
    (hBK : 0 <= BK) (hBP : 0 <= BP) (hBM : 0 <= BM)
    (hBdK : 0 <= BdK) (hBdM : 0 <= BdM)
    (hK : forall a b c d, |K a b c d| <= BK)
    (hP : forall a b c, |P a b c| <= BP)
    (hM : forall a b, |M a b| <= BM)
    (hdK : forall a b c d, |dK a b c d| <= BdK)
    (hdM : forall a b, |dM a b| <= BdM) :
    |hamiltonBlockJ (fun a b c d => K a b c d + dK a b c d) P
        (fun a b => M a b + dM a b) U W -
      hamiltonBlockJ K P M U W| <=
      (2 * (BK * BdM + BdK * BM + BdK * BdM) *
          (Fintype.card Idx : Real) ^ 3 +
        4 * BdK * BP * (Fintype.card Idx : Real) ^ 4) *
          (∑ a, (W a) ^ 2) +
      (4 * BdK * BP * (Fintype.card Idx : Real) ^ 3 +
        (8 * BK * BdK + 4 * BdK ^ 2) *
          (Fintype.card Idx : Real) ^ 4) *
          (∑ a, ∑ b, (U a b) ^ 2) := by
  classical
  let T1 := 2 * (∑ a, ∑ b, ∑ c, ∑ d,
    K a c b d * dM c d * W a * W b)
  let T2 := 2 * (∑ a, ∑ b, ∑ c, ∑ d,
    dK a c b d * M c d * W a * W b)
  let T3 := 2 * (∑ a, ∑ b, ∑ c, ∑ d,
    dK a c b d * dM c d * W a * W b)
  let T4 := 8 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
    dK a d c e * P d b e * U a b * W c)
  let T5 := 4 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
    K a e c f * dK b e d f * U a b * U c d)
  let T6 := 4 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
    dK a e c f * K b e d f * U a b * U c d)
  let T7 := 4 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
    dK a e c f * dK b e d f * U a b * U c d)
  have hexpand :
      hamiltonBlockJ (fun a b c d => K a b c d + dK a b c d) P
          (fun a b => M a b + dM a b) U W -
        hamiltonBlockJ K P M U W =
      T1 + T2 + T3 + T4 + T5 + T6 + T7 := by
    rw [hamiltonBlockJ_add_blocks]
    dsimp [T1, T2, T3, T4, T5, T6, T7]
    ring
  rw [hexpand]
  have hmul {x y A B : Real} (hA : 0 <= A)
      (hx : |x| <= A) (hy : |y| <= B) :
      |x * y| <= A * B := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) hA
  have hT1 :
      |T1| <= 2 * BK * BdM * (Fintype.card Idx : Real) ^ 3 *
        (∑ a, (W a) ^ 2) := by
    have hs := abs_four_sum_quadratic_le
      (fun a b c d => K a c b d * dM c d) W (BK * BdM)
      (mul_nonneg hBK hBdM)
      (fun a b c d => hmul hBK (hK a c b d) (hdM c d))
    dsimp [T1]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : Real) <= 2)]
    nlinarith
  have hT2 :
      |T2| <= 2 * BdK * BM * (Fintype.card Idx : Real) ^ 3 *
        (∑ a, (W a) ^ 2) := by
    have hs := abs_four_sum_quadratic_le
      (fun a b c d => dK a c b d * M c d) W (BdK * BM)
      (mul_nonneg hBdK hBM)
      (fun a b c d => hmul hBdK (hdK a c b d) (hM c d))
    dsimp [T2]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : Real) <= 2)]
    nlinarith
  have hT3 :
      |T3| <= 2 * BdK * BdM * (Fintype.card Idx : Real) ^ 3 *
        (∑ a, (W a) ^ 2) := by
    have hs := abs_four_sum_quadratic_le
      (fun a b c d => dK a c b d * dM c d) W (BdK * BdM)
      (mul_nonneg hBdK hBdM)
      (fun a b c d => hmul hBdK (hdK a c b d) (hdM c d))
    dsimp [T3]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : Real) <= 2)]
    nlinarith
  have hT4 :
      |T4| <=
        4 * BdK * BP * (Fintype.card Idx : Real) ^ 3 *
            (∑ a, ∑ b, (U a b) ^ 2) +
          4 * BdK * BP * (Fintype.card Idx : Real) ^ 4 *
            (∑ a, (W a) ^ 2) := by
    have hs := abs_five_sum_matrix_vector_le
      (fun a b c d e => dK a d c e * P d b e) U W (BdK * BP)
      (mul_nonneg hBdK hBP)
      (fun a b c d e => hmul hBdK (hdK a d c e) (hP d b e))
    dsimp [T4]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : Real) <= 8)]
    nlinarith
  have hT5 :
      |T5| <= 4 * BK * BdK * (Fintype.card Idx : Real) ^ 4 *
        (∑ a, ∑ b, (U a b) ^ 2) := by
    have hs := abs_six_sum_matrix_quadratic_le
      (fun a b c d e f => K a e c f * dK b e d f) U (BK * BdK)
      (mul_nonneg hBK hBdK)
      (fun a b c d e f => hmul hBK (hK a e c f) (hdK b e d f))
    dsimp [T5]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : Real) <= 4)]
    nlinarith
  have hT6 :
      |T6| <= 4 * BdK * BK * (Fintype.card Idx : Real) ^ 4 *
        (∑ a, ∑ b, (U a b) ^ 2) := by
    have hs := abs_six_sum_matrix_quadratic_le
      (fun a b c d e f => dK a e c f * K b e d f) U (BdK * BK)
      (mul_nonneg hBdK hBK)
      (fun a b c d e f => hmul hBdK (hdK a e c f) (hK b e d f))
    dsimp [T6]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : Real) <= 4)]
    nlinarith
  have hT7 :
      |T7| <= 4 * BdK ^ 2 * (Fintype.card Idx : Real) ^ 4 *
        (∑ a, ∑ b, (U a b) ^ 2) := by
    have hs := abs_six_sum_matrix_quadratic_le
      (fun a b c d e f => dK a e c f * dK b e d f) U (BdK ^ 2)
      (sq_nonneg BdK)
      (fun a b c d e f => by
        rw [abs_mul]
        calc
          |dK a e c f| * |dK b e d f| <= BdK * BdK :=
            mul_le_mul (hdK a e c f) (hdK b e d f)
              (abs_nonneg _) hBdK
          _ = BdK ^ 2 := by ring)
    dsimp [T7]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : Real) <= 4)]
    nlinarith
  have htriangle :
      |T1 + T2 + T3 + T4 + T5 + T6 + T7| <=
        |T1| + |T2| + |T3| + |T4| + |T5| + |T6| + |T7| := by
    calc
      |T1 + T2 + T3 + T4 + T5 + T6 + T7| <=
          |T1 + T2 + T3 + T4 + T5 + T6| + |T7| := abs_add_le _ _
      _ <= (|T1 + T2 + T3 + T4 + T5| + |T6|) + |T7| := by
        gcongr
        exact abs_add_le _ _
      _ <= ((|T1 + T2 + T3 + T4| + |T5|) + |T6|) + |T7| := by
        gcongr
        exact abs_add_le _ _
      _ <= (((|T1 + T2 + T3| + |T4|) + |T5|) + |T6|) + |T7| := by
        gcongr
        exact abs_add_le _ _
      _ <= ((((|T1 + T2| + |T3|) + |T4|) + |T5|) + |T6|) + |T7| := by
        gcongr
        exact abs_add_le _ _
      _ <= (((((|T1| + |T2|) + |T3|) + |T4|) + |T5|) + |T6|) + |T7| := by
        gcongr
        exact abs_add_le _ _
  calc
    |T1 + T2 + T3 + T4 + T5 + T6 + T7| <=
        |T1| + |T2| + |T3| + |T4| + |T5| + |T6| + |T7| := htriangle
    _ <=
        (2 * (BK * BdM + BdK * BM + BdK * BdM) *
            (Fintype.card Idx : Real) ^ 3 +
          4 * BdK * BP * (Fintype.card Idx : Real) ^ 4) *
            (∑ a, (W a) ^ 2) +
        (4 * BdK * BP * (Fintype.card Idx : Real) ^ 3 +
          (8 * BK * BdK + 4 * BdK ^ 2) *
            (Fintype.card Idx : Real) ^ 4) *
            (∑ a, ∑ b, (U a b) ^ 2) := by
      linarith

end DifferentialGeometry.Analysis.Spectral

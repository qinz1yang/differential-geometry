module

public import DifferentialGeometry.Analysis.Spectral.HamiltonGram

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Spectral

open scoped BigOperators
open DifferentialGeometry.Tensor.QuadraticForm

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

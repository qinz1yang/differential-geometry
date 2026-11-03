module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.Calculus

def bufferedBallHolderConst
    (alpha C B delta : NNReal) : NNReal :=
  C + 2 * B / delta ^ (alpha : Real)

theorem bufferedBallHolderConst_def
    (alpha C B delta : NNReal) :
    bufferedBallHolderConst alpha C B delta =
      C + 2 * B / delta ^ (alpha : Real) := rfl

end DifferentialGeometry.Analysis.Calculus

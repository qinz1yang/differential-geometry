module

public import DifferentialGeometry.Analysis.Schauder.Cutoff.Product
public import DifferentialGeometry.Analysis.Schauder.Holder.Localization

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.Schauder

variable {V F : Type*}
  [NormedAddCommGroup V] [NormedSpace Real V]
  [NormedAddCommGroup F] [NormedSpace Real F]

def cutoffValueSupConst
    (chi : BoundedContinuousFunction V Real)
    (u : BoundedContinuousFunction V F) : NNReal :=
  ‖chi‖₊ * ‖u‖₊

omit [NormedSpace Real V] in
theorem norm_cutoffValue_le
    (chi : BoundedContinuousFunction V Real)
    (u : BoundedContinuousFunction V F) :
    ‖cutoffValue chi u‖ ≤ cutoffValueSupConst chi u := by
  simpa only [cutoffValue, cutoffValueSupConst, NNReal.coe_mul,
    coe_nnnorm] using norm_smul_le chi u

def cutoffValueHolderConst
    (Kchi Ku : NNReal)
    (chi : BoundedContinuousFunction V Real)
    (u : BoundedContinuousFunction V F) : NNReal :=
  ‖chi‖₊ * Ku + ‖u‖₊ * Kchi

omit [NormedSpace Real V] in
theorem cutoffValue_holderWith
    {alpha Kchi Ku : NNReal}
    (chi : BoundedContinuousFunction V Real)
    (u : BoundedContinuousFunction V F)
    (hchi : HolderWith Kchi alpha (chi : V → Real))
    (hu : HolderWith Ku alpha (u : V → F)) :
    HolderWith (cutoffValueHolderConst Kchi Ku chi u) alpha
      (cutoffValue chi u : V → F) := by
  intro x y
  change edist (((chi : V → Real) • (u : V → F)) x)
    (((chi : V → Real) • (u : V → F)) y) ≤
      ↑(‖chi‖₊ * Ku + ‖u‖₊ * Kchi) * edist x y ^ (alpha : Real)
  exact (holderWith_smul_of_norm_le hchi hu
    (fun z ↦ by simpa using chi.norm_coe_le_norm z)
    (fun z ↦ by simpa using u.norm_coe_le_norm z)) x y

end DifferentialGeometry.Analysis.Schauder

end

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaSeedReducedVolumeWide
public import DifferentialGeometry.Analysis.Asymptotics.AsymptoticRatio

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter

namespace DifferentialGeometry.RicciFlow.LongTime

theorem nrDoubling_of_blockRatio_three {nr : ℝ → ℝ} (hanti : AntitoneOn nr (Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < nr t)
    (hratio : ∃ C : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      nr ((3 : ℝ) ^ k) ≤ C * nr ((3 : ℝ) ^ (k + 1))) :
    ∃ C T₀ : ℝ, ∀ t : ℝ, T₀ ≤ t → nr (3 * t / 4) ≤ C * nr t :=
  DifferentialGeometry.Analysis.nrDoubling_of_blockRatio (b := 3) (by norm_num) hanti hpos hratio

end DifferentialGeometry.RicciFlow.LongTime

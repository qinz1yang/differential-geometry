import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HChart_O43
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HModel_S112

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.CheegerGromovCompactness
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem hchart_S112 (H : FiniteVolumeHyperbolicModel.{u}) :
    ∀ (A : CkAtlas_S15 (𝓡 3) H.Carrier) (D : Set H.Carrier) (k : ℕ) (ε : ℝ),
      IsCompact D → D ⊆ A.cover → 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (F : H.Carrier → H.Carrier) (O : Set H.Carrier), IsOpen O → D ⊆ O →
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ F O → CkCloseInAtlas_CX3 A D (k + 1) δ F →
          ∀ j : ℕ, j ≤ k → ∀ q ∈ D, ckErr_S45 H H.metric 1 F j q ≤ ε :=
  hchart_of_model_O43 H (hmodel_S112 H)

end DifferentialGeometry.RicciFlow.LongTime

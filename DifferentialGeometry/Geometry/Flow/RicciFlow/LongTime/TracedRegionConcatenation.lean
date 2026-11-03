module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceConcat
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.TracedRegion

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_backwardPointTrace_isTracedRegion_of_concat {H : ObservedHistory.{u}} {a₂ a₁ top : Icc (0 : ℝ) H.horizon}
    (ha : a₂ ≤ a₁) (hb : a₁ ≤ top) {x : (H.stageAt top).Carrier} {ρ τ K : ℝ}
    (X : BackwardPointTrace H (H.activeStage a₁) (H.activeStage top) (H.activeStage_mono hb) x)
    (hX : ∀ (w : Icc (0 : ℝ) H.horizon) (haw : a₁ ≤ w) (hwt : w ≤ top),
      H.isTracedRegion w (X.point (H.activeStage w) (H.activeStage_mono haw)
        (H.activeStage_mono hwt)) ρ τ K)
    (Y : BackwardPointTrace H (H.activeStage a₂) (H.activeStage a₁) (H.activeStage_mono ha)
      (X.point (H.activeStage a₁) le_rfl (H.activeStage_mono hb)))
    (hY : ∀ (w : Icc (0 : ℝ) H.horizon) (haw : a₂ ≤ w) (hwa : w ≤ a₁),
      H.isTracedRegion w (Y.point (H.activeStage w) (H.activeStage_mono haw)
        (H.activeStage_mono hwa)) ρ τ K) :
    ∃ Z : BackwardPointTrace H (H.activeStage a₂) (H.activeStage top)
        (H.activeStage_mono (ha.trans hb)) x,
      ∀ (w : Icc (0 : ℝ) H.horizon) (haw : a₂ ≤ w) (hwt : w ≤ top),
        H.isTracedRegion w (Z.point (H.activeStage w) (H.activeStage_mono haw)
          (H.activeStage_mono hwt)) ρ τ K := by
  refine ⟨X.concat Y, fun w haw hwt => ?_⟩
  by_cases hw : w ≤ a₁
  · have he : (X.concat Y).point (H.activeStage w) (H.activeStage_mono haw)
        (H.activeStage_mono hwt) =
        Y.point (H.activeStage w) (H.activeStage_mono haw) (H.activeStage_mono hw) :=
      BackwardPointTrace.concat_point_of_le X Y _ _ _ (H.activeStage_mono hw)
    rw [he]
    exact hY w haw hw
  · have hw' : a₁ ≤ w := le_of_lt (lt_of_not_ge hw)
    have he : (X.concat Y).point (H.activeStage w) (H.activeStage_mono haw)
        (H.activeStage_mono hwt) =
        X.point (H.activeStage w) (H.activeStage_mono hw') (H.activeStage_mono hwt) :=
      BackwardPointTrace.concat_point_of_ge X Y _ _ _ (H.activeStage_mono hw')
    rw [he]
    exact hX w hw' hwt

end DifferentialGeometry.RicciFlow.LongTime

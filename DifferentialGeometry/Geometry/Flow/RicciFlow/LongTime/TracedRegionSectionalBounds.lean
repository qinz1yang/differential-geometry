module

public import DifferentialGeometry.Geometry.Comparison.SectionalLowerBound
public import DifferentialGeometry.Analysis.Calculus.SecondDifference
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.TracedRegion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceConcat

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem sectional_of_traced {H : ObservedHistory.{u}} {u : Icc (0 : ℝ) H.horizon}
    {p : (H.stageAt u).Carrier} {ρ τ K : ℝ} (h : H.isTracedRegion u p ρ τ K) (hK : 0 ≤ K) :
    ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage u) u) p ρ,
      SectionalBoundedBelowAt (H.stageMetric (H.activeStage u) u) q (-K) := by
  obtain ⟨_, _, a, hat, _, htr⟩ := h
  intro q hq
  obtain ⟨A, hA⟩ := htr q hq
  have h1 := hA.1 u hat le_rfl
  have he : A.point (H.activeStage u) (H.activeStage_mono hat) (H.activeStage_mono le_rfl) = q :=
    A.endpoint_eq
  rw [he] at h1
  apply sectionalBoundedBelowAt_neg_of_sqrt_normSq0S_le
  calc Real.sqrt _ ≤ Real.sqrt (K ^ 2) := Real.sqrt_le_sqrt h1
    _ = K := Real.sqrt_sq hK

theorem inputs_of_traced_family {H : ObservedHistory.{u}}
    {top a : Icc (0 : ℝ) H.horizon} {hat : a ≤ top} {x0 : (H.stageAt top).Carrier}
    (X : BackwardPointTrace H (H.activeStage a) (H.activeStage top) (H.activeStage_mono hat) x0)
    {ρ τ K r1 : ℝ} (hK : 0 ≤ K) (hr1 : r1 ≤ ρ) (hKr : K ≤ (r1 ^ 2)⁻¹)
    (hTF : ∀ (u : Icc (0 : ℝ) H.horizon) (hau : a ≤ u) (hut : u ≤ top),
      H.isTracedRegion u (X.point (H.activeStage u) (H.activeStage_mono hau)
        (H.activeStage_mono hut)) ρ τ K)
    (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top) (hwin : (top : ℝ) - τ ≤ v) :
    ∀ (u : Icc (0 : ℝ) H.horizon) (hvu : v ≤ u) (hut : u ≤ top),
      ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage u) u)
          ((X.restrictFirst (H.activeStage_mono hav) (H.activeStage_mono hvt)).point
            (H.activeStage u) (H.activeStage_mono hvu) (H.activeStage_mono hut)) r1,
        (∃ A : BackwardPointTrace H (H.activeStage v) (H.activeStage u)
            (H.activeStage_mono hvu) q, A.isRmBoundedBy (hat := hvu) K) ∧
          SectionalBoundedBelowAt (H.stageMetric (H.activeStage u) u) q (-(r1 ^ 2)⁻¹) := by
  intro u hvu hut q hq
  have hTFu := hTF u (hav.trans hvu) hut
  have hq' : q ∈ riemannianBallOf (H.stageMetric (H.activeStage u) u)
      (X.point (H.activeStage u) (H.activeStage_mono (hav.trans hvu))
        (H.activeStage_mono hut)) ρ :=
    riemannianBallOf_mono _ _ hr1 hq
  refine ⟨?_, (sectional_of_traced hTFu hK q hq').mono (neg_le_neg hKr)⟩
  obtain ⟨_, _, b, hbu, hbeq, htr⟩ := hTFu
  obtain ⟨A, hA⟩ := htr q hq'
  have hut' : (u : ℝ) ≤ top := hut
  have hbv : b ≤ v := by
    change (b : ℝ) ≤ v
    rw [hbeq]
    linarith
  exact ⟨A.restrictFirst (H.activeStage_mono hbv) (H.activeStage_mono hvu),
    BackwardPointTrace.isRmBoundedBy.restrictFirst A hA hbv hvu⟩

end DifferentialGeometry.RicciFlow.LongTime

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

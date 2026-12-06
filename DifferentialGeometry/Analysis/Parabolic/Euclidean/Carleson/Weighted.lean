module

public import DifferentialGeometry.Analysis.Parabolic.Euclidean.Carleson.Rough

public section

set_option autoImplicit false

section

open MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Euclidean

section Linear

variable {V G F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] in
theorem linear_weighted_bound_on (A : ℝ × V → G →L[ℝ] F)
    {T K C : ℝ} {d : ℝ × V → G}
    (hK : ∀ t x, 0 < t → t ≤ T → ‖A (t, x)‖ ≤ K)
    (hK0 : 0 ≤ K) (hd : GradientWeightedBound T C d) :
    GradientWeightedBound T (K * C) (fun z ↦ A z (d z)) := by
  let A' : ℝ × V → G →L[ℝ] F :=
    fun z ↦ if 0 < z.1 ∧ z.1 ≤ T then A z else 0
  have hK' : ∀ z, ‖A' z‖ ≤ K := by
    intro z
    by_cases hz : 0 < z.1 ∧ z.1 ≤ T
    · simpa [A', hz] using hK z.1 z.2 hz.1 hz.2
    · simpa [A', hz] using hK0
  have h := linear_weighted_bound A' hK' hK0 hd
  intro t x ht hT
  simpa [A', ht, hT] using h t x ht hT

theorem linear_carleson_bound_on (A : ℝ × V → G →L[ℝ] F)
    {T K : ℝ} {C : ℝ≥0∞} {d : ℝ × V → G}
    (hK : ∀ t x, 0 < t → t ≤ T → ‖A (t, x)‖ ≤ K)
    (hK0 : 0 ≤ K)
    (hae : AEStronglyMeasurable (fun z ↦ A z (d z))
      (Euclidean.kochLammVolume : Measure (ℝ × V)))
    (hd : GradientCarlesonBound T C d) :
    GradientCarlesonBound T (ENNReal.ofReal (K ^ 2) * C) (fun z ↦ A z (d z)) := by
  let S : Set (ℝ × V) := {z | 0 < z.1 ∧ z.1 ≤ T}
  have hS : MeasurableSet S := by
    have h1 : MeasurableSet {z : ℝ × V | 0 < z.1} :=
      measurableSet_Ioi.preimage measurable_fst
    have h2 : MeasurableSet {z : ℝ × V | z.1 ≤ T} :=
      measurableSet_Iic.preimage measurable_fst
    dsimp only [S]
    exact h1.inter h2
  let A' : ℝ × V → G →L[ℝ] F := fun z ↦ if z ∈ S then A z else 0
  have hK' : ∀ z, ‖A' z‖ ≤ K := by
    intro z
    by_cases hz : z ∈ S
    · simpa [A', hz] using hK z.1 z.2 hz.1 hz.2
    · simpa [A', hz] using hK0
  have hae' : AEStronglyMeasurable (fun z ↦ A' z (d z))
      (Euclidean.kochLammVolume : Measure (ℝ × V)) := by
    have hpiece : AEStronglyMeasurable
        (S.piecewise (fun z ↦ A z (d z)) (fun _ ↦ 0))
        (Euclidean.kochLammVolume : Measure (ℝ × V)) :=
      AEStronglyMeasurable.piecewise hS.nullMeasurableSet
        (hae.mono_measure Measure.restrict_le_self) aestronglyMeasurable_const
    have hfun : (fun z ↦ A' z (d z)) =
        S.piecewise (fun z ↦ A z (d z)) (fun _ ↦ 0) := by
      funext z
      by_cases hz : z ∈ S <;> simp [A', Set.piecewise, hz]
    rw [hfun]
    exact hpiece
  have h := linear_carleson_bound A' hK' hK0 hae' hd
  refine ⟨hae, ?_⟩
  intro x R hR hRT
  have hmass : gradientCarlesonMass (fun z ↦ A z (d z)) x R =
      gradientCarlesonMass (fun z ↦ A' z (d z)) x R := by
    unfold gradientCarlesonMass
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioc.prod measurableSet_ball)] with z hz
    have hzS : z ∈ S := ⟨hz.1.1, hz.1.2.trans hRT⟩
    simp [A', hzS]
  rw [hmass]
  exact h.bound x R hR hRT

end Linear

section Bilinear

variable {V G H F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] in
theorem bilinear_weighted_bound_on (B : ℝ × V → G →L[ℝ] H →L[ℝ] F)
    {T K A₁ A₂ : ℝ} {d₁ : ℝ × V → G} {d₂ : ℝ × V → H}
    (hK : ∀ t x, 0 < t → t ≤ T → ‖B (t, x)‖ ≤ K)
    (hK0 : 0 ≤ K) (hA₁ : 0 ≤ A₁)
    (h₁ : GradientWeightedBound T A₁ d₁) (h₂ : GradientWeightedBound T A₂ d₂) :
    SourceWeightedBound T (K * A₁ * A₂) (fun z ↦ B z (d₁ z) (d₂ z)) := by
  let B' : ℝ × V → G →L[ℝ] H →L[ℝ] F :=
    fun z ↦ if 0 < z.1 ∧ z.1 ≤ T then B z else 0
  have hK' : ∀ z, ‖B' z‖ ≤ K := by
    intro z
    by_cases hz : 0 < z.1 ∧ z.1 ≤ T
    · simpa [B', hz] using hK z.1 z.2 hz.1 hz.2
    · simpa [B', hz] using hK0
  have h := bilinear_weighted_bound_of_norm_bound B' hK' hK0 hA₁ h₁ h₂
  intro t x ht hT
  simpa [B', ht, hT] using h t x ht hT

theorem bilinear_carleson_bound_on (B : ℝ × V → G →L[ℝ] H →L[ℝ] F)
    {T K : ℝ} {C₁ C₂ : ℝ≥0∞} {d₁ : ℝ × V → G} {d₂ : ℝ × V → H}
    (hK : ∀ t x, 0 < t → t ≤ T → ‖B (t, x)‖ ≤ K)
    (hK0 : 0 ≤ K)
    (hae : AEStronglyMeasurable (fun z ↦ B z (d₁ z) (d₂ z))
      (Euclidean.kochLammVolume : Measure (ℝ × V)))
    (h₁ : GradientCarlesonBound T C₁ d₁) (h₂ : GradientCarlesonBound T C₂ d₂) :
    SourceCarlesonBound T (ENNReal.ofReal K * (C₁ + C₂))
      (fun z ↦ B z (d₁ z) (d₂ z)) := by
  let S : Set (ℝ × V) := {z | 0 < z.1 ∧ z.1 ≤ T}
  have hS : MeasurableSet S := by
    have h1 : MeasurableSet {z : ℝ × V | 0 < z.1} :=
      measurableSet_Ioi.preimage measurable_fst
    have h2 : MeasurableSet {z : ℝ × V | z.1 ≤ T} :=
      measurableSet_Iic.preimage measurable_fst
    dsimp only [S]
    exact h1.inter h2
  let B' : ℝ × V → G →L[ℝ] H →L[ℝ] F := fun z ↦ if z ∈ S then B z else 0
  have hK' : ∀ z, ‖B' z‖ ≤ K := by
    intro z
    by_cases hz : z ∈ S
    · simpa [B', hz] using hK z.1 z.2 hz.1 hz.2
    · simpa [B', hz] using hK0
  have hae' : AEStronglyMeasurable (fun z ↦ B' z (d₁ z) (d₂ z))
      (Euclidean.kochLammVolume : Measure (ℝ × V)) := by
    have hpiece : AEStronglyMeasurable
        (S.piecewise (fun z ↦ B z (d₁ z) (d₂ z)) (fun _ ↦ 0))
        (Euclidean.kochLammVolume : Measure (ℝ × V)) :=
      AEStronglyMeasurable.piecewise hS.nullMeasurableSet
        (hae.mono_measure Measure.restrict_le_self) aestronglyMeasurable_const
    have hfun : (fun z ↦ B' z (d₁ z) (d₂ z)) =
        S.piecewise (fun z ↦ B z (d₁ z) (d₂ z)) (fun _ ↦ 0) := by
      funext z
      by_cases hz : z ∈ S <;> simp [B', Set.piecewise, hz]
    rw [hfun]
    exact hpiece
  have h := bilinear_carleson_bound_of_norm_bound B' hK' hK0 hae' h₁ h₂
  refine ⟨hae, ?_⟩
  intro x R hR hRT
  have hmass : sourceCarlesonMass (fun z ↦ B z (d₁ z) (d₂ z)) x R =
      sourceCarlesonMass (fun z ↦ B' z (d₁ z) (d₂ z)) x R := by
    unfold sourceCarlesonMass
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioc.prod measurableSet_ball)] with z hz
    have hzS : z ∈ S := ⟨hz.1.1, hz.1.2.trans hRT⟩
    simp [B', hzS]
  rw [hmass]
  exact h.bound x R hR hRT

end Bilinear

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry

end

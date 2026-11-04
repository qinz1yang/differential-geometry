module

public import DifferentialGeometry.Geometry.Connection.ChartFrame.ChartSection

@[expose] public section

noncomputable section

open Bundle Manifold Set

open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
theorem hasMFDerivWithinAt_of_hasFDerivWithinAt_chartReading
    {c : ℝ → M} {α : M} {s : Set ℝ} {t : ℝ}
    (ht : t ∈ s) (hsrc : ∀ r ∈ s, c r ∈ (chartAt H α).source)
    {L : ℝ →L[ℝ] E}
    (h : HasFDerivWithinAt (fun r => extChartAt I α (c r)) L s t) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) I c s t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Connection.trivFromE (I := I) α (c t) (L 1))) := by
  have hf : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => extChartAt I α (c r)) s t L :=
    h.hasMFDerivWithinAt
  have hg : HasMFDerivAt[Set.range (I : H → E)] (extChartAt I α).symm
      (extChartAt I α (c t)) (Connection.trivFromE (I := I) α (c t)) := by
    have h1 :=
      (mdifferentiableWithinAt_extChartAt_symm (I := I)
        ((extChartAt I α).map_source (by rw [extChartAt_source]; exact hsrc t ht))
        ).hasMFDerivWithinAt
    rwa [← TangentBundle.symmL_trivializationAt (I := I) (hsrc t ht)] at h1
  have hcomp := HasMFDerivWithinAt.comp t hg hf
    (fun r _ => show extChartAt I α (c r) ∈ Set.range (I : H → E) from
      ⟨(chartAt H α) (c r), rfl⟩)
  have hcongr : Set.EqOn ((extChartAt I α).symm ∘ fun r => extChartAt I α (c r)) c s :=
    fun r hr => (extChartAt I α).left_inv (by rw [extChartAt_source]; exact hsrc r hr)
  have hkey : (Connection.trivFromE (I := I) α (c t)).comp L =
      (1 : ℝ →L[ℝ] ℝ).smulRight
        (Connection.trivFromE (I := I) α (c t) (L 1)) := by
    ext
    simp [ContinuousLinearMap.smulRight_apply]
  rw [← hkey]
  refine HasMFDerivWithinAt.congr_of_eventuallyEq
    (f := fun r => (extChartAt I α).symm (extChartAt I α (c r))) (f₁ := c) hcomp ?_ ?_
  · exact Filter.eventuallyEq_of_mem self_mem_nhdsWithin hcongr.symm
  · exact (hcongr ht).symm

omit [FiniteDimensional ℝ E] in
private theorem hasFDerivWithinAt_of_hasMFDerivWithinAt_chartReading
    {c : ℝ → M} {α : M} {s : Set ℝ} {t : ℝ}
    (ht : t ∈ s) (hsrc : ∀ r ∈ s, c r ∈ (chartAt H α).source)
    {v : TangentSpace I (c t)}
    (h : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I c s t ((1 : ℝ →L[ℝ] ℝ).smulRight v)) :
    HasFDerivWithinAt (fun r => extChartAt I α (c r))
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Connection.trivToE (I := I) α (c t) v)) s t := by
  have hψ : HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I α) (c t)
      (Connection.trivToE (I := I) α (c t)) := by
    have h1 := (mdifferentiableAt_extChartAt (I := I) (hsrc t ht)).hasMFDerivAt
    rwa [← TangentBundle.continuousLinearMapAt_trivializationAt (I := I) (hsrc t ht)] at h1
  have hcomp := HasMFDerivWithinAt.comp t (hasMFDerivWithinAt_univ.mpr hψ) h
    (fun _ _ => mem_univ _)
  have hkey : (Connection.trivToE (I := I) α (c t)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight v) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (Connection.trivToE (I := I) α (c t) v) := by
    ext
    simp [ContinuousLinearMap.smulRight_apply]
  rw [← hkey]
  exact hcomp.hasFDerivWithinAt

omit [FiniteDimensional ℝ E] in
theorem hasMFDerivWithinAt_iff_hasFDerivWithinAt_extChartAt
    {c : ℝ → M} {α : M} {s : Set ℝ} {t : ℝ} (ht : t ∈ s)
    (hsrc : ∀ r ∈ s, c r ∈ (chartAt H α).source) {L : ℝ →L[ℝ] E} :
    HasFDerivWithinAt (fun r => extChartAt I α (c r)) L s t ↔
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I c s t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (Connection.trivFromE (I := I) α (c t) (L 1))) := by
  constructor
  · exact hasMFDerivWithinAt_of_hasFDerivWithinAt_chartReading ht hsrc
  · intro h
    have hbase := hasFDerivWithinAt_of_hasMFDerivWithinAt_chartReading (I := I) ht hsrc h
    have hL : L = (1 : ℝ →L[ℝ] ℝ).smulRight (L 1) := by
      apply ContinuousLinearMap.ext
      intro x
      simpa using (L.map_smul x (1 : ℝ))
    rw [hL]
    rw [(trivializationAt E (TangentSpace (I)) (α)).continuousLinearMapAt_symmL (R := ℝ) (hsrc t ht) (L 1)] at hbase
    exact hbase


end Geometry
end DifferentialGeometry

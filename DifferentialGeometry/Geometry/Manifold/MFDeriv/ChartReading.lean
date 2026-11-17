module

public import DifferentialGeometry.Geometry.Connection.ChartFrame.ChartSection
public import DifferentialGeometry.Geometry.TensorField.Defs

@[expose] public section

noncomputable section

open Bundle Manifold Set

open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
theorem hasFDerivWithinAt_chartReading_of_hasMFDerivWithinAt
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
theorem fderiv_chartReading_eq (c : ℝ → M) (α : M) (t : ℝ)
    (hct : c t ∈ (chartAt H α).source)
    (hsrc : ∀ᶠ r in 𝓝 t, c r ∈ (chartAt H α).source)
    (hd : MDifferentiableAt 𝓘(ℝ, ℝ) I c t) :
    fderiv ℝ (fun r => extChartAt I α (c r)) t 1 =
      Connection.trivToE (I := I) α (c t) (mfderiv 𝓘(ℝ, ℝ) I c t (1 : ℝ)) := by
  have hcs : ContinuousSMul ℝ (TangentSpace I (c t)) := inferInstance
  have hkey : mfderiv 𝓘(ℝ, ℝ) I c t =
      (1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv 𝓘(ℝ, ℝ) I c t (1 : ℝ)) :=
    (@ContinuousLinearMap.toSpanSingleton_apply_map_one ℝ _
      (TangentSpace I (c t)) _ _ _ _ hcs
        (mfderiv 𝓘(ℝ, ℝ) I c t)).symm
  have hs_nhds : c ⁻¹' (chartAt H α).source ∈ 𝓝 t := hsrc
  have hts : t ∈ c ⁻¹' (chartAt H α).source := hct
  have hwit : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I c (c ⁻¹' (chartAt H α).source) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv 𝓘(ℝ, ℝ) I c t (1 : ℝ))) := by
    have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I c univ t (mfderiv 𝓘(ℝ, ℝ) I c t) :=
      hasMFDerivWithinAt_univ.mpr hd.hasMFDerivAt
    have h2 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I c (c ⁻¹' (chartAt H α).source) t
        (mfderiv 𝓘(ℝ, ℝ) I c t) :=
      HasMFDerivWithinAt.mono h1 (subset_univ _)
    rwa [hkey] at h2
  have hb := hasFDerivWithinAt_chartReading_of_hasMFDerivWithinAt (I := I) hts
    (fun r hr => hr) hwit
  have hAt : HasFDerivAt (fun r => extChartAt I α (c r))
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Connection.trivToE (I := I) α (c t)
        (mfderiv 𝓘(ℝ, ℝ) I c t (1 : ℝ)))) t :=
    hb.hasFDerivAt hs_nhds
  rw [hAt.fderiv]
  simp [ContinuousLinearMap.smulRight_apply]

end DifferentialGeometry.Geometry

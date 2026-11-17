module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] in
theorem slice_mfderivWithin_eq {Φ : ℝ × ℝ → M} {J : Set ℝ} {x t : ℝ} (ht : t ∈ J)
    (hΦ : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I Φ (univ ×ˢ J) (x, t)) :
    mfderivWithin 𝓘(ℝ, ℝ) I (fun y : ℝ => Φ (y, t)) univ x =
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I Φ (univ ×ˢ J) (x, t)).comp
        (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
  have hψ : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y : ℝ => (y, t)) univ x
      (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
    ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) x).prodMk
      (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) t x)).hasMFDerivWithinAt
  have hmaps : (univ : Set ℝ) ⊆ (fun y : ℝ => (y, t)) ⁻¹' (univ ×ˢ J) :=
    fun y _ => ⟨mem_univ y, ht⟩
  exact (hΦ.hasMFDerivWithinAt.comp x hψ hmaps).mfderivWithin
    (uniqueMDiffWithinAt_univ (𝓘(ℝ, ℝ)))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] in
theorem mfderiv_slice_eq {Φ : ℝ × ℝ → M} {J : Set ℝ} {x t : ℝ} (ht : t ∈ J)
    (hΦ : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I Φ (univ ×ˢ J) (x, t)) :
    mfderiv 𝓘(ℝ, ℝ) I (fun y : ℝ => Φ (y, t)) x (1 : ℝ) =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) I Φ (univ ×ˢ J) (x, t) ((1 : ℝ), (0 : ℝ)) := by
  rw [← mfderivWithin_univ (I := 𝓘(ℝ, ℝ)) (I' := I) (f := fun y : ℝ => Φ (y, t)),
    slice_mfderivWithin_eq ht hΦ]
  rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem continuousOn_tangentMapWithin_slice {a b : ℝ} (hab : a < b) {Φ : ℝ × ℝ → M}
    (hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ Φ (univ ×ˢ Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ =>
      (⟨Φ p, mfderivWithin 𝓘(ℝ, ℝ × ℝ) I Φ (univ ×ˢ Icc a b) p
        ((1 : ℝ), (0 : ℝ))⟩ : TangentBundle I M))
      (Icc (0 : ℝ) 1 ×ˢ Icc a b) := by
  have hS : UniqueMDiffOn (𝓘(ℝ, ℝ × ℝ)) ((univ : Set ℝ) ×ˢ Icc a b) :=
    uniqueMDiffOn_iff_uniqueDiffOn.mpr
      (UniqueDiffOn.prod uniqueDiffOn_univ (uniqueDiffOn_Icc hab))
  have hT := hΦ.contMDiffOn_tangentMapWithin (m := 0) (by simp) hS
  have hcont : ContinuousOn (tangentMapWithin 𝓘(ℝ, ℝ × ℝ) I Φ (univ ×ˢ Icc a b))
      (Bundle.TotalSpace.proj ⁻¹' ((univ : Set ℝ) ×ˢ Icc a b)) := hT.continuousOn
  have hlam : Continuous (fun p : ℝ × ℝ =>
      (Bundle.TotalSpace.mk' (ℝ × ℝ) p ((1 : ℝ), (0 : ℝ)) :
        TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hlammaps : Set.MapsTo (fun p : ℝ × ℝ =>
      (Bundle.TotalSpace.mk' (ℝ × ℝ) p ((1 : ℝ), (0 : ℝ)) :
        TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)))
      (Icc (0 : ℝ) 1 ×ˢ Icc a b)
      (Bundle.TotalSpace.proj ⁻¹' ((univ : Set ℝ) ×ˢ Icc a b)) :=
    fun p hp => ⟨mem_univ p.1, hp.2⟩
  exact (hcont.comp hlam.continuousOn hlammaps).congr (fun p _ => rfl)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] in
theorem hasMFDerivWithinAt_smulRight_value_unique {f : ℝ → M} {t : ℝ} {s : Set ℝ}
    (hs : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) s t) {v w : TangentSpace I (f t)}
    (h₁ : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I f s t ((1 : ℝ →L[ℝ] ℝ).smulRight v))
    (h₂ : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I f s t ((1 : ℝ →L[ℝ] ℝ).smulRight w)) :
    v = w := by
  have hL := hs.eq h₁ h₂
  have h := congrArg (fun L : ℝ →L[ℝ] TangentSpace I (f t) => L 1) hL
  simpa only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] using h

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] in
theorem mfderivWithin_Icc_eq_mfderiv_of_mem_Ico {F : ℝ → M} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Ico a b) (hd : MDifferentiableAt 𝓘(ℝ, ℝ) I F t₀) :
    mfderivWithin 𝓘(ℝ, ℝ) I F (Icc a b) t₀ = mfderiv 𝓘(ℝ, ℝ) I F t₀ := by
  have hab : a < b := lt_of_le_of_lt ht₀.1 ht₀.2
  exact mfderivWithin_eq_mfderiv
    ((uniqueDiffOn_Icc hab) t₀ ⟨ht₀.1, ht₀.2.le⟩).uniqueMDiffWithinAt hd

end DifferentialGeometry.Geometry

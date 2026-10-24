import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Analysis.Calculus.MeanValue
import DifferentialGeometry.Geometry.Connection.AlongCurve
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Connector

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  [IsContMDiffRiemannianBundle I 1 F V]

omit [FiniteDimensional ℝ F] [IsContMDiffRiemannianBundle I 1 F V] in
private theorem differentiableWithinAt_coord_along
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] {γ : ℝ → M} {Z : ∀ t : ℝ, V (γ t)}
    {J : Set ℝ} {t : ℝ} (he : γ t ∈ e.baseSet)
    (hZ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) J t) :
    DifferentiableWithinAt ℝ (fun s => e.continuousLinearMapAt ℝ (γ s) (Z s)) J t := by
  have h := (e.mdifferentiableWithinAt_totalSpace_iff I
    (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) (e.mem_source.mpr he)).mp hZ
  apply mdifferentiableWithinAt_iff_differentiableWithinAt.mp
  apply h.2.congr_of_eventuallyEq
  · filter_upwards [h.1.continuousWithinAt.preimage_mem_nhdsWithin
      (e.open_baseSet.mem_nhds he)] with s hs
    exact e.continuousLinearMapAt_apply_of_mem ℝ hs (Z s)
  · exact e.continuousLinearMapAt_apply_of_mem ℝ he (Z t)

theorem IsMetricCompatible.derivAlongWithin_inner
    {cov : CovariantDerivative I F V} (hcov : cov.IsMetricCompatible)
    {γ : ℝ → M} {Z W : ∀ t : ℝ, V (γ t)} {J : Set ℝ} {t : ℝ}
    (hZ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) J t)
    (hW : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, W s⟩ : TotalSpace F V)) J t) :
    derivWithin (fun s => inner ℝ (Z s) (W s)) J t =
      inner ℝ (cov.derivAlongWithin γ Z J t) (W t) +
        inner ℝ (Z t) (cov.derivAlongWithin γ W J t) := by
  by_cases hJ : UniqueDiffWithinAt ℝ J t
  · have harg : DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
        (I := 𝓘(ℝ, ℝ)) t
        ((NormedSpace.fromTangentSpace t).symm 1) = 1 := by
      rw [DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv_apply]
      rfl
    have hderiv : mvfderivWithin 𝓘(ℝ, ℝ)
        (fun s => inner ℝ (Z s) (W s)) J t
        ((NormedSpace.fromTangentSpace t).symm 1) =
        derivWithin (fun s => inner ℝ (Z s) (W s)) J t := by
      rw [DifferentialGeometry.mvfderivWithin_model_apply_eq_fderivWithin, harg]
      exact fderivWithin_derivWithin
    have h := hcov.mvfderivWithin_inner (IP := 𝓘(ℝ, ℝ)) (P := ℝ) (b := γ)
      (Z := Z) (W := W) (s := J) (p := t) hJ.uniqueMDiffWithinAt hZ hW
      ((NormedSpace.fromTangentSpace t).symm 1)
    rw [cov.connector_mfderivWithin_curve hZ,
      cov.connector_mfderivWithin_curve hW, hderiv] at h
    exact h
  · simp only [derivWithin_zero_of_not_uniqueDiffWithinAt hJ,
      cov.derivAlongWithin_eq_zero_of_not_uniqueDiffWithinAt γ Z hJ,
      cov.derivAlongWithin_eq_zero_of_not_uniqueDiffWithinAt γ W hJ,
      inner_zero_left, inner_zero_right, zero_add]

theorem IsMetricCompatible.inner_eq_of_parallel
    {cov : CovariantDerivative I F V} (hcov : cov.IsMetricCompatible)
    {γ : ℝ → M} {Z W : ∀ t : ℝ, V (γ t)} {J : Set ℝ} (hJ : Convex ℝ J)
    (hZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) J)
    (hW : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, W s⟩ : TotalSpace F V)) J)
    (hZpar : ∀ t ∈ J, cov.derivAlongWithin γ Z J t = 0)
    (hWpar : ∀ t ∈ J, cov.derivAlongWithin γ W J t = 0)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    inner ℝ (Z s) (W s) = inner ℝ (Z t) (W t) := by
  have hdiff : DifferentiableOn ℝ (fun r => inner ℝ (Z r) (W r)) J := by
    simpa only [mdifferentiableOn_iff_differentiableOn] using hZ.inner_bundle hW
  have hbound : ∀ r ∈ J, ‖derivWithin (fun q => inner ℝ (Z q) (W q)) J r‖ ≤ 0 := by
    intro r hr
    rw [hcov.derivAlongWithin_inner (hZ r hr) (hW r hr), hZpar r hr, hWpar r hr]
    simp only [inner_zero_left, inner_zero_right, zero_add, norm_zero, le_refl]
  have h := hJ.norm_image_sub_le_of_norm_derivWithin_le hdiff hbound ht hs
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using h

end CovariantDerivative

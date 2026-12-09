module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.Ramps

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace ProductCurve.IsSolutionOn

omit [CompleteSpace E] in
theorem mono {g : ℝ → SmoothRiemannianMetric I M} {lambda : ℝ} {J K : Set ℝ}
    {c : ProductCurve M} (hK : K ⊆ J)
    (huniq : ∀ t ∈ K, UniqueMDiffWithinAt 𝓘(ℝ, ℝ) K t)
    (h : c.IsSolutionOn g lambda J) :
    c.IsSolutionOn g lambda K where
  smooth := ⟨h.smooth.1.mono (Set.prod_mono Subset.rfl hK),
    h.smooth.2.mono (Set.prod_mono Subset.rfl hK)⟩
  immersed := fun x t ht => h.immersed x t (hK ht)
  equation := by
    intro x t ht
    have hy : DifferentiableWithinAt ℝ (c.y x) J t := by
      have hz : ContDiffWithinAt ℝ ∞ (fun s : ℝ => ((x, s) : ℝ × ℝ)) J t := by fun_prop
      exact ((h.smooth.2 (x, t) ⟨mem_univ x, hK ht⟩).comp t hz
        (fun s hs' => ⟨mem_univ x, hs'⟩)).differentiableWithinAt (by simp)
    have hMD : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => c.projection.lift x s) J t :=
      (c.projection.time_slice_contMDiffWithinAt (I := I) J h.smooth.1 x t
        (hK ht)).mdifferentiableWithinAt (by simp)
    have hmem : J ∈ 𝓝[K] t := Filter.mem_of_superset self_mem_nhdsWithin hK
    have h1 : mfderivWithin 𝓘(ℝ, ℝ) I (fun s : ℝ => c.projection.lift x s) K t
        = mfderivWithin 𝓘(ℝ, ℝ) I (fun s : ℝ => c.projection.lift x s) J t :=
      hMD.mfderivWithin_mono_of_mem_nhdsWithin (huniq t ht) hmem
    have h2 : derivWithin (c.y x) K t = derivWithin (c.y x) J t :=
      derivWithin_subset hK (huniq t ht).uniqueDiffWithinAt hy
    have hvel : c.velocity (I := I) K x t = c.velocity (I := I) J x t := by
      simp only [ProductCurve.velocity, CurveMap.velocity, h1, h2]
    rw [hvel]
    exact h.equation x t (hK ht)

omit [CompleteSpace E] in
theorem mono_Icc {g : ℝ → SmoothRiemannianMetric I M} {lambda : ℝ} {a a' b' b : ℝ}
    (ha : a ≤ a') (hb : b' ≤ b) (hab : a' < b') {c : ProductCurve M}
    (h : c.IsSolutionOn g lambda (Icc a b)) :
    c.IsSolutionOn g lambda (Icc a' b') :=
  mono (Icc_subset_Icc ha hb)
    (fun t ht => ((uniqueDiffOn_Icc hab) t ht).uniqueMDiffWithinAt) h

end ProductCurve.IsSolutionOn

namespace ProductCurve.IsRampOn

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem mono {g : ℝ → SmoothRiemannianMetric I M} {lambda : ℝ} {J K : Set ℝ}
    {c : ProductCurve M} (hK : K ⊆ J) (h : c.IsRampOn g lambda J) :
    c.IsRampOn g lambda K :=
  ⟨fun x t ht => h.1 x t (hK ht), fun x t ht => h.2 x t (hK ht)⟩

end ProductCurve.IsRampOn

variable [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]

variable {D : RealTimeInterval} {a b : ℝ}

namespace RampExistenceInput

end RampExistenceInput

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

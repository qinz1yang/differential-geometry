module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.LocalFoldCompetitor

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.ImmersedDiskDivergence.HalfDisk
open scoped Manifold ContDiff Topology NNReal ENNReal ComplexConjugate

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem fold_conormal_sum_eq_zero_of_competitor
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U Ur : ℂ → M} {f : C(closedDisk, M)} {p R : ℝ}
    (hmin : ∀ v : C(closedDisk, M), diskTrace v = diskTrace f →
      (∃ K : ℝ≥0, ∀ z w, riemannianEDistOf g (v z) (v w) ≤
        (K : ℝ≥0∞) * edist z w) →
      riemannianDiskArea g f ≤ riemannianDiskArea g v)
    (hbetter : inwardConormalWithin g U (closedHalfDisk p R) (p : ℂ) +
        tangentSpaceCast 𝓘(ℝ, E) (Ur (p : ℂ)) (U (p : ℂ))
          (inwardConormalWithin g Ur (closedHalfDisk p R) (p : ℂ)) ≠ 0 →
      ∃ v : C(closedDisk, M), diskTrace v = diskTrace f ∧
        (∃ K : ℝ≥0, ∀ z w, riemannianEDistOf g (v z) (v w) ≤
          (K : ℝ≥0∞) * edist z w) ∧
        riemannianDiskArea g v < riemannianDiskArea g f) :
    inwardConormalWithin g U (closedHalfDisk p R) (p : ℂ) +
      tangentSpaceCast 𝓘(ℝ, E) (Ur (p : ℂ)) (U (p : ℂ))
        (inwardConormalWithin g Ur (closedHalfDisk p R) (p : ℂ)) = 0 := by
  by_contra hfold
  obtain ⟨v, hvtrace, hvLip, hvarea⟩ := hbetter hfold
  exact absurd (hmin v hvtrace hvLip) (not_le.mpr hvarea)

theorem fold_conormal_sum_eq_zero_of_minimal
    [FiniteDimensional ℝ E] [T3Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : C(closedDisk, M)) {L : ℝ≥0}
    (huLip : ∀ z w, riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w)
    (hmin : ∀ v : C(closedDisk, M), diskTrace v = diskTrace u →
      (∃ K : ℝ≥0, ∀ z w, riemannianEDistOf g (v z) (v w) ≤
        (K : ℝ≥0∞) * edist z w) →
      riemannianDiskArea g u ≤ riemannianDiskArea g v)
    {p R : ℝ} (hR : 0 < R) (hpR : ‖(p : ℂ)‖ + R < 1)
    (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (diskExtension u) (closedHalfDisk p R))
    (hUr : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (diskExtension u ∘ conj) (closedHalfDisk p R))
    (hi : ∀ z ∈ closedHalfDisk p R, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) (closedHalfDisk p R) z))
    (hir : ∀ z ∈ closedHalfDisk p R, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u ∘ conj) (closedHalfDisk p R) z))
    (hUi : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u) (openHalfDisk p R))
    (hUri : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u ∘ conj) (openHalfDisk p R))
    (hconf : ∀ z ∈ (openHalfDisk p R : Set ℂ), DiskMapConformalAt g (diskExtension u) z)
    (hconfr : ∀ z ∈ (openHalfDisk p R : Set ℂ), DiskMapConformalAt g (diskExtension u ∘ conj) z)
    (htension : ∀ z ∈ (openHalfDisk p R : Set ℂ), diskMapTension g (diskExtension u) z = 0)
    (htensionr : ∀ z ∈ (openHalfDisk p R : Set ℂ),
      diskMapTension g (diskExtension u ∘ conj) z = 0) :
    inwardConormalWithin g (diskExtension u) (closedHalfDisk p R) (p : ℂ) +
      tangentSpaceCast 𝓘(ℝ, E) ((diskExtension u ∘ conj) (p : ℂ)) (diskExtension u (p : ℂ))
        (inwardConormalWithin g (diskExtension u ∘ conj) (closedHalfDisk p R) (p : ℂ)) = 0 := by
  refine fold_conormal_sum_eq_zero_of_competitor g (U := diskExtension u)
    (Ur := diskExtension u ∘ conj) (f := u) hmin ?_
  intro hfold
  obtain ⟨v, K, -, -, -, -, -, -, hvLip, hvtrace, -, hvarea⟩ :=
    exists_better_competitor_of_fold g u huLip (W := Set.univ) (Set.subset_univ _) hR hpR
      hU hUr hi hir hUi hUri hconf hconfr htension htensionr
      (by rw [interior_univ]; exact Set.mem_univ _) hfold
  exact ⟨v, hvtrace, ⟨K, hvLip⟩, hvarea⟩

end DifferentialGeometry.Geometry

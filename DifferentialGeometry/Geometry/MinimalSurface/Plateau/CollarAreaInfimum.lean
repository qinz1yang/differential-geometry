import DifferentialGeometry.Geometry.Metric.RestrictionDistance
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.ConfinedMorreyDisk
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.ConstrainedInfimum

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter Metric MeasureTheory
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem lipschitz_liftToOpen [T3Space N] (G : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (O : TopologicalSpace.Opens N) {V : C(closedDisk, N)} (hVO : Set.range V ⊆ O) {L : ℝ≥0}
    (hV : ∀ z w, riemannianEDistOf G (V z) (V w) ≤ (L : ℝ≥0∞) * edist z w) :
    ∃ K' : ℝ≥0, ∀ z w, riemannianEDistOf (G.restrictOpen O) (liftToOpen V hVO z)
      (liftToOpen V hVO w) ≤ (K' : ℝ≥0∞) * edist z w := by
  obtain ⟨K, hK⟩ := exists_lipschitz_liftToOpen G O hVO hV
  exact ⟨K, fun z w => by simpa [liftToOpen] using hK z w⟩

section Component

variable (X : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : N → Type _)⟯)
  (hXc : IsCompact (tsupport (X : (x : N) → TangentSpace 𝓘(ℝ, E) x)))
  {ρ : N → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) {β : ℝ → ℝ}
  (hdρ : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ y (X y) = -β (ρ y))
  (hβ0 : ∀ r, 0 ≤ β r) (hβ1 : ∀ r, β r ≤ 1) {a b : ℝ}
  (hβeq : ∀ r, a ≤ r → r ≤ b → β r = 1)

include hρ hdρ hβ0 hβ1 hβeq in
theorem collarProj_mem_interior_of_mem {K : Set N} (hKcl : IsClosed K) {hi : ℝ}
    (hhib : hi ≤ b) (hKρ : K ⊆ {x | ρ x ≤ hi}) (hfr : frontier K ⊆ {x | ρ x = hi})
    (hKcomp : ∀ S : Set N, IsPreconnected S → S ⊆ {x | ρ x ≤ hi} → (S ∩ K).Nonempty → S ⊆ K)
    {c : ℝ} (hac : a ≤ c) (hchi : c < hi) {y : N} (hy : y ∈ K) :
    collarProj X hXc ρ c y ∈ interior K := by
  exact collarProj_mem_interior_of_mem_of_rho_le X hXc hρ hdρ hβ0 hβ1 hβeq hKcl hhib
    hy (hKρ hy) hfr hKcomp hac hchi

end Component

theorem inf_K_eq_inf_Ko [T3Space N] (G : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    {ρ : N → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) {b δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hcpt : IsCompact {x | ρ x ≤ -b + η})
    (hcoll : ∀ x, -b - δ ≤ ρ x → ρ x ≤ -b → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ x ≠ 0 ∧
      ∀ v : TangentSpace 𝓘(ℝ, E) x, v ≠ 0 → 0 < hessFun G ρ x v v)
    {K : Set N} (hKcl : IsClosed K) (hKρ : K ⊆ {x | ρ x ≤ -b})
    (hfr : frontier K ⊆ {x | ρ x = -b})
    (hKcomp : ∀ S : Set N, IsPreconnected S → S ⊆ {x | ρ x ≤ -b} → (S ∩ K).Nonempty → S ⊆ K)
    (Ko : TopologicalSpace.Opens N) (hKo : (Ko : Set N) = interior K) {Γ : freeLoop Ko}
    (hΓρ : ∀ θ, ρ (Γ θ : N) < -b - δ) :
    let ι : C(Ko, N) := ⟨Subtype.val, continuous_subtype_val⟩
    let SK : Set C(closedDisk, N) := {v | Set.range v ⊆ K ∧ DiskWeakJordanTrace (ι.comp Γ) v ∧
      ∃ L : ℝ≥0, ∀ z w, riemannianEDistOf G (v z) (v w) ≤ (L : ℝ≥0∞) * edist z w}
    let SKo : Set C(closedDisk, Ko) := {w | DiskWeakJordanTrace Γ w ∧
      ∃ L : ℝ≥0, ∀ z z', riemannianEDistOf (G.restrictOpen Ko) (w z) (w z') ≤
        (L : ℝ≥0∞) * edist z z'}
    (∀ v ∈ SK, ∃ w ∈ SKo, riemannianDiskArea (G.restrictOpen Ko) w ≤ riemannianDiskArea G v) ∧
    (∀ w ∈ SKo, ι.comp w ∈ SK ∧
      riemannianDiskArea G (ι.comp w) = riemannianDiskArea (G.restrictOpen Ko) w) ∧
    sInf ((fun v : C(closedDisk, N) => riemannianDiskArea G v) '' SK) =
      sInf ((fun w : C(closedDisk, Ko) => riemannianDiskArea (G.restrictOpen Ko) w) '' SKo) := by
  intro ι SK SKo
  refine ⟨?_, ?_, ?_⟩
  · rintro v ⟨hvK, hvt, hvL⟩
    obtain ⟨w, hwt, hwL, hle⟩ := exists_area_le_of_mem_constrained_disk G hρ hδ hη hcpt hcoll
      hKcl hKρ hfr hKcomp Ko hKo hΓρ hvK hvt hvL
    exact ⟨w, ⟨hwt, hwL⟩, hle⟩
  · rintro w ⟨hwt, L, hwL⟩
    refine ⟨⟨?_, diskWeakJordanTrace_comp_val (fun θ => rfl) hwt, L, fun z z' =>
      (riemannianEDistOf_le_restrictOpen G Ko (w z) (w z')).trans (hwL z z')⟩, ?_⟩
    · rintro _ ⟨z, rfl⟩
      exact interior_subset (show ((w z : Ko) : N) ∈ interior K by rw [← hKo]; exact (w z).2)
    · exact (riemannianDiskArea_restrictOpen G Ko w).symm
  · exact sInf_area_image_eq_sInf_interior G hρ hδ hη hcpt hcoll hKcl hKρ hfr hKcomp Ko hKo hΓρ

end DifferentialGeometry.Geometry

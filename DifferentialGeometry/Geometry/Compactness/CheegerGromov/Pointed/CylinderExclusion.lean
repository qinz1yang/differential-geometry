module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CompactEmbedding
public import DifferentialGeometry.Topology.ProjectiveSpace.CylinderProjectiveSlice
public import DifferentialGeometry.Topology.ProjectiveSpace.SmoothNonembedding
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingDiffeomorph
public import Mathlib.Geometry.Manifold.Sheaf.Basic

@[expose] public section

noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open _root_.Manifold
open DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Manifold

local notation "CylinderI" => ModelWithCorners.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ)

section

variable {𝕜 : Type*} [RCLike 𝕜]
  {E F G H H' H'' M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F H'}
  {K : ModelWithCorners 𝕜 G H''} [I.Boundaryless] [K.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]
  [TopologicalSpace P] [ChartedSpace H'' P]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold K n P] {f : M → N}

end

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
  (Phi : PointedRiemannianConvergenceMaps (I := I) X L subseq)

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth

include Phi

theorem pointedLimit_not_projectiveSmoothEmbedding
    (hEuclidean : ∀ k : ℕ, (X.obj k).M ≃ₘ⟮I, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) :
    ∀ e : DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.SphereAntipodalQuotient → L.M, ¬ IsSmoothEmbedding (𝓡 2) I ∞ e := by
  intro e he
  obtain ⟨k0, hk0⟩ := pointedMaps_eventually_compactSmoothEmbedding Phi e he
  obtain ⟨f, hf, _, hfeq⟩ := hk0 k0 le_rfl
  let d := hEuclidean (subseq k0)
  have hcomp : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (d ∘ f) :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_diffeomorph_comp_crossModel hf d (by decide)
  apply DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.SphereAntipodalQuotient.not_isSmoothEmbedding_euclideanThree
    (fun x => d (Phi.map k0 (e x)))
  have hmaps : (fun x => d (Phi.map k0 (e x))) = d ∘ f := by
    funext x
    exact congrArg d (hfeq x).symm
  exact hmaps ▸ hcomp

theorem pointedLimit_not_nontrivialCylinderQuotient_diffeomorph
    [FiniteDimensional ℝ E] [I.Boundaryless]
    (hEuclidean : ∀ k : ℕ, (X.obj k).M ≃ₘ⟮I, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) :
    ¬ Nonempty ((DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.SphereAntipodalQuotient × ℝ) ≃ₘ⟮CylinderI, I⟯ L.M) ∧
      ¬ Nonempty (DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.CylinderDiagonalQuotient ≃ₘ⟮CylinderI, I⟯ L.M) := by
  have hlimit := pointedLimit_not_projectiveSmoothEmbedding Phi hEuclidean
  constructor
  · rintro ⟨d⟩
    apply hlimit (d ∘ DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.SphereAntipodalQuotient.zeroSlice)
    exact DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_diffeomorph_comp_crossModel
      DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.SphereAntipodalQuotient.isSmoothEmbedding_zeroSlice d (by decide)
  · rintro ⟨d⟩
    apply hlimit (d ∘ DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.CylinderDiagonalQuotient.projectiveSlice)
    exact DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_diffeomorph_comp_crossModel
      DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.CylinderDiagonalQuotient.isSmoothEmbedding_projectiveSlice d (by decide)

end DifferentialGeometry.CheegerGromovCompactness

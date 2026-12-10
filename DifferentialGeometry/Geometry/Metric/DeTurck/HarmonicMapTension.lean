module

public import DifferentialGeometry.Geometry.Metric.DeTurck.Naturality

@[expose] public section

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric.DeTurck

open DifferentialGeometry.Geometry.Connection.ConnectionDifference

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
  [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [BoundarylessManifold I M] in
theorem connectionDifference_neg (g h : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) :
    connectionDifference (I := I) h g x u v = -connectionDifference (I := I) g h x u v := by
  have hcycle := ConnectionDifference.connectionDifference_cocycle (I := I) g h h x u v
  rw [connectionDifference_self] at hcycle
  exact eq_neg_of_add_eq_zero_left hcycle.symm

def idTension (g h : SmoothRiemannianMetric I M) :
    ∀ x : M, TangentSpace I x := fun x =>
  ∑ i : Fin (Module.finrank ℝ E),
    connectionDifference (I := I) h g x
      (smoothOrthoFrame (I := I) g x i x)
      (smoothOrthoFrame (I := I) g x i x)

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem idTension_eq (g h : SmoothRiemannianMetric I M) (x : M) :
    idTension (I := I) g h x =
      -(deTurckVF (I := I) g h :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x := by
  classical
  rw [ConnectionDifference.deTurckVF_eq_orthoFrame_trace (I := I) g h x]
  rw [idTension, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  exact connectionDifference_neg (I := I) g h x
    (smoothOrthoFrame (I := I) g x i x)
    (smoothOrthoFrame (I := I) g x i x)

def idTensionVF (g h : SmoothRiemannianMetric I M) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  -(deTurckVF (I := I) g h)

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
@[simp] theorem idTensionVF_apply
    (g h : SmoothRiemannianMetric I M) (x : M) :
    idTensionVF (I := I) g h x = idTension (I := I) g h x := by
  rw [idTensionVF, idTension_eq]
  rfl

def diffeoTension (g h : SmoothRiemannianMetric I M)
    (Φ : M ≃ₘ⟮I, I⟯ M) : ∀ y : M, TangentSpace I y :=
  DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ
    (idTension (I := I) g (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric h Φ))

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem tension_image (g h : SmoothRiemannianMetric I M)
    (Φ : M ≃ₘ⟮I, I⟯ M) (x : M) :
    diffeoTension (I := I) g h Φ (Φ x) =
      -mfderiv I I (Φ : M → M) x
        ((deTurckVF (I := I) g (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric h Φ) :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) := by
  rw [diffeoTension, DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_image,
    idTension_eq, map_neg]

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem tension_eq_push (g h : SmoothRiemannianMetric I M)
    (Φ : M ≃ₘ⟮I, I⟯ M) (y : M) :
    diffeoTension (I := I) g h Φ y =
      -DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ
        (deTurckVF (I := I) g (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric h Φ)) y := by
  obtain ⟨x, rfl⟩ := Φ.surjective y
  change diffeoTension (I := I) g h Φ (Φ x) =
    -DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward Φ
      (deTurckVF (I := I) g (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric h Φ)) (Φ x)
  rw [DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_image]
  exact tension_image (I := I) g h Φ x
omit [SigmaCompactSpace M] in
theorem tension_eq (g h : SmoothRiemannianMetric I M)
    (Φ : M ≃ₘ⟮I, I⟯ M) (y : M) :
    diffeoTension (I := I) g h Φ y =
      -(deTurckVF (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ.symm) h :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) y := by
  rw [tension_eq_push, push_deTurckVF]

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem harmonic_map_flow_has_negative_pushforward_deTurck_velocity
    (g : ℝ → SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric I M) (T : ℝ)
    (Φ : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hHMF : ∀ x : M, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I
        (fun s : ℝ => (Φ s : M → M) x) (Set.Ici (0 : ℝ)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (diffeoTension (I := I) (g t) h (Φ t) ((Φ t : M → M) x)))) :
    ∀ x : M, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I
        (fun s : ℝ => (Φ s : M → M) x) (Set.Ici (0 : ℝ)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (-DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward (Φ t)
            (deTurckVF (I := I) (g t)
              (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric h (Φ t)))
            ((Φ t : M → M) x))) := by
  intro x t ht
  simpa only [tension_eq_push] using hHMF x t ht

omit [SigmaCompactSpace M] in
theorem harmonic_map_flow_has_negative_deTurck_velocity
    (g : ℝ → SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric I M) (T : ℝ)
    (Φ : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hHMF : ∀ x : M, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I
        (fun s : ℝ => (Φ s : M → M) x) (Set.Ici (0 : ℝ)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (diffeoTension (I := I) (g t) h (Φ t) ((Φ t : M → M) x)))) :
    ∀ x : M, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I
        (fun s : ℝ => (Φ s : M → M) x) (Set.Ici (0 : ℝ)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (-(deTurckVF (I := I)
            (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g t) (Φ t).symm) h :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
            ((Φ t : M → M) x))) := by
  intro x t ht
  simpa only [tension_eq] using hHMF x t ht

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
@[simp] theorem tension_refl
    (g h : SmoothRiemannianMetric I M) (x : M) :
    diffeoTension (I := I) g h (Diffeomorph.refl I M ∞) x =
      -(deTurckVF (I := I) g h :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x := by
  simp only [diffeoTension, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_refl,
    DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward_refl]
  exact idTension_eq (I := I) g h x

end DifferentialGeometry.Geometry.Metric.DeTurck

end

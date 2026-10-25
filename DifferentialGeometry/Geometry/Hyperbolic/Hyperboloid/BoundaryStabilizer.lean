import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.BoundaryFixedPoint
import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.BoundaryPlaneFixedPoint
import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.Busemann
import DifferentialGeometry.Geometry.Metric.Isometry.Conjugation
import DifferentialGeometry.Geometry.Hyperbolic.Isometry.TranslationLength
import DifferentialGeometry.Geometry.Hyperbolic.GroupAction.Elementary
import DifferentialGeometry.Geometry.Metric.Isometry.Compactness

noncomputable section

namespace DifferentialGeometry.Hyperboloid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem finite_setOf_exists_dist_apply_le_of_boundary_fixed
    [FiniteDimensional ℝ E]
    (Γ : Subgroup (Hyperboloid E ≃ᵢ Hyperboloid E)) [DiscreteTopology Γ]
    (ξ η : Metric.sphere (0 : E) 1) (hne : ξ ≠ η)
    (hξ : ∀ g : Γ, boundaryHomeomorph (g : Hyperboloid E ≃ᵢ Hyperboloid E) ξ = ξ)
    (hη : ∀ g : Γ, boundaryHomeomorph (g : Hyperboloid E ≃ᵢ Hyperboloid E) η = η)
    (R : ℝ) :
    Set.Finite {g : Γ | ∃ y : Hyperboloid E, dist y ((g : Hyperboloid E ≃ᵢ Hyperboloid E) y) ≤ R} := by
  obtain ⟨x, hx⟩ := exists_forall_dist_eq_abs_log_scale ξ η hne
  have hΓ : IsClosed (Γ : Set (Hyperboloid E ≃ᵢ Hyperboloid E)) :=
    Subgroup.isClosed_of_discreteTopology
  have hfin : Set.Finite {g : Γ | dist ((g : Hyperboloid E ≃ᵢ Hyperboloid E) x) x ≤ R} :=
    (hΓ.isClosedEmbedding_subtypeVal.isCompact_preimage
      (IsometryEquiv.isCompact_setOf_dist_apply_le x R)).finite_of_discrete
  apply hfin.subset
  rintro g ⟨y, hy⟩
  change dist ((g : Hyperboloid E ≃ᵢ Hyperboloid E) x) x ≤ R
  have heq := hx (g : Hyperboloid E ≃ᵢ Hyperboloid E) (hξ g) (hη g)
  have hle := abs_log_lorentzExtension_time_le_dist_of_boundary_fixed
    (g : Hyperboloid E ≃ᵢ Hyperboloid E) ξ (hξ g) y
  rw [dist_comm, heq]
  exact hle.trans hy

theorem exists_common_boundary_fixed_ne_of_discrete_of_lorentzExtension_time_ne_one
    (Γ : Subgroup (Hyperboloid (EuclideanSpace ℝ (Fin 3)) ≃ᵢ
      Hyperboloid (EuclideanSpace ℝ (Fin 3)))) [DiscreteTopology Γ]
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hξ : ∀ g : Γ, boundaryHomeomorph (g : Hyperboloid (EuclideanSpace ℝ (Fin 3)) ≃ᵢ
      Hyperboloid (EuclideanSpace ℝ (Fin 3))) ξ = ξ)
    (f : Γ)
    (ha : (lorentzExtension (f : Hyperboloid (EuclideanSpace ℝ (Fin 3)) ≃ᵢ
      Hyperboloid (EuclideanSpace ℝ (Fin 3))) (1, (ξ : EuclideanSpace ℝ (Fin 3)))).1 ≠ 1) :
    ∃ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, η ≠ ξ ∧
      ∀ g : Γ, boundaryHomeomorph (g : Hyperboloid (EuclideanSpace ℝ (Fin 3)) ≃ᵢ
        Hyperboloid (EuclideanSpace ℝ (Fin 3))) η = η := by
  obtain ⟨η, hη, hfη⟩ := exists_boundary_fixedPoint_ne_of_lorentzExtension_time_ne_one
    f ξ (hξ f) ha
  exact ⟨η, hη, fun g => Geometry.Hyperbolic.boundaryMap_eq_self_of_discrete_of_scale_ne_one
    Γ f g ξ η hη.symm (hξ f) hfη (hξ g) ha⟩

end DifferentialGeometry.Hyperboloid

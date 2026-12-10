module

public import Mathlib.Topology.VectorBundle.Riemannian

public section

noncomputable section

open Bundle
open scoped Topology

variable {B : Type*} [TopologicalSpace B]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {V : B → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [TopologicalSpace (Bundle.TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [IsContinuousRiemannianBundle F V]

theorem DifferentialGeometry.Topology.VectorBundle.Riemannian.continuous_norm_of_continuous_section
    {σ : ∀ x : B, V x}
    (hσ : Continuous (fun x : B => Bundle.TotalSpace.mk' F (E := V) x (σ x))) :
    Continuous (fun x : B => ‖σ x‖) := by
  have h_inner : Continuous (fun x : B => (inner ℝ (σ x) (σ x) : ℝ)) :=
    Continuous.inner_bundle (F := F) (E := V) hσ hσ
  have h_eq : (fun x : B => ‖σ x‖) =
      fun x : B => Real.sqrt (inner ℝ (σ x) (σ x)) := by
    funext x
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [h_eq]
  exact Real.continuous_sqrt.comp h_inner

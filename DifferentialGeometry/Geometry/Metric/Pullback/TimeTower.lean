module

public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.WithinTower
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PartialTensorPullback

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Pullback

open _root_.Bundle Set
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

private local instance timeTensorSourceC1 : IsManifold I 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

omit [CompleteSpace E] [CompleteSpace F] [T2Space M] [T2Space N] in
theorem timeTensorJets_pullbackCross
    (Phi : M ≃ₘ⟮I, J⟯ N) {times : Set ℝ} (htimes : UniqueDiffOn ℝ times)
    (A : ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (B : ℕ → ℝ → Tensor0SField (I := J) (M := N) (n := ∞) 2)
    (hA : ∀ q t, t ∈ times → ∀ x : M,
      HasDerivWithinAt (fun s => A q s x) (A (q + 1) t x) times t)
    (hB : ∀ q t, t ∈ times → ∀ y : N,
      HasDerivWithinAt (fun s => B q s y) (B (q + 1) t y) times t)
    (hzero : ∀ t ∈ times, ∀ x : M, ∀ v : Fin 2 → TangentSpace I x,
      A 0 t x v = B 0 t (Phi x) (fun q => mfderiv I J Phi x (v q)))
    (q : ℕ) {t : ℝ} (ht : t ∈ times) (x : M) (v : Fin 2 → TangentSpace I x) :
    A q t x v = B q t (Phi x) (fun j => mfderiv I J Phi x (v j)) := by
  let w : Fin 2 → TangentSpace J (Phi x) := fun j => mfderiv I J Phi x (v j)
  let f : ℕ → ℝ → ℝ := fun q s => A q s x v
  let g : ℕ → ℝ → ℝ := fun q s => B q s (Phi x) w
  have hf (a : ℕ) (s : ℝ) (hs : s ∈ times) :
      HasDerivWithinAt (f a) (f (a + 1) s) times s :=
    (tensor0SEvalCLM (I := I) (x := x) v).hasFDerivAt.comp_hasDerivWithinAt s (hA a s hs x)
  have hg (a : ℕ) (s : ℝ) (hs : s ∈ times) :
      HasDerivWithinAt (g a) (g (a + 1) s) times s :=
    (tensor0SEvalCLM (I := J) (x := Phi x) w).hasFDerivAt.comp_hasDerivWithinAt s
      (hB a s hs (Phi x))
  exact (DifferentialGeometry.Analysis.derivWithin_tower_eq f g
    (fun q t ht => ((hf q t ht).derivWithin (htimes t ht)).symm)
    (fun q t ht => ((hg q t ht).derivWithin (htimes t ht)).symm)
    (fun s hs => hzero s hs x v) q) ht

end DifferentialGeometry.Geometry.Metric.Pullback

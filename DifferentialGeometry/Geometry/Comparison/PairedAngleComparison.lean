module

public import DifferentialGeometry.Geometry.Comparison.ModelAngle

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X ι κ : Type*} [MetricSpace X]

structure PairedAngleComparison (δ : ℝ) (V : Set X) (a b : ι → X) : Prop where
  opposite : ∀ z ∈ V, ∀ i, Real.pi - δ <
    comparisonAngleNegCurvature 1 (dist z (a i)) (dist z (b i)) (dist (a i) (b i))
  cross : ∀ z ∈ V, ∀ i j, i ≠ j → ∀ u ∈ ({a i, b i} : Set X),
    ∀ v ∈ ({a j, b j} : Set X), Real.pi / 2 - δ <
      comparisonAngleNegCurvature 1 (dist z u) (dist z v) (dist u v)

theorem PairedAngleComparison.mono {δ : ℝ} {V W : Set X} {a b : ι → X}
    (h : PairedAngleComparison δ V a b) (hWV : W ⊆ V) : PairedAngleComparison δ W a b :=
  ⟨fun z hz => h.opposite z (hWV hz), fun z hz => h.cross z (hWV hz)⟩

theorem PairedAngleComparison.weaken {δ ε : ℝ} {V : Set X} {a b : ι → X}
    (h : PairedAngleComparison δ V a b) (hδε : δ ≤ ε) : PairedAngleComparison ε V a b := by
  constructor
  · intro z hz i
    exact lt_of_le_of_lt (by linarith) (h.opposite z hz i)
  · intro z hz i j hij u hu v hv
    exact lt_of_le_of_lt (by linarith) (h.cross z hz i j hij u hu v hv)

theorem PairedAngleComparison.swap {δ : ℝ} {V : Set X} {a b : ι → X}
    (h : PairedAngleComparison δ V a b) : PairedAngleComparison δ V b a := by
  constructor
  · intro z hz i
    rw [comparisonAngleNegCurvature_comm, dist_comm (b i) (a i)]
    exact h.opposite z hz i
  · intro z hz i j hij u hu v hv
    exact h.cross z hz i j hij u (by simpa only [Set.pair_comm (b i) (a i)] using hu)
      v (by simpa only [Set.pair_comm (b j) (a j)] using hv)

theorem PairedAngleComparison.reindex {δ : ℝ} {V : Set X} {a b : ι → X}
    (h : PairedAngleComparison δ V a b) (e : κ ≃ ι) :
    PairedAngleComparison δ V (a ∘ e) (b ∘ e) := by
  constructor
  · intro z hz i
    exact h.opposite z hz (e i)
  · intro z hz i j hij u hu v hv
    exact h.cross z hz (e i) (e j) (fun hh => hij (e.injective hh)) u hu v hv

end DifferentialGeometry.Geometry.Comparison.Toponogov

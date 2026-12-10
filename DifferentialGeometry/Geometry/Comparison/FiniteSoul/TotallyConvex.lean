module

public import Mathlib.Analysis.Convex.Function
public import DifferentialGeometry.Geometry.Geodesic.Flow.FiniteMetric
public import DifferentialGeometry.Geometry.Geodesic.Convex
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.TotallySplit

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def IsTotallyConvexFinite {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (C : Set M) : Prop :=
  ∀ (p : TangentBundle I M) (ℓ : ℝ), 0 ≤ ℓ → p.proj ∈ C → (g.geodesicFlow p ℓ).proj ∈ C →
    ∀ t ∈ Icc 0 ℓ, (g.geodesicFlow p t).proj ∈ C

variable {n : ℕ∞ω} {g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)}

theorem isTotallyConvexFinite_univ
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) :
    IsTotallyConvexFinite g (univ : Set M) :=
  fun _ _ _ _ _ _ _ => mem_univ _

theorem isTotallyConvexFinite_empty
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) :
    IsTotallyConvexFinite g (∅ : Set M) :=
  fun _ _ _ h _ _ _ => h.elim

theorem IsTotallyConvexFinite.inter {C D : Set M} (hC : IsTotallyConvexFinite g C)
    (hD : IsTotallyConvexFinite g D) : IsTotallyConvexFinite g (C ∩ D) :=
  fun p ℓ hℓ h0 h1 t ht => ⟨hC p ℓ hℓ h0.1 h1.1 t ht, hD p ℓ hℓ h0.2 h1.2 t ht⟩

theorem isTotallyConvexFinite_iInter {ι : Sort*} {C : ι → Set M}
    (h : ∀ i, IsTotallyConvexFinite g (C i)) : IsTotallyConvexFinite g (⋂ i, C i) := by
  intro p ℓ hℓ h0 h1 t ht
  rw [mem_iInter] at h0 h1 ⊢
  exact fun i => h i p ℓ hℓ (h0 i) (h1 i) t ht

theorem isTotallyConvexFinite_sInter {S : Set (Set M)}
    (h : ∀ C ∈ S, IsTotallyConvexFinite g C) : IsTotallyConvexFinite g (⋂₀ S) := by
  intro p ℓ hℓ h0 h1 t ht
  rw [mem_sInter] at h0 h1 ⊢
  exact fun C hC => h C hC p ℓ hℓ (h0 C hC) (h1 C hC) t ht

section Sublevel

variable [I.Boundaryless] {r : ℕ∞}
  {g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _)}

theorem isTotallyConvexFinite_sublevel (hr : 1 ≤ r) {f : M → ℝ}
    (hf : ∀ (p : TangentBundle I M) (ℓ : ℝ), 0 ≤ ℓ →
      ConvexOn ℝ (Icc 0 ℓ) (fun t => f (g.geodesicFlow p t).proj)) (a : ℝ) :
    IsTotallyConvexFinite g {x : M | f x ≤ a} := by
  intro p ℓ hℓ h0 h1 t ht
  have h0' : f (g.geodesicFlow p 0).proj ≤ a := by rw [g.geodesicFlow_zero hr]; exact h0
  exact ((hf p ℓ hℓ).le_max_of_mem_Icc (left_mem_Icc.2 hℓ) (right_mem_Icc.2 hℓ) ht).trans
    (max_le h0' h1)

theorem isTotallyConvexFinite_strict_sublevel (hr : 1 ≤ r) {f : M → ℝ}
    (hf : ∀ (p : TangentBundle I M) (ℓ : ℝ), 0 ≤ ℓ →
      ConvexOn ℝ (Icc 0 ℓ) (fun t => f (g.geodesicFlow p t).proj)) (a : ℝ) :
    IsTotallyConvexFinite g {x : M | f x < a} := by
  intro p ℓ hℓ h0 h1 t ht
  have h0' : f (g.geodesicFlow p 0).proj < a := by rw [g.geodesicFlow_zero hr]; exact h0
  exact ((hf p ℓ hℓ).le_max_of_mem_Icc (left_mem_Icc.2 hℓ) (right_mem_Icc.2 hℓ) ht).trans_lt
    (max_lt h0' h1)

end Sublevel

section Segments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

omit [NeZero (Module.finrank ℝ E)] in
theorem IsTotallyConvexFinite.expMap_mem
    {g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _)}
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {C : Set M} (hC : IsTotallyConvexFinite g C) {x : M} {u : E} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hx : x ∈ C) (hy : g.expMap (⟨x, ℓ • u⟩ : TangentBundle I M) ∈ C) :
    ∀ s ∈ Icc 0 ℓ, g.expMap (⟨x, s • u⟩ : TangentBundle I M) ∈ C :=
  fun s hs => DifferentialGeometry.Geometry.IsTotallyConvex.expMap_mem
    (I := I) hr hnorm hC hℓ hx hy s hs

theorem IsTotallyConvexFinite.exists_unit_segment_mem
    {g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _)}
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {C : Set M} (hC : IsTotallyConvexFinite g C) {x y : M} (hx : x ∈ C) (hy : y ∈ C) :
    ∃ u : E, g.inner x u u = 1 ∧
      (∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y),
        dist (g.expMap (⟨x, s • u⟩ : TangentBundle I M))
          (g.expMap (⟨x, t • u⟩ : TangentBundle I M)) = |s - t|) ∧
      g.expMap (⟨x, dist x y • u⟩ : TangentBundle I M) = y ∧
      ∀ s ∈ Icc 0 (dist x y), g.expMap (⟨x, s • u⟩ : TangentBundle I M) ∈ C :=
  DifferentialGeometry.Geometry.IsTotallyConvex.exists_unit_segment_mem
    (I := I) hr hnorm hC hx hy

end Segments

end DifferentialGeometry.Geometry.Comparison.FiniteSoul

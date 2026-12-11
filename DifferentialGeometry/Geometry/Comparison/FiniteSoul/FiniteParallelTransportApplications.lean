module

public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.FiniteParallelTransport
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.FiniteParallelSlice

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] {r : ℕ∞}

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

theorem exists_parallel_unit_normal_geodesicFlow
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 1 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (p : TangentBundle I M) (w : E) (hw : g.inner p.proj w w = 1)
    (hwp : g.inner p.proj w p.snd = 0) :
    ∃ ξ : ℝ → E, ξ 0 = w ∧
      IsParallelAlongFinite g (fun t => (g.geodesicFlow p t).proj) ξ univ ∧
      Continuous (fun t => (⟨(g.geodesicFlow p t).proj, ξ t⟩ : TangentBundle I M)) ∧
      ∀ t, g.inner (g.geodesicFlow p t).proj (ξ t) (ξ t) = 1 ∧
        g.inner (g.geodesicFlow p t).proj (ξ t) (g.geodesicFlow p t).snd = 0 := by
  obtain ⟨P, hP0, hPpar, hPc, hPiso, hPvel, -⟩ := exists_parallelTransport_geodesicFlow g hr hnorm p
  refine ⟨fun t => P t w, congrArg (fun L : E →L[ℝ] E => L w) hP0, hPpar w, hPc w, fun t => ⟨?_, ?_⟩⟩
  · rw [hPiso t w w, hw]
  · rw [← hPvel t, hPiso t w p.snd, hwp]

theorem inner_geodesicFlow_snd_eq
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 1 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (p : TangentBundle I M) (t : ℝ) :
    g.inner (g.geodesicFlow p t).proj (g.geodesicFlow p t).snd (g.geodesicFlow p t).snd =
      g.inner p.proj p.snd p.snd := by
  obtain ⟨P, -, -, -, hPiso, hPvel, -⟩ := exists_parallelTransport_geodesicFlow g hr hnorm p
  rw [← hPvel t, hPiso t p.snd p.snd]

end DifferentialGeometry.Geometry.Comparison.FiniteSoul

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] {r : ℕ∞}

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

theorem exists_parallel_mem_sliceTangent
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {k : ℕ∞} (hk : 3 ≤ k) {d : ℕ} {Z : Set M} (hZ : IsEmbeddedSliceOfOrder I (k : ℕ∞ω) d Z)
    (htg : IsTotallyGeodesicFinite g Z) (p : TangentBundle I M) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hγ : ∀ t ∈ Icc a b, (g.geodesicFlow p t).proj ∈ Z) {w : E}
    (hw : w ∈ sliceTangent I Z p.proj) :
    ∃ ξ : ℝ → E, ξ 0 = w ∧
      IsParallelAlongFinite g (fun t => (g.geodesicFlow p t).proj) ξ univ ∧
      Continuous (fun t => (⟨(g.geodesicFlow p t).proj, ξ t⟩ : TangentBundle I M)) ∧
      ∀ t ∈ Icc a b, ξ t ∈ sliceTangent I Z (g.geodesicFlow p t).proj := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  obtain ⟨P, hP0, hPpar, hPc, -, -, -⟩ := exists_parallelTransport_geodesicFlow g hr1 hnorm p
  have hξ0 : P 0 w = w := congrArg (fun L : E →L[ℝ] E => L w) hP0
  have hD : g.geodesicFlowDomain = univ :=
    Bundle.ContMDiffRiemannianMetric.geodesicFlowDomain_eq_univ_of_one_le g hr1 hnorm
  have hdom : ∀ t : ℝ, (p, t) ∈ g.geodesicFlowDomain := fun t => by rw [hD]; exact mem_univ _
  have hIcc : IsParallelAlongFinite g (fun t => (g.geodesicFlow p t).proj) (fun t => P t w)
      (Icc a b) := by
    rcases lt_or_ge a b with hab | hab
    · refine (isParallelAlongFinite_geodesicFlow_iff hr1 (fun t _ => hdom t)
        (fun t ht => uniqueDiffOn_Icc hab t ht)).2 fun t _ q hq => ?_
      exact ((isParallelAlongFinite_geodesicFlow_iff hr1 (fun t _ => hdom t)
        (fun t _ => uniqueDiffWithinAt_univ)).1 (hPpar w) t (mem_univ t) q hq).mono
          (subset_univ _)
    · have hab' : a = b := le_antisymm (ha.trans hb) hab
      rw [hab']
      exact isParallelAlongFinite_Icc_self g _ _ b
  refine ⟨fun t => P t w, hξ0, hPpar w, hPc w, ?_⟩
  exact isParallel_mem_sliceTangent_of_totallyGeodesic g hr hnorm hk hZ htg p ha hb hγ
    (fun t => P t w) (hPc w).continuousOn hIcc (by rw [hξ0]; exact hw)

end DifferentialGeometry.Geometry.Comparison.FiniteSoul
end
end

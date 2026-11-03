module

public import Batteries.Tactic.Alias
public import Mathlib.Topology.Connected.Basic
public import DifferentialGeometry.Geometry.Geodesic.Ray
public import DifferentialGeometry.Geometry.Exponential.FiniteMetric.HopfRinow

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.HopfRinow

namespace DifferentialGeometry.Geometry

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def isTotallyConvex (g : SmoothRiemannianMetric I M) (A : Set M) : Prop :=
  ∀ (γ : ℝ → M) (a b : ℝ), a ≤ b →
    IsGeodesicOn (I := I) g γ (Ioo a b) → ContinuousOn γ (Icc a b) →
    γ a ∈ A → γ b ∈ A → MapsTo γ (Icc a b) A

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem isTotallyConvex.isPreconnected
    {g : SmoothRiemannianMetric I M} (hcomplete : RiemannianMetricComplete (I := I) g)
    {A : Set M} (hA : isTotallyConvex g A) : IsPreconnected A := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := (∞ : ℕ∞ω))
    (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hcomplete.complete
  let : MetricSpace M := riemMetricSpace (I := I) (M := M)
  have hEnorm : IsMetricNorm (I := I) (M := M) g :=
    fun x v ↦ tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  apply isPreconnected_of_forall_pair
  intro p hp q hq
  by_cases hpq : p = q
  · subst q
    exact ⟨{p}, singleton_subset_iff.mpr hp, mem_singleton p, mem_singleton p,
      isPreconnected_singleton⟩
  obtain ⟨γ, _hisom, hzero, hend, hgeo, _hunit⟩ :=
    exists_unitSpeed_minimizing_riemannian_geodesic g hEnorm p q hpq
  have hcont : Continuous γ :=
    (show ContMDiff 𝓘(ℝ, ℝ) I ∞ γ from fun t ↦ contMDiffAt_of_isGeodesicAt (hgeo t)).continuous
  have hmaps := hA γ 0 (dist p q) dist_nonneg
    (fun t _ht ↦ (hgeo t).hasGeodesicEquationAt) hcont.continuousOn
    (by rw [hzero]; exact hp) (by rw [hend]; exact hq)
  exact ⟨γ '' Icc 0 (dist p q), hmaps.image_subset,
    ⟨0, ⟨le_rfl, dist_nonneg⟩, hzero⟩,
    ⟨dist p q, ⟨dist_nonneg, le_rfl⟩, hend⟩,
    isPreconnected_Icc.image γ hcont.continuousOn⟩

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry

@[reducible] alias IsTotallyConvex := DifferentialGeometry.Geometry.isTotallyConvex
end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.IsTotallyConvex

alias isPreconnected := DifferentialGeometry.Geometry.isTotallyConvex.isPreconnected

end DifferentialGeometry.Geometry.IsTotallyConvex

namespace DifferentialGeometry.Geometry.IsTotallyConvex

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

variable {r : ℕ∞}
  {g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _)}

omit [NeZero (Module.finrank ℝ E)] in
theorem expMap_mem
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {C : Set M}
    (hC : ∀ (p : TangentBundle I M) (ℓ : ℝ), 0 ≤ ℓ → p.proj ∈ C →
      (g.geodesicFlow p ℓ).proj ∈ C →
      ∀ t ∈ Icc 0 ℓ, (g.geodesicFlow p t).proj ∈ C)
    {x : M} {u : E} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hx : x ∈ C)
    (hy : g.expMap (⟨x, ℓ • u⟩ : TangentBundle I M) ∈ C)
    (s : ℝ) (hs : s ∈ Icc 0 ℓ) :
    g.expMap (⟨x, s • u⟩ : TangentBundle I M) ∈ C := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hD : g.geodesicFlowDomain = univ :=
    g.geodesicFlowDomain_eq_univ hr hnorm
  have hflow : ∀ τ : ℝ, g.expMap (⟨x, τ • u⟩ : TangentBundle I M) =
      (g.geodesicFlow (⟨x, u⟩ : TangentBundle I M) τ).proj := fun τ =>
    g.expMap_smul_eq_proj_geodesicFlow hr1 x u τ (by rw [hD]; exact mem_univ _)
  rw [hflow]
  exact hC ⟨x, u⟩ ℓ hℓ hx (by rw [← hflow]; exact hy) s hs

theorem exists_unit_segment_mem
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {C : Set M}
    (hC : ∀ (p : TangentBundle I M) (ℓ : ℝ), 0 ≤ ℓ → p.proj ∈ C →
      (g.geodesicFlow p ℓ).proj ∈ C →
      ∀ t ∈ Icc 0 ℓ, (g.geodesicFlow p t).proj ∈ C)
    {x y : M} (hx : x ∈ C) (hy : y ∈ C) :
    ∃ u : E, g.inner x u u = 1 ∧
      (∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y),
        dist (g.expMap (⟨x, s • u⟩ : TangentBundle I M))
          (g.expMap (⟨x, t • u⟩ : TangentBundle I M)) = |s - t|) ∧
      g.expMap (⟨x, dist x y • u⟩ : TangentBundle I M) = y ∧
      ∀ s ∈ Icc 0 (dist x y), g.expMap (⟨x, s • u⟩ : TangentBundle I M) ∈ C := by
  obtain ⟨u, hu, hseg, hend⟩ :=
    Bundle.ContMDiffRiemannianMetric.exists_unit_segment_expMap g hr hnorm x y
  refine ⟨u, hu, hseg, hend, ?_⟩
  intro s hs
  exact expMap_mem (I := I) hr hnorm hC dist_nonneg hx (by rw [hend]; exact hy) s hs

end DifferentialGeometry.Geometry.IsTotallyConvex

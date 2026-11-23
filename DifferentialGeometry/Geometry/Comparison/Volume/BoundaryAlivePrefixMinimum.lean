module

public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryInteriorMinimum
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryPositiveRayDistance
public import DifferentialGeometry.Topology.MetricSpace.GeodesicAdditivity
public import Mathlib.Analysis.Normed.Module.Normalize
public import DifferentialGeometry.Geometry.Geodesic.Flow.FiniteMetric
public import DifferentialGeometry.Analysis.ODE.Flow.ExitTime
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryRayDomain

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry.Geometry.Riemannian.Variation
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [manifoldTopology : TopologicalSpace M] [manifoldCharts : ChartedSpace H M]
  [manifoldSmooth : IsManifold I ∞ M] [manifoldT2 : T2Space M]

theorem boundaryInterior_alive_prefix_minimum (g : SmoothRiemannianMetric I M) (p : M) :
    let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
    let _ := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
    let _ := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
    let k := boundaryInteriorAtlasMetric g
    ∀ (γ : ℝ → U) (T : ℝ), 0 < T →
      ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 γ (Ioc 0 T) →
      (∀ t ∈ Ioo 0 T, k.inner (γ t)
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t (1 : ℝ))
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t (1 : ℝ)) = 1) →
      Tendsto (fun t : ℝ => (γ t : M)) (𝓝[>] (0 : ℝ)) (𝓝 p) →
      DifferentialGeometry.riemannianEDistOf g p (γ T : M) = ENNReal.ofReal T →
      (∀ t ∈ Ioc 0 T, DifferentialGeometry.riemannianEDistOf g p (γ t : M) =
        ENNReal.ofReal t) ∧
      (∀ s ∈ Ioc 0 T, ∀ t ∈ Ioc 0 T, s ≤ t →
        DifferentialGeometry.riemannianEDistOf g (γ s : M) (γ t : M) =
          ENNReal.ofReal (t - s)) ∧
      ∀ s ∈ Ioc 0 T, ∀ t ∈ Ioc 0 T, s ≤ t →
        ∀ η : ℝ → U, ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 η (Icc s t) →
          η s = γ s → η t = γ t → arcLength k γ s t ≤ arcLength k η s t := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) (M := M)
  let k := boundaryInteriorAtlasMetric g
  dsimp only
  intro γ T hT hγ hunit hpole hminimum
  obtain ⟨hupperPair, hupperPole⟩ :=
    boundaryInterior_positive_ray_distance g p γ T hγ hunit hpole
  obtain ⟨hprefix, hpair⟩ :=
    DifferentialGeometry.Topology.edist_eq_of_eq_edist_of_le_triangle_of_triangle
      (fun x y : M => DifferentialGeometry.riemannianEDistOf g x y)
      (fun x y z => DifferentialGeometry.riemannianEDistOf_triangle g x y z)
      p (fun t => (γ t : M)) hT hupperPole hupperPair hminimum
  refine ⟨?_, ?_, ?_⟩
  · exact hprefix
  · exact hpair
  · intro s hs t ht hst
    exact boundaryInterior_curve_minimizing g γ s t hst (fun r hr => hunit r
      ⟨lt_of_lt_of_le hs.1 hr.1.le, lt_of_lt_of_le hr.2 ht.2⟩)
      (hpair s hs t ht hst)

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set DifferentialGeometry.Analysis.ODE
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [ambientNorm : NormedAddCommGroup E]
  [ambientSpace : NormedSpace ℝ E] [ambientFinite : FiniteDimensional ℝ E]
  {H : Type*} [modelTopology : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [modelBoundaryless : I.Boundaryless]
  {N : Type*} [interiorTopology : TopologicalSpace N] [interiorCharts : ChartedSpace H N]
  [interiorSmooth : IsManifold I ∞ N]

def boundaryFlowExitDomain (g : SmoothRiemannianMetric I N) (seed : TangentBundle I N)
    (a : ℝ) : Set ℝ :=
  maximalFlowExitDomain g.geodesicSpray seed a

noncomputable def boundaryFlowExitTime (g : SmoothRiemannianMetric I N)
    (seed : TangentBundle I N) (a : ℝ) : ℝ≥0∞ :=
  maximalFlowExitTime g.geodesicSpray seed a

theorem boundaryFlowExitDomain_down (g : SmoothRiemannianMetric I N)
    (seed : TangentBundle I N) (a : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (ht : t ∈ boundaryFlowExitDomain g seed a) : s ∈ boundaryFlowExitDomain g seed a := by
  exact maximalFlowExitDomain_down g.geodesicSpray seed a
    (g.mem_geodesicFlowDomain_zero (r := ⊤) le_top seed) hs hst ht

variable [interiorT2 : T2Space N]

theorem boundaryFlowExitDomain_isOpen (g : SmoothRiemannianMetric I N)
    (seed : TangentBundle I N) (a : ℝ) : IsOpen (boundaryFlowExitDomain g seed a) := by
  change IsOpen (Ioi (0 : ℝ) ∩ (Iio a ∪
    (fun t : ℝ => (seed, t - a)) ⁻¹' g.geodesicFlowDomain))
  exact isOpen_Ioi.inter (isOpen_Iio.union
    ((g.isOpen_geodesicFlowDomain (r := ⊤) le_top).preimage
      (continuous_const.prodMk (continuous_id.sub continuous_const))))

theorem boundaryFlowExitTime_mem_iff {g : SmoothRiemannianMetric I N}
    {seed : TangentBundle I N} {a : ℝ} {t : ℝ} (ht : 0 < t) :
    t ∈ boundaryFlowExitDomain g seed a ↔ ENNReal.ofReal t < boundaryFlowExitTime g seed a := by
  constructor
  · intro htD
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      ((boundaryFlowExitDomain_isOpen g seed a).mem_nhds htD)
    have hr : t + δ / 2 ∈ boundaryFlowExitDomain g seed a := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, show t + δ / 2 - t = δ / 2 by ring,
        abs_of_pos (by positivity : 0 < δ / 2)]
      linarith
    have hlt : ENNReal.ofReal t < ENNReal.ofReal (t + δ / 2) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < t + δ / 2)).mpr (by linarith)
    exact hlt.trans_le (le_sSup ⟨t + δ / 2, hr, rfl⟩)
  · intro hlt
    simpa only [boundaryFlowExitDomain, boundaryFlowExitTime] using
      (maximalFlowExitTime_mem_iff (v := g.geodesicSpray) (x := seed) (a := a)
        (g.mem_geodesicFlowDomain_zero (r := ⊤) le_top seed) ht).mpr hlt

theorem boundaryFlowExitTime_pos (g : SmoothRiemannianMetric I N)
    (seed : TangentBundle I N) {a : ℝ} (ha : 0 < a) : 0 < boundaryFlowExitTime g seed a := by
  have hhalf : 0 < a / 2 := by positivity
  have hmem : a / 2 ∈ boundaryFlowExitDomain g seed a := ⟨hhalf, Or.inl (by linarith)⟩
  exact ((ENNReal.ofReal_pos.mpr hhalf).trans
    ((boundaryFlowExitTime_mem_iff (g := g) (seed := seed) (a := a) hhalf).mp hmem))

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
end
end

section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : WithTop ℕ∞) M]

def boundaryRayStopTime (g : SmoothRiemannianMetric I M) (p : M) (γ : ℝ → M) :
    ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' boundaryRayDomain g p γ)

theorem boundaryRayDomain_mem_iff_stopTime_lt
    {g : SmoothRiemannianMetric I M} {p : M} {γ : ℝ → M}
    {t : ℝ} (ht : 0 < t) :
    t ∈ boundaryRayDomain g p γ ↔
      ENNReal.ofReal t < boundaryRayStopTime g p γ := by
  constructor
  · intro htDomain
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      ((boundaryRayDomain_isOpen g p γ).mem_nhds htDomain)
    have hs : t + δ / 2 ∈ boundaryRayDomain g p γ := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, show t + δ / 2 - t = δ / 2 by ring,
        abs_of_pos (by positivity)]
      linarith
    have hlt : ENNReal.ofReal t < ENNReal.ofReal (t + δ / 2) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < t + δ / 2)).mpr
        (by linarith)
    exact hlt.trans_le (le_sSup ⟨t + δ / 2, hs, rfl⟩)
  · intro hlt
    obtain ⟨r, hr, htr⟩ := lt_sSup_iff.mp hlt
    obtain ⟨s, hsDomain, hsr⟩ := hr
    rw [← hsr] at htr
    have hts' : t < s :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mp htr
    exact boundaryRayDomain_down g p γ ht hts'.le hsDomain

theorem boundaryRayStopTime_pos
    (g : SmoothRiemannianMetric I M) (p : M) (γ : ℝ → M)
    {t : ℝ} (ht : 0 < t) (hDomain : t ∈ boundaryRayDomain g p γ) :
    0 < boundaryRayStopTime g p γ := by
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr ht)
    ((boundaryRayDomain_mem_iff_stopTime_lt ht).1 hDomain).le

theorem boundaryRayStopTime_not_alive
    (g : SmoothRiemannianMetric I M) (p : M) (γ : ℝ → M)
    {t : ℝ} (ht : 0 < t)
    (hstop : boundaryRayStopTime g p γ ≤ ENNReal.ofReal t) :
    t ∉ boundaryRayDomain g p γ := by
  intro hDomain
  have hlt := (boundaryRayDomain_mem_iff_stopTime_lt ht).1 hDomain
  exact (not_lt_of_ge hstop) hlt

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

end
end

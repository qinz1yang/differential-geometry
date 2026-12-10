module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.ProductLiftInvariants
public import DifferentialGeometry.Geometry.Flow.CurveShortening.ProductSolutionCorrespondence
public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.PeriodicMaximum
public import DifferentialGeometry.Geometry.Flow.CurveShortening.ProductSliceRegularity
public import DifferentialGeometry.Geometry.Flow.CurveShortening.ProductEvolution
public import DifferentialGeometry.Geometry.Flow.CurveShortening.ProductScalarRegularity
public import DifferentialGeometry.Geometry.Flow.CurveShortening.RampAngleEvolution
public import DifferentialGeometry.Geometry.Flow.CurveShortening.RampAnglePotential
public import DifferentialGeometry.Geometry.Flow.CurveShortening.RampContinuation
public import DifferentialGeometry.Geometry.Flow.CurveShortening.TerminalSolutionExtension

public section

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
private theorem continuous_height_slice (c : ProductCurve M) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) {t : ℝ} (ht : t ∈ J) :
    Continuous (fun x => c.y x t) :=
  (contDiffOn_univ.mp (hc.2.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun x _ => ⟨mem_univ x, ht⟩))).continuous

theorem angle_eq_of_map_eq (c d : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda t : ℝ)
    (hc : c.SmoothOn (I := I) {t}) (hd : d.SmoothOn (I := I) {t})
    (hmap : ∀ z, c.map z t = d.map z t) (x : ℝ) :
    c.angle g lambda x t = d.angle g lambda x t := by
  have hy (y : ℝ) : deriv (fun z => c.y z t) y = deriv (fun z => d.y z t) y :=
    c.deriv_y_eq_of_snd_map_eq d (fun z => congrArg Prod.snd (hmap z)) y
      (continuous_height_slice c hc (mem_singleton t)).continuousAt
      (continuous_height_slice d hd (mem_singleton t)).continuousAt
  have hM : (fun y : ℝ => (c.map (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) t).1) =
      fun y : ℝ => (d.map (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) t).1 := by
    funext y
    exact congrArg Prod.fst (hmap (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))
  have hxM := congrArg Prod.fst (hmap (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))
  have hs : c.speed g lambda x t = d.speed g lambda x t := by
    simp only [speed, inner, X, projection, CurveMap.lift, CurveMap.X]
    rw [hM, hxM, hy x]
    rfl
  rw [c.angle_eq, d.angle_eq, hs, hy x]

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
  [I.Boundaryless] in
theorem smoothOn_singleton (c : ProductCurve M) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) {t : ℝ} (ht : t ∈ J) :
    c.SmoothOn (I := I) {t} :=
  ⟨hc.1.mono (Set.prod_mono Subset.rfl (singleton_subset_iff.mpr ht)),
    hc.2.mono (Set.prod_mono Subset.rfl (singleton_subset_iff.mpr ht))⟩

end DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve

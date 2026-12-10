module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.BackgroundBounds
public import DifferentialGeometry.Geometry.Flow.CurveShortening.ProductGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.ProductBackground

public section

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]

theorem exists_quotientProduct_ricciBackground_on_regular [I.Boundaryless]
    (A : DifferentialGeometry.Geometry.Flow.CurveShortening.QuotientProductAtlas I M) {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}
    (B : RicciBackground (I := I) (M := M) D a b) :
    ∃ D' : Analysis.TimeInterval.RealTimeInterval, D'.carrier = D.regular ∧ D'.regular = D.regular ∧
      ∀ lambda : ℝ, ∀ hlambda : 0 < lambda,
        letI := A.charts
        letI := A.smoothManifold
        ∃ Bhat : RicciBackground (I := I.prod 𝓘(ℝ, ℝ)) (M := M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) D' a b,
          Bhat.family = DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductFamily A B.family lambda hlambda ∧
          Bhat.B₀ = B.B₀ ∧ Bhat.B₁ = B.B₁ ∧ Bhat.B₂ = B.B₂ ∧ Bhat.C = B.C := by
  let D' : Analysis.TimeInterval.RealTimeInterval := {
    carrier := D.regular
    regular := D.regular
    initial := a
    initial_mem := B.regular ⟨le_rfl, B.lt.le⟩
    regular_subset := Subset.rfl
    regular_isOpen := D.regular_isOpen
    regular_mem_nhds := fun ht => D.regular_isOpen.mem_nhds ht }
  let S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M) := B.family
  have hD : UniqueDiffOn ℝ D'.carrier := D.regular_isOpen.uniqueDiffOn
  have hgj : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (B.family.metric p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (D'.carrier ×ˢ univ) := fun p hp =>
    (B.smooth.metricCLMSmoothAt (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt
  have hS : DifferentialGeometry.RicciFlow.IsSolutionOn S D' := by
    apply isSolutionOn_of_joint_metric D' hD B.family.metric hgj
    intro t ht x v w
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, metricRicciAt_apply_eq_ricciTensor,
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using
      (metricDerivAt (show DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M) from B.family)
        B.equation ⟨t, ht⟩ x v w).hasDerivWithinAt (s := D'.carrier)
  refine ⟨D', rfl, rfl, ?_⟩
  intro lambda hlambda
  let _ := A.charts
  let _ := A.smoothManifold
  have hd := DifferentialGeometry.RicciFlow.isSolutionOn_quotientProduct
    (I := I) (M := M) (N := M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) S hS
    (DifferentialGeometry.Geometry.Flow.CurveShortening.productCoverProjection (M := M)) (DifferentialGeometry.Geometry.Flow.CurveShortening.isLocalDiffeomorph_productCoverProjection A)
    (DifferentialGeometry.Geometry.Flow.CurveShortening.surjective_productCoverProjection (M := M)) lambda hlambda hD (fun _ h => h)
    (fun t => DifferentialGeometry.Geometry.Flow.CurveShortening.metricFiberCompatible_coverProductMetric A (B.family.metric t) lambda hlambda)
  let Bhat : RicciBackground (I := I.prod 𝓘(ℝ, ℝ)) (M := M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) D' a b := {
    family := DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductFamily A B.family lambda hlambda
    smooth := hd.smoothMetric
    lt := B.lt
    regular := B.regular
    equation := by
      simpa only [S, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric, DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductFamily, DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductMetric,
        DifferentialGeometry.Geometry.Flow.CurveShortening.coverProductMetric] using hd
    B₀ := B.B₀
    B₁ := B.B₁
    B₂ := B.B₂
    B₀_nonneg := B.B₀_nonneg
    B₁_nonneg := B.B₁_nonneg
    B₂_nonneg := B.B₂_nonneg
    ricci_bound := by
      intro t ht q
      have hn := (DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProduct_iterCov_normSq A (B.family.metric t) lambda hlambda 0 q).2
      simpa only [iterCov, Nat.rec_zero, Nat.add_zero, metricRicci_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt,
        DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductFamily] using hn.trans_le (B.ricci_bound t ht q.1)
    riemann_bound := by
      intro t ht q
      have hn := (DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProduct_iterCov_normSq A (B.family.metric t) lambda hlambda 0 q).1
      simpa only [iterCov, Nat.rec_zero, Nat.add_zero, metricRm04_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04At,
        DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductFamily] using hn.trans_le (B.riemann_bound t ht q.1)
    nablaRicci_bound := by
      intro t ht q
      have hn := (DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProduct_iterCov_normSq A (B.family.metric t) lambda hlambda 1 q).2
      have he := hn.trans_le (B.nablaRicci_bound t ht q.1)
      change normSq0S (DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductMetric A (B.family.metric t) lambda hlambda) q 3
        (covStep (DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductMetric A (B.family.metric t) lambda hlambda) 2
          (metricRicci (DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductMetric A (B.family.metric t) lambda hlambda)) q) ≤ B.B₂ ^ 2 at he
      simpa only [covStep_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci,
        DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductFamily] using he }
  exact ⟨Bhat, rfl, rfl, rfl, rfl, rfl⟩

theorem RicciBackground.exists_uniform_product_curvature_derivative_bounds
    [I.Boundaryless] [CompactSpace M] {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}
    (A : DifferentialGeometry.Geometry.Flow.CurveShortening.QuotientProductAtlas I M) (B : RicciBackground (I := I) (M := M) D a b) :
    ∃ C : ℝ, B.C ≤ C ∧
      (∀ t ∈ Icc a b, ∀ p : M, normSq0S (B.family.metric t) p 5
        (DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.totalNabla0SFun 4 (B.family.connection t) (B.family.rm04 t) p) ≤ C ^ 2) ∧
      (∀ t ∈ Icc a b, ∀ p : M, normSq0S (B.family.metric t) p 4
        (DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.totalNabla0SFun 3 (B.family.connection t)
          (covStep (B.family.metric t) 2 (B.family.ricci t)) p) ≤ C ^ 2) ∧
      (∀ lambda : ℝ, ∀ hlambda : 0 < lambda,
        letI := A.charts
        letI := A.smoothManifold
        let G := DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductFamily A B.family lambda hlambda
        ∀ t ∈ Icc a b, ∀ q : M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle,
          normSq0S (G.metric t) q 5 (DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.totalNabla0SFun 4 (G.connection t) (G.rm04 t) q) ≤ C ^ 2 ∧
          normSq0S (G.metric t) q 4 (DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.totalNabla0SFun 3 (G.connection t)
            (covStep (G.metric t) 2 (G.ricci t)) q) ≤ C ^ 2) := by
  obtain ⟨C, hC, hR, hRic⟩ := B.exists_curvature_derivative_bounds
  refine ⟨C, hC, hR, hRic, ?_⟩
  intro lambda hlambda
  let _ := A.charts
  let _ := A.smoothManifold
  dsimp only
  intro t ht q
  constructor
  · have hn := (DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProduct_iterCov_normSq A (B.family.metric t) lambda hlambda 1 q).1
    have hh := hn.trans_le (hR t ht q.1)
    change normSq0S (DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductMetric A (B.family.metric t) lambda hlambda) q 5
      (covStep (DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductMetric A (B.family.metric t) lambda hlambda) 4
        (metricRm04 (DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductMetric A (B.family.metric t) lambda hlambda)) q) ≤ C ^ 2 at hh
    simpa only [covStep_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04,
      DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductFamily] using hh
  · have hn := (DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProduct_iterCov_normSq A (B.family.metric t) lambda hlambda 2 q).2
    have hh := hn.trans_le (hRic t ht q.1)
    change normSq0S (DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductMetric A (B.family.metric t) lambda hlambda) q 4
      (covStep (DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductMetric A (B.family.metric t) lambda hlambda) 3
        (covStep (DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductMetric A (B.family.metric t) lambda hlambda) 2
          (metricRicci (DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductMetric A (B.family.metric t) lambda hlambda))) q) ≤ C ^ 2 at hh
    simpa only [covStep_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci,
      DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductFamily] using hh

theorem RicciBackground.exists_uniform_product_iterCov_bounds
    [I.Boundaryless] [CompactSpace M] {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}
    (A : DifferentialGeometry.Geometry.Flow.CurveShortening.QuotientProductAtlas I M) (B : RicciBackground (I := I) (M := M) D a b) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ t ∈ Icc a b, ∀ p : M,
        normSq0S (B.family.metric t) p (4 + m)
          (iterCov (B.family.metric t) 4 (B.family.rm04 t) m p) ≤ C ^ 2 ∧
        normSq0S (B.family.metric t) p (2 + m)
          (iterCov (B.family.metric t) 2 (B.family.ricci t) m p) ≤ C ^ 2) ∧
      (∀ lambda : ℝ, ∀ hlambda : 0 < lambda,
        letI := A.charts
        letI := A.smoothManifold
        let G := DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProductFamily A B.family lambda hlambda
        ∀ t ∈ Icc a b, ∀ q : M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle,
          normSq0S (G.metric t) q (4 + m) (iterCov (G.metric t) 4 (G.rm04 t) m q) ≤ C ^ 2 ∧
          normSq0S (G.metric t) q (2 + m) (iterCov (G.metric t) 2 (G.ricci t) m q) ≤ C ^ 2) := by
  let F : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M) := B.family
  obtain ⟨_, _, hbound⟩ := rfs_csf_background F B.equation B.lt B.regular
  obtain ⟨K, hK, hRm⟩ := hbound m
  let N := (Module.finrank ℝ E : ℝ) ^ ((2 + m) + 2) * K ^ 2
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  let C := K + N + 1
  have hC : 1 ≤ C := by dsimp only [C]; linarith only [hK, hN]
  have hKC : K ≤ C := by dsimp only [C]; linarith only [hN]
  have hNC : N ≤ C := by dsimp only [C]; linarith only [hK]
  have hbase (t : ℝ) (ht : t ∈ Icc a b) (p : M) :
      normSq0S (B.family.metric t) p (4 + m)
        (iterCov (B.family.metric t) 4 (B.family.rm04 t) m p) ≤ C ^ 2 ∧
      normSq0S (B.family.metric t) p (2 + m)
        (iterCov (B.family.metric t) 2 (B.family.ricci t) m p) ≤ C ^ 2 := by
    have hh := hRm t ht p
    rw [DifferentialGeometry.Geometry.Metric.Family.nablaKRm_eq_iterCov] at hh
    have hr := DifferentialGeometry.Geometry.Metric.Family.ricTower_normSq_le F t m p
    rw [DifferentialGeometry.Geometry.Metric.Family.nablaKRm_eq_iterCov] at hr
    change normSq0S (B.family.metric t) p (2 + m)
      (iterCov (B.family.metric t) 2 (B.family.ricci t) m p) ≤
      (Module.finrank ℝ E : ℝ) ^ ((2 + m) + 2) *
        normSq0S (B.family.metric t) p (4 + m)
          (iterCov (B.family.metric t) 4 (B.family.rm04 t) m p) at hr
    refine ⟨hh.trans (pow_le_pow_left₀ hK hKC 2), ?_⟩
    have hNbound : normSq0S (B.family.metric t) p (2 + m)
        (iterCov (B.family.metric t) 2 (B.family.ricci t) m p) ≤ N :=
      hr.trans (mul_le_mul_of_nonneg_left hh (by positivity))
    exact hNbound.trans (hNC.trans (by nlinarith only [hC]))
  refine ⟨C, hC, hbase, ?_⟩
  intro lambda hlambda
  let _ := A.charts
  let _ := A.smoothManifold
  dsimp only
  intro t ht q
  have hnorm := DifferentialGeometry.Geometry.Flow.CurveShortening.quotientProduct_iterCov_normSq A (B.family.metric t) lambda hlambda m q
  exact ⟨hnorm.1.trans_le (hbase t ht q.1).1, hnorm.2.trans_le (hbase t ht q.1).2⟩

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

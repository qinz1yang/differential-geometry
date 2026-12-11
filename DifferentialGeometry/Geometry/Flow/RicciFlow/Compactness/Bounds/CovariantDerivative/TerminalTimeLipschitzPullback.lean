module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.CovariantDerivative.TerminalWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.CovariantDerivative.TerminalTimeLipschitz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.FlowLimit

public section

section

noncomputable section


namespace DifferentialGeometry.RicciFlow.Compactness.Limits.StaticTerminalLimit

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

end DifferentialGeometry.RicciFlow.Compactness.Limits.StaticTerminalLimit

end

end

section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Compactness.Limits.StaticTerminalLimit

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology


universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

theorem eventually_metric_time_lipschitz_of_local_pullbacks
    {X : Foundations.FlowSequence.{u}} {depthBound : ℝ} (L : StaticTerminalLimit X depthBound)
    {width : ℝ} (hw : 0 < width) (hwd : width < depthBound)
    (G : ℕ → ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M)
    (hG : ∀ K : Set L.space.M, IsCompact K → ∀ᶠ i in atTop,
      ∃ U : Set L.space.M, IsOpen U ∧ K ⊆ U ∧
        U ⊆ (L.maps.partialDiffeomorph i).source ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
          (G i t).inner x v w = ((X.term (L.subseq i)).S.metric t).inner
            (L.maps.partialDiffeomorph i x)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph i) x v)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph i) x w)) :
    ∀ K : Set L.space.M, IsCompact K → ∀ p : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
        ∀ s ∈ Icc (-width) 0, ∀ t ∈ Icc (-width) 0, ∀ q ≤ p, ∀ x ∈ K,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q (G i s) (G i t) L.space.metric x ≤ C * |s - t| := by
  classical
  intro K hK p
  let _ : LocallyCompactSpace L.space.M := Manifold.locallyCompact_of_finiteDimensional DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
  obtain ⟨Kbig, hKbig, hKint, _hbig⟩ := exists_compact_between hK isOpen_univ (subset_univ K)
  let U : TopologicalSpace.Opens L.space.M := ⟨interior Kbig, isOpen_interior⟩
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U.isOpen)
  obtain ⟨B, hB, hBsource⟩ := L.eventually_metric_uniformly_equivalent_on_compact hKbig hw hwd
  have hBbound : ∀ᶠ i in atTop, ∀ t ∈ Icc (-width) 0,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn Kbig L.space.metric (G i t) B := by
    filter_upwards [hBsource, hG Kbig hKbig] with i hi hj
    obtain ⟨V, hV, hKV, hVs, hmet⟩ := hj
    intro t ht
    refine ⟨hB, ?_⟩
    intro x hx v
    rw [hmet t x (hKV hx) v v]
    exact hi.2 t ht x hx v
  obtain ⟨A, _hA0, hsourceJets⟩ := L.source_curvature_jets_uniform_on_compact hw hwd hKbig
  have hA : ∀ᶠ i in atTop, ∀ q ≤ p, ∀ t ∈ Icc (-width) 0, ∀ x ∈ Kbig,
      CurvatureOperator.Derivatives.curvDerivNorm q (G i t) x ≤ A q := by
    filter_upwards [hsourceJets, hG Kbig hKbig] with i hi hj
    obtain ⟨V, hV, hKV, hVs, hmet⟩ := hj
    intro q _hq t ht x hx
    rw [CurvatureOperator.Derivatives.curvDerivNorm_eq_of_local_pullback (G i t) ((X.term (L.subseq i)).S.metric t)
      (L.maps.partialDiffeomorph i) ⟨V, hV⟩ hVs (hmet t) q ⟨x, hKV hx⟩]
    dsimp only [CurvatureOperator.Derivatives.curvDerivNorm]
    rw [DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.curvNormSq_eq]
    exact hi q t ht x hx
  obtain ⟨KShi, hKShi, hShiOf⟩ := exists_movingShiBoundOn_constant_of_curvature_derivative_bounds
    (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.space.M) p A
  obtain ⟨C, _hC, hCbound⟩ := L.eventually_covariant_bounds_of_local_pullbacks hw hwd G hG Kbig hKbig p
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hG Kbig hKbig).and (hBbound.and (hA.and hCbound)))
  let gSeq : ℕ → ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M := fun i t => G (i + N) t
  have hgate (i : ℕ) := hN (i + N) (by omega)
  have hUmap (i : ℕ) : (U : Set L.space.M) ⊆ (L.maps.partialDiffeomorph (i + N)).source :=
    interior_subset.trans ((hgate i).1.choose_spec.2.1.trans (hgate i).1.choose_spec.2.2.1)
  have hpair (i : ℕ) (t : ℝ) (x : L.space.M) (hx : x ∈ U)
      (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :
      (gSeq i t).inner x v w = ((X.term (L.subseq (i + N))).S.metric t).inner
        (L.maps.partialDiffeomorph (i + N) x)
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph (i + N)) x v)
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (L.maps.partialDiffeomorph (i + N)) x w) :=
    (hgate i).1.choose_spec.2.2.2 t x
      ((hgate i).1.choose_spec.2.1 (interior_subset hx)) v w
  have hflow (i : ℕ) : ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U),
      IsSolutionOn S (X.interval (L.subseq (i + N))) ∧ ∀ t : ℝ, S.metric t = (gSeq i t).restrictOpen U :=
    Solutions.exists_local_solution_of_pullback
      (X.term (L.subseq (i + N))).S (X.term (L.subseq (i + N))).isSolution
      (L.maps.partialDiffeomorph (i + N)) U (hUmap i) (gSeq i) (hpair i)
  have hcarrier (i : ℕ) : Icc (-depthBound) 0 ⊆ (X.interval (L.subseq (i + N))).carrier :=
    L.carrier_window _
  have hregular (i : ℕ) : Ioo (-depthBound) 0 ⊆ (X.interval (L.subseq (i + N))).regular :=
    L.regular_window _
  choose S hS hmet using hflow
  have hex : ∀ q : Fin (p + 1), ∃ Lt : ℝ, 0 ≤ Lt ∧
      ∀ i, ∀ s ∈ Icc (-width) 0, ∀ t ∈ Icc (-width) 0, ∀ x ∈ U,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) q (gSeq i s) (gSeq i t) L.space.metric x ≤
          Lt * |s - t| := by
    intro q
    obtain ⟨Lt, hLt, hLip⟩ := exists_metric_time_lipschitz_constant_of_local_solution
      U L.space.metric hB p (fun _ => C) hKShi q (Nat.le_of_lt_succ q.isLt)
    refine ⟨Lt, hLt, ?_⟩
    intro i s hs t ht x hx
    apply hLip (gSeq i) _ (S i) (hS i) (hmet i)
      (show -width < 0 by linarith)
      (fun t ht => hcarrier i ⟨by linarith [ht.1], ht.2⟩)
      (fun t ht => hregular i ⟨by linarith [ht.1], ht.2⟩)
      (fun t ht => ⟨hB, fun x hx v =>
        (hgate i).2.1 t (Ico_subset_Icc_self ht) |>.2 x (interior_subset hx) v⟩)
      (fun q _hq hqp t ht x hx =>
        (hgate i).2.2.2 q hqp t (Ico_subset_Icc_self ht) x (interior_subset hx))
      ?_ s hs t ht x hx
    intro psi hpsi r hr _j t ht x hx
    exact hShiOf gSeq U (-width) 0
      (fun q hq i t ht x hx => (hgate i).2.2.1 q hq t ht x (interior_subset hx))
      r hr i t ⟨ht.1, ht.2.trans hpsi.2.le⟩ x hx
  choose Lt hLt hLip using hex
  refine ⟨∑ q, Lt q, Finset.sum_nonneg (fun q _ => hLt q), ?_⟩
  filter_upwards [eventually_ge_atTop N] with i hi
  intro s hs t ht q hq x hx
  have hh := hLip ⟨q, Nat.lt_succ_of_le hq⟩ (i - N) s hs t ht x (hKint hx)
  have hle : Lt ⟨q, Nat.lt_succ_of_le hq⟩ ≤ ∑ r, Lt r :=
    Finset.single_le_sum (fun r _ => hLt r) (Finset.mem_univ _)
  have hfinal := hh.trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _))
  simpa only [gSeq, Nat.sub_add_cancel hi] using hfinal

end DifferentialGeometry.RicciFlow.Compactness.Limits.StaticTerminalLimit

end

end

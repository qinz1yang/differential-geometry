module

public import DifferentialGeometry.Analysis.Calculus.MetricPerturbation.MetricDifference
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation.ConnectionDifference
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.MetricLaplacianDifference.TimeDependence
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Scalar.Nonautonomous.TameBound
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricPerturbation.Family.Difference
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.LieMetricPerturbationPathSmoothness
public import DifferentialGeometry.Geometry.Metric.Family.CometricRegularity
import all DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation.ConnectionDifference

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

local instance scalarFluxTensorRSModelNormedAddCommGroup (r s : ℕ) :
    NormedAddCommGroup (TensorRSModel r s ℝ E) :=
  DifferentialGeometry.Geometry.TensorField.tensorRSModelNormedAddCommGroup r s

local instance scalarFluxTensorRSModelNormedSpace (r s : ℕ) :
    NormedSpace ℝ (TensorRSModel r s ℝ E) :=
  DifferentialGeometry.Geometry.TensorField.tensorRSModelNormedSpace r s

local instance scalarFluxTensorRSTotalSpaceTopology (r s : ℕ) :
    TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x)) :=
  DifferentialGeometry.Geometry.TensorField.tensorRSBundleTopology r s

local instance scalarFluxTensorRSFiberBundle (r s : ℕ) :
    FiberBundle (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x) :=
  DifferentialGeometry.Geometry.TensorField.tensorRSBundleFiber r s

lemma antidiagonalTupleGrid_mono {a b : ℕ → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hab : ∀ j, a j ≤ b j) (i : ℕ) :
    Combinatorics.compositionGrid a i ≤
      Combinatorics.compositionGrid b i := by
  classical
  rw [Combinatorics.compositionGrid,
    Combinatorics.compositionGrid]
  refine Finset.sum_le_sum (fun n _ => Finset.sum_le_sum (fun e _ => ?_))
  exact Finset.prod_le_prod₀ (fun m _ => ha (e m)) (fun m _ => hab (e m))

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem metricDifference_small
    {D : TimeInterval.RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (T : D.RegularTime) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (T : ℝ), ∀ i : ℕ, i ≤ p → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) (g_fam (T : ℝ)) 0 (2 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) (g_fam (T : ℝ)) 0 2 i
          (metricDifferenceCcTensor (I := I) (M := M)
            (g_fam (T : ℝ)) (g_fam t))).toSection x) < ε := by
  let q : SmoothRiemannianMetric I M := g_fam (T : ℝ)
  let P : ℝ → SmoothCcTensor q 0 2 := fun t =>
    metricDifferenceCcTensor (I := I) (M := M) q (g_fam t)
  have hPzero : P (T : ℝ) = 0 := by
    simp only [P, q, metricDifferenceCcTensor_self]
  have hPjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 0 2 ℝ E)) ∞
      (fun z : M × ℝ => TotalSpace.mk' (TensorRSModel 0 2 ℝ E)
        (E := fun y : M => TensorRSSpace 0 2 I y) z.1
        ((P z.2).toSection z.1))
      ((Set.univ : Set M) ×ˢ D.regular) := by
    simpa only [P, q] using metricDifference_joint (I := I) (M := M) g_fam hG q
  simpa only [P, q] using
    Tensor.CovGrad.Parametric.joint_jet_small (I := I) (M := M) q 0 2 p P
      (D.regular_isOpen.mem_nhds T.2) hPzero hPjoint hε

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem scalarTrace_joint
    {D : TimeInterval.RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (q : SmoothRiemannianMetric I M) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 2 0 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel 2 0 ℝ E)
        (E := fun x : M => TensorRSSpace 2 0 I x) p.1
        ((scalarTraceCoeff (I := I) (M := M) q (g_fam p.2)).toSection p.1))
      ((Set.univ : Set M) ×ˢ D.regular) := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel 2 ℝ E) (V₁ := fun x : M => Tensor0SSpace 2 I x)
    (F₂ := Tensor0SModel 0 ℝ E) (V₂ := fun x : M => Tensor0SSpace 0 I x)
    (φ := fun p : M × ℝ =>
      (show Tensor0SSpace 2 I p.1 →L[ℝ] Tensor0SSpace 0 I p.1 from
        (scalarTraceCoeff (I := I) (M := M) q (g_fam p.2)).toSection p.1))
    (S := D.regular)
  intro W
  have hW : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun x : M => Tensor0SSpace 2 I x) p.1 (W p.1))
      ((Set.univ : Set M) ×ˢ D.regular) := by
    exact W.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hmove := DifferentialGeometry.Geometry.Metric.Family.cometricDoubleTrace_jointContMDiffOn
    (I := I) 0 g_fam hG
    (fun p : M × ℝ => W p.1) hW
  have hfixedOp : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 2 0 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel 2 0 ℝ E)
        (E := fun x : M => TensorRSSpace 2 0 I x) p.1
        (cometricDoubleTraceFib (I := I) q 0 p.1))
      ((Set.univ : Set M) ×ˢ D.regular) := by
    exact (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceFib_contMDiff (I := I) q 0).comp_contMDiffOn
      contMDiffOn_fst
  have hfixed := ContMDiffOn.clm_bundle_apply (b := Prod.fst) hfixedOp hW
  have hsub := jointTotalSpace_sub (I := I) (M := M) (d := 0)
    (fun p : M × ℝ =>
      cometricDoubleTraceFib (I := I) (g_fam p.2) 0 p.1 (W p.1))
    (fun p : M × ℝ => cometricDoubleTraceFib (I := I) q 0 p.1 (W p.1))
    hmove hfixed
  refine hsub.congr (fun p _ => ?_)
  congr 1

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem connTrace_joint
    {D : TimeInterval.RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (q : SmoothRiemannianMetric I M) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 1 0 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel 1 0 ℝ E)
        (E := fun x : M => TensorRSSpace 1 0 I x) p.1
        ((connTraceCoeff (I := I) (M := M) q (g_fam p.2)).toSection p.1))
      ((Set.univ : Set M) ×ˢ D.regular) := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel 1 ℝ E) (V₁ := fun x : M => Tensor0SSpace 1 I x)
    (F₂ := Tensor0SModel 0 ℝ E) (V₂ := fun x : M => Tensor0SSpace 0 I x)
    (φ := fun p : M × ℝ =>
      (show Tensor0SSpace 1 I p.1 →L[ℝ] Tensor0SSpace 0 I p.1 from
        (connTraceCoeff (I := I) (M := M) q (g_fam p.2)).toSection p.1))
    (S := D.regular)
  intro W
  have hW : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel 1 ℝ E)
        (E := fun x : M => Tensor0SSpace 1 I x) p.1 (W p.1))
      ((Set.univ : Set M) ×ˢ D.regular) := by
    exact W.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hconn := ContMDiffOn.clm_bundle_apply (b := Prod.fst)
    (Parabolic.RicciLinearization.Variation.connectionDifference_joint (I := I) g_fam hG q) hW
  have htrace := DifferentialGeometry.Geometry.Metric.Family.cometricDoubleTrace_jointContMDiffOn
    (I := I) 0 g_fam hG
    (fun p : M × ℝ =>
      (show Tensor0SSpace 1 I p.1 →L[ℝ] Tensor0SSpace 2 I p.1 from
        ConnectionDifference.connectionDifferenceFib (I := I) (g_fam p.2) q p.1) (W p.1)) hconn
  refine htrace.congr (fun p _ => ?_)
  congr 1

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem scalarTrace_rev
    {D : TimeInterval.RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (q : SmoothRiemannianMetric I M) (T : ℝ) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 2 0 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel 2 0 ℝ E)
        (E := fun x : M => TensorRSSpace 2 0 I x) p.1
        ((scalarTraceCoeff (I := I) (M := M) q
          (g_fam (T - p.2))).toSection p.1))
      ((Set.univ : Set M) ×ˢ {s : ℝ | T - s ∈ D.regular}) := by
  have hmove : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : M × ℝ => (p.1, T - p.2))
      ((Set.univ : Set M) ×ˢ {s : ℝ | T - s ∈ D.regular}) := by
    exact ContMDiffOn.prodMk contMDiffOn_fst
      (ContMDiffOn.sub contMDiffOn_const contMDiffOn_snd)
  with_unfolding_all
    exact (scalarTrace_joint (I := I) (M := M) g_fam hG q).comp hmove
      (fun p hp => ⟨Set.mem_univ p.1, hp.2⟩)

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem connTrace_rev
    {D : TimeInterval.RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (q : SmoothRiemannianMetric I M) (T : ℝ) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 1 0 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel 1 0 ℝ E)
        (E := fun x : M => TensorRSSpace 1 0 I x) p.1
        ((connTraceCoeff (I := I) (M := M) q
          (g_fam (T - p.2))).toSection p.1))
      ((Set.univ : Set M) ×ˢ {s : ℝ | T - s ∈ D.regular}) := by
  have hmove : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : M × ℝ => (p.1, T - p.2))
      ((Set.univ : Set M) ×ˢ {s : ℝ | T - s ∈ D.regular}) := by
    exact ContMDiffOn.prodMk contMDiffOn_fst
      (ContMDiffOn.sub contMDiffOn_const contMDiffOn_snd)
  with_unfolding_all
    exact (connTrace_joint (I := I) (M := M) g_fam hG q).comp hmove
      (fun p hp => ⟨Set.mem_univ p.1, hp.2⟩)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem scalarTrace_rev_on
    {D : TimeInterval.RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (q : SmoothRiemannianMetric I M) (T : ℝ) {S : Set ℝ}
    (hS : S ⊆ {s : ℝ | T - s ∈ D.regular}) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 2 0 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel 2 0 ℝ E)
        (E := fun x : M => TensorRSSpace 2 0 I x) p.1
        ((scalarTraceCoeff (I := I) (M := M) q
          (g_fam (T - p.2))).toSection p.1))
      ((Set.univ : Set M) ×ˢ S) :=
  (scalarTrace_rev (I := I) (M := M) g_fam hG q T).mono
    (Set.prod_mono (Set.Subset.rfl) hS)

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem connTrace_rev_on
    {D : TimeInterval.RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (q : SmoothRiemannianMetric I M) (T : ℝ) {S : Set ℝ}
    (hS : S ⊆ {s : ℝ | T - s ∈ D.regular}) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 1 0 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel 1 0 ℝ E)
        (E := fun x : M => TensorRSSpace 1 0 I x) p.1
        ((connTraceCoeff (I := I) (M := M) q
          (g_fam (T - p.2))).toSection p.1))
      ((Set.univ : Set M) ×ˢ S) :=
  (connTrace_rev (I := I) (M := M) g_fam hG q T).mono
    (Set.prod_mono (Set.Subset.rfl) hS)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem scalarTrace_small
    {D : TimeInterval.RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (T : D.RegularTime) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (T : ℝ), ∀ i : ℕ, i ≤ p → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) (g_fam (T : ℝ)) 2 (0 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) (g_fam (T : ℝ)) 2 0 i
          (scalarTraceCoeff (I := I) (M := M) (g_fam (T : ℝ))
            (g_fam t))).toSection x) < ε := by
  let q : SmoothRiemannianMetric I M := g_fam (T : ℝ)
  let P : ℝ → SmoothCcTensor q 2 0 := fun t =>
    scalarTraceCoeff (I := I) (M := M) q (g_fam t)
  have hPzero : P (T : ℝ) = 0 := by
    simp only [P, q, scalarTraceCoeff, traceCast_self, sub_self]
  have hPjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 2 0 ℝ E)) ∞
      (fun z : M × ℝ => TotalSpace.mk' (TensorRSModel 2 0 ℝ E)
        (E := fun y : M => TensorRSSpace 2 0 I y) z.1
        ((P z.2).toSection z.1))
      ((Set.univ : Set M) ×ˢ D.regular) := by
    simpa only [P, q] using scalarTrace_joint (I := I) (M := M) g_fam hG q
  simpa only [P, q, Nat.zero_add] using
    Tensor.CovGrad.Parametric.joint_jet_small (I := I) (M := M) q 2 0 p P
      (D.regular_isOpen.mem_nhds T.2) hPzero hPjoint hε

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem connFib_self (q : SmoothRiemannianMetric I M) (x : M) :
    ConnectionDifference.connectionDifferenceFib (I := I) q q x = 0 := by
  apply ContinuousLinearMap.ext
  intro om
  apply ContinuousMultilinearMap.ext
  intro YZ
  with_unfolding_all
    change ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
      ConnectionDifference.connectionDifferenceFib (I := I) q q x) om) YZ = 0
  rw [ConnectionDifference.connectionDifferenceFib_apply_eval, DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_self]
  change om (0 : Fin 1 → TangentSpace I x) = 0
  exact ContinuousMultilinearMap.map_zero om

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem connTrace_small
    {D : TimeInterval.RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (T : D.RegularTime) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (T : ℝ), ∀ i : ℕ, i ≤ p → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) (g_fam (T : ℝ)) 1 (0 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) (g_fam (T : ℝ)) 1 0 i
          (connTraceCoeff (I := I) (M := M) (g_fam (T : ℝ))
            (g_fam t))).toSection x) < ε := by
  let q : SmoothRiemannianMetric I M := g_fam (T : ℝ)
  let P : ℝ → SmoothCcTensor q 1 0 := fun t =>
    connTraceCoeff (I := I) (M := M) q (g_fam t)
  have hPzero : P (T : ℝ) = 0 := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    dsimp only [P, q]
    rw [connTraceCoeff, OperatorField.operatorFieldComposition_toSection, traceCast,
      SmoothCcTensor.retag_toSection, DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField_toSection,
      ConnectionDifference.connectionDifferenceSection_toSection, connFib_self (I := I) (M := M),
      ContinuousLinearMap.comp_zero, SmoothCcTensor.toSection_zero]
    rfl
  have hPjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 1 0 ℝ E)) ∞
      (fun z : M × ℝ => TotalSpace.mk' (TensorRSModel 1 0 ℝ E)
        (E := fun y : M => TensorRSSpace 1 0 I y) z.1
        ((P z.2).toSection z.1))
      ((Set.univ : Set M) ×ˢ D.regular) := by
    simpa only [P, q] using connTrace_joint (I := I) (M := M) g_fam hG q
  simpa only [P, q, Nat.zero_add] using
    Tensor.CovGrad.Parametric.joint_jet_small (I := I) (M := M) q 1 0 p P
      (D.regular_isOpen.mem_nhds T.2) hPzero hPjoint hε

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem scalarFlux_eq_slot (q h : SmoothRiemannianMetric I M) :
    scalarFluxCoeff (I := I) (M := M) q h =
      Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) q 0
      (metricComparisonDifferenceEndomorphismField (I := I) (M := M) q h) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro om
  apply DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_injective (I := I) (x := x)
  apply LinearMap.ext
  intro w
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply]
  rw [scalarFlux_eval (I := I) (M := M)]
  have hL : ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) q 0
        (metricComparisonDifferenceEndomorphismField (I := I) (M := M) q h)).toSection x) om =
      SlotSubstitution.slotInsertEndoFib (I := I) (M := M) (0 + 1) 0 x
        ((metricComparisonDifferenceEndomorphismField (I := I) (M := M) q h) x) om :=
    congrArg (fun L : Tensor0SSpace (0 + 1) I x →L[ℝ] Tensor0SSpace (0 + 1) I x => L om)
      (Tensor.CovGrad.OperatorField.Calculus.slotInsertEndoCc_toSection (I := I) (M := M) q 0
        (metricComparisonDifferenceEndomorphismField (I := I) (M := M) q h) x)
  rw [hL, DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.cotangent_slot_apply (I := I) (M := M)]
  rfl

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem scalarFlux_jet_grid
    (q : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (h : SmoothRiemannianMetric I M) (T : SmoothCcTensor q 0 2)
        (_htie : ∀ y v w, h.inner y v w =
          q.inner y v w + ccTensorBilinSymm (I := I) q T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) q
          (ccTensorBilinSymm (I := I) q T) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) q 1 (1 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) q 1 1 i
              (scalarFluxCoeff (I := I) (M := M) q h)).toSection x) ≤
          C i * Combinatorics.compositionGrid
            (fun j => riemannianFiberNormSq (I := I) (M := M) q 0 (2 + j) x
              ((CovariantGradient.iteratedCovGrad (I := I) q 0 2 j T).toSection x)) i := by
  obtain ⟨C, hC, hjet⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) q hδ₀
  refine ⟨C, hC, ?_⟩
  intro h T htie δ hδ_le hδ0 hbound i x
  rw [scalarFlux_eq_slot (I := I) (M := M)]
  simpa only [Combinatorics.compositionGrid] using
    hjet h T htie hδ_le hδ0 hbound i x

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem metricDifference_slab
    {D : TimeInterval.RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (T : D.RegularTime) :
    ∃ tau : ℝ, 0 < tau ∧ tau ≤ 1 ∧
      ∃ B : ℕ → ℝ, (∀ i, 0 ≤ B i) ∧
        ∀ s ∈ Set.Icc (0 : ℝ) tau,
          ((T : ℝ) - s ∈ D.regular) ∧
          DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (g_fam (T : ℝ))
            (ccTensorBilinSymm (I := I) (g_fam (T : ℝ))
              (metricDifferenceCcTensor (I := I) (M := M)
                (g_fam (T : ℝ)) (g_fam ((T : ℝ) - s)))) (1 / 4 : ℝ) ∧
          ∀ i x,
            riemannianFiberNormSq (I := I) (M := M) (g_fam (T : ℝ)) 0 (2 + i) x
              ((CovariantGradient.iteratedCovGrad (I := I) (g_fam (T : ℝ)) 0 2 i
                (metricDifferenceCcTensor (I := I) (M := M)
                  (g_fam (T : ℝ)) (g_fam ((T : ℝ) - s)))).toSection x) ≤ B i := by
  classical
  obtain ⟨tau, htau, htau_one, hshort⟩ :=
    lapDiff_short (I := I) (M := M) g_fam hG T
  let q : SmoothRiemannianMetric I M := g_fam (T : ℝ)
  let K : Set ℝ := Set.Icc ((T : ℝ) - tau) (T : ℝ)
  let P : ℝ → SmoothCcTensor q 0 2 := fun t =>
    metricDifferenceCcTensor (I := I) (M := M) q (g_fam t)
  have hK : IsCompact K := isCompact_Icc
  have hKreg : K ⊆ D.regular := by
    intro t ht
    change (T : ℝ) - tau ≤ t ∧ t ≤ (T : ℝ) at ht
    have hs : (T : ℝ) - t ∈ Set.Icc (0 : ℝ) tau := by
      constructor <;> linarith only [ht.1, ht.2]
    have hreg := (hshort ((T : ℝ) - t) hs).1
    simpa only [sub_sub_cancel] using hreg
  have hPjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 0 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel 0 2 ℝ E)
        (E := fun z : M => TensorRSSpace 0 2 I z) p.1
        ((P p.2).toSection p.1))
      ((Set.univ : Set M) ×ˢ D.regular) := by
    exact metricDifference_joint (I := I) (M := M) g_fam hG q
  obtain ⟨B, hB, hjet⟩ := Tensor.CovGrad.Parametric.joint_jet_bdd (I := I) (M := M) q 0 2 P
    hK hKreg hPjoint
  refine ⟨tau, htau, htau_one, B, hB, ?_⟩
  intro s hs
  have htK : (T : ℝ) - s ∈ K := by
    change (T : ℝ) - tau ≤ (T : ℝ) - s ∧ (T : ℝ) - s ≤ T
    constructor <;> linarith only [hs.1, hs.2]
  have hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) q
      (ccTensorBilinSymm (I := I) q (P ((T : ℝ) - s))) (1 / 4 : ℝ) := by
    intro y v w
    rw [DifferentialGeometry.Analysis.Calculus.MetricPerturbation.metricDifference_ccBilinSymm (I := I) (M := M)]
    exact (hshort s hs).2 y v w
  refine ⟨(hshort s hs).1, hbound, ?_⟩
  intro i x
  exact hjet i ((T : ℝ) - s) htK x

omit [SigmaCompactSpace M] in
theorem scalarFlux_slab
    {D : TimeInterval.RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (T : D.RegularTime) :
    ∃ tau : ℝ, 0 < tau ∧ tau ≤ 1 ∧
      ∃ B : ℕ → ℝ, (∀ i, 0 ≤ B i) ∧
        ∀ s ∈ Set.Icc (0 : ℝ) tau, ∀ i x,
          riemannianFiberNormSq (I := I) (M := M) (g_fam (T : ℝ))
              1 (1 + i) x
              ((CovariantGradient.iteratedCovGrad (I := I) (g_fam (T : ℝ)) 1 1 i
                (scalarFluxCoeff (I := I) (M := M) (g_fam (T : ℝ))
                  (g_fam ((T : ℝ) - s)))).toSection x) ≤
            B i := by
  classical
  obtain ⟨tau, htau, htau_one, J, hJ, hdata⟩ :=
    metricDifference_slab (I := I) (M := M) g_fam hG T
  let q : SmoothRiemannianMetric I M := g_fam (T : ℝ)
  let P : ℝ → SmoothCcTensor q 0 2 := fun t =>
    metricDifferenceCcTensor (I := I) (M := M) q (g_fam t)
  obtain ⟨C, hC, hflux⟩ :=
    scalarFlux_jet_grid (I := I) (M := M) q (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨tau, htau, htau_one, fun i =>
    C i * Combinatorics.compositionGrid J i,
    fun i => mul_nonneg (hC i)
      (DifferentialGeometry.Combinatorics.compositionGrid_nonneg J hJ i), ?_⟩
  intro s hs i x
  have hsdata := hdata s hs
  have htie : ∀ y v w,
      (g_fam ((T : ℝ) - s)).inner y v w =
        q.inner y v w + ccTensorBilinSymm (I := I) q (P ((T : ℝ) - s)) y v w := by
    intro y v w
    rw [DifferentialGeometry.Analysis.Calculus.MetricPerturbation.metricDifference_ccBilinSymm (I := I) (M := M), add_comm, sub_add_cancel]
  have hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) q
      (ccTensorBilinSymm (I := I) q (P ((T : ℝ) - s))) (1 / 4 : ℝ) := by
    exact hsdata.2.1
  have hlocal := hflux (g_fam ((T : ℝ) - s)) (P ((T : ℝ) - s)) htie
    (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    hbound i x
  have hgrid :
      Combinatorics.compositionGrid
          (fun j => riemannianFiberNormSq (I := I) (M := M) q 0 (2 + j) x
            ((CovariantGradient.iteratedCovGrad (I := I) q 0 2 j (P ((T : ℝ) - s))).toSection x)) i ≤
        Combinatorics.compositionGrid J i := by
    apply antidiagonalTupleGrid_mono
    · intro j
      exact riemannianFiberNormSq_nonneg (I := I) (M := M) q 0 (2 + j) x _
    · intro j
      exact hsdata.2.2 j x
  exact hlocal.trans (mul_le_mul_of_nonneg_left hgrid (hC i))

end DifferentialGeometry.Analysis.Spectral

end

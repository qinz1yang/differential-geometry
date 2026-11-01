import Mathlib
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.ChartComponentFrameTrace
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.LocalSecondDerivativeFormula
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Weitzenbock.IntegratedCovariantTensor
import DifferentialGeometry.Analysis.Elliptic.Regularity.FChartResidual.MemW1pResidual
import DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothFChartResidual.BilinearBoundChartInvGramPartialCoeff
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv.SmoothExtensionExpansion
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.InteriorRegularity.NirenbergH2
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.SecondCovDerivExpansion.LocalSecondCovariantDerivativeProjection
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.SecondCovDerivExpansion.SmoothExtensionComponent
import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.LieDerivative.Pairing
import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS.Section
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.Semigroup.MildSolutionExistence
import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.Basic
import DifferentialGeometry.Analysis.Sobolev.HebeyBlock.ChristoffelCorrectionL2.FiberNormGradientDecomp
import DifferentialGeometry.Analysis.Sobolev.HebeyBlock.ChristoffelCorrectionL2.IntrinsicCovAtomL2Fiber
import DifferentialGeometry.Analysis.Sobolev.HebeyBlock.ChristoffelCorrectionL2.IntrinsicSlotOpNormRiem
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.InverseMetricDifferenceCoefficient
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Curvature.DifferentialOperatorProportionalBounds
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.Bilinear
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.Tensor
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ConnectionBicontraction
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.DeTurckLieBicontraction
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Component.QuantitativeH2Estimate
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.Basic
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.CarrierBounds
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.Sobolev.EnergyBound
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Energy.UniformBound
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Lp.NumeratorBound
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Lp.UniformBound
import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent.ComponentSobolevBoundPerSection
import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.WeakPartial.PartialL2Transfer
import DifferentialGeometry.Geometry.Bundle.ContinuousLinearMapSection.ParametricSmoothness
import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSSecondCovariantDerivative
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Bounds.CovariantTwoTensor.FiberNorm
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Bounds.Uniform.SmoothTensor
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.Commutator.SlotZeroFrameTrace
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.ConnectionDifference.CovariantDerivative
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.CurvatureOperator.CovariantDerivativeGrid
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.CurvatureOperator.DifferentiatedCurvature
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.Weitzenbock.IntegratedSecondOrder
import DifferentialGeometry.Geometry.Curvature.SecondOrderDefect.FrameComponentBound
import DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.Formula
import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.ManifoldSmoothness
import DifferentialGeometry.Geometry.Metric.Family.Regularity.Pair
import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetricField

open DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.DeTurck.RicciLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance connectionDifferenceJointTensorRSModelNormedAddCommGroup (r s : ℕ) :
    NormedAddCommGroup (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedAddCommGroup r s

private local instance connectionDifferenceJointTensorRSModelNormedSpace (r s : ℕ) :
    NormedSpace ℝ (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedSpace r s

private local instance connectionDifferenceJointTensorRSTotalSpaceTopology (r s : ℕ) :
    TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x)) :=
  Tensor0SBundle.tensorRSBundleTopology r s

private local instance connectionDifferenceJointTensorRSFiberBundle (r s : ℕ) :
    FiberBundle (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x) :=
  Tensor0SBundle.tensorRSBundleFiber r s

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem const_gram_joint
    (q : SmoothRiemannianMetric I M) (α : M) {S : Set ℝ} :
    chartGramFamilyJointSmoothOn (I := I) (fun _ : ℝ => q) α S := by
  intro a b t₀ y₀ _ht hy
  have hsnd : ContDiffAt ℝ ∞ (Prod.snd : ℝ × E → E) (t₀, y₀) := contDiffAt_snd
  exact (((chartGramOnE_contDiffOn (I := I) q α a b).mono interior_subset).contDiffAt
    (isOpen_interior.mem_nhds hy)).comp (t₀, y₀) hsnd

omit [BoundarylessManifold I M] in
omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem contMDiffOn_chartChristoffel_const
    (q : SmoothRiemannianMetric I M) (α : M)
    (i j k : Fin (Module.finrank ℝ E)) {S : Set ℝ} :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ =>
        chartChristoffel (I := I) q α i j k (extChartAt I α p.1))
      ((chartAt H α).source ×ˢ S) := by
  classical
  have hG := const_gram_joint (I := I) q α (S := S)
  have hmove : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => (p.2, extChartAt I α p.1))
      ((chartAt H α).source ×ˢ S) := by
    refine ContMDiffOn.prodMk contMDiffOn_snd ?_
    exact (contMDiffOn_extChartAt (I := I) (x := α)).comp contMDiffOn_fst
      (fun _p hp => hp.1)
  intro p hp
  obtain ⟨hx, ht⟩ := hp
  have hxsrc : p.1 ∈ (extChartAt I α).source := by
    rw [extChartAt_source (I := I)]
    exact hx
  have hy : extChartAt I α p.1 ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α
      ((extChartAt I α).map_source hxsrc)
  have hentry := chartChristoffel_joint_contDiffAt (I := I) (fun _ : ℝ => q) α hG i j k ht hy
  have hentryM : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ) ∞
      (fun r : ℝ × E => chartChristoffel (I := I) q α i j k r.2)
      (p.2, extChartAt I α p.1) := hentry.contMDiffAt
  have hmoveAt : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × E) ∞
      (fun z : M × ℝ => (z.2, extChartAt I α z.1))
      ((chartAt H α).source ×ˢ S) p :=
    by
      have hm := hmove p ⟨hx, ht⟩
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hm
      exact hm
  exact (hentryM.comp_contMDiffWithinAt p hmoveAt).congr (fun _z _hz => rfl) rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem covComp_joint
    (om : Cₛ^∞⟮I; Tensor0SModel 1 ℝ E, fun x : M => Tensor0SSpace 1 I x⟯)
    (α : M) (i : Fin (Module.finrank ℝ E)) {S : Set ℝ} :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ =>
        (om p.1) (fun _ : Fin 1 => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i p.1))
      ((chartAt H α).source ×ˢ S) := by
  have hbase := cotangentSection_chartComponent_contMDiffOn (I := I) om α i
  have hcomp : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => Tensor0SSpace.toModel (om p.1)
        (fun _ : Fin 1 => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i p.1))
      ((chartAt H α).source ×ˢ S) :=
    hbase.comp contMDiffOn_fst (fun _p hp => hp.1)
  refine hcomp.congr ?_
  intro p hp
  rfl

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem conn_pair_joint
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (q : SmoothRiemannianMetric I M)
    (om : Cₛ^∞⟮I; Tensor0SModel 1 ℝ E, fun x : M => Tensor0SSpace 1 I x⟯)
    (α : M) (j k : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ =>
        ((show Tensor0SSpace 1 I p.1 →L[ℝ] Tensor0SSpace 2 I p.1 from
            connectionDifferenceFib (I := I) (g_fam p.2) q p.1) (om p.1))
          ![DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j p.1,
            DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k p.1])
      ((chartAt H α).source ×ˢ D.regular) := by
  classical
  have hsum : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => ∑ a : Fin (Module.finrank ℝ E),
        (chartChristoffel (I := I) (g_fam p.2) α k j a (extChartAt I α p.1) -
          chartChristoffel (I := I) q α k j a (extChartAt I α p.1)) *
        (om p.1) (fun _ : Fin 1 => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α a p.1))
      ((chartAt H α).source ×ˢ D.regular) := by
    refine contMDiffOn_finsetSum (fun a _ => ?_)
    exact ((MetricFamilySmoothOn.chartChristoffel_comp_extChartAt_jointContMDiffOn
      (I := I) g_fam hG α k j a).sub
      (contMDiffOn_chartChristoffel_const (I := I) q α k j a)).mul
        (covComp_joint (I := I) om α a)
  refine hsum.congr (fun p hp => ?_)
  obtain ⟨hx, _⟩ := hp
  have hxgood : p.1 ∈ chartLeviCivitaGoodSet (I := I) α := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source (I := I) α,
      extChartAt_source (I := I)]
    exact hx
  rw [connectionDifferenceFib_apply_eval]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [DifferentialGeometry.RicciFlow.DeTurck.connectionDifference_chartBasis_pair_eq_sum
    (I := I) (g_fam p.2) q α hxgood j k]
  set φ : TangentSpace I p.1 →L[ℝ] ℝ :=
    continuousMultilinearCurryFin1 ℝ (TangentSpace I p.1) ℝ
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 1 p.1 (om p.1)) with hφ
  have hφapply : ∀ v : TangentSpace I p.1,
      (om p.1) (fun _ : Fin 1 => v) = φ v := by
    intro v
    change Tensor0SSpace.eval (om p.1) (fun _ : Fin 1 => v) = φ v
    rw [hφ, continuousMultilinearCurryFin1_apply]
    rfl
  rw [hφapply, map_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [map_smul, smul_eq_mul, hφapply]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem connectionDifference_app_joint
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (q : SmoothRiemannianMetric I M)
    (om : Cₛ^∞⟮I; Tensor0SModel 1 ℝ E, fun x : M => Tensor0SSpace 1 I x⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun x : M => Tensor0SSpace 2 I x) p.1
        ((show Tensor0SSpace 1 I p.1 →L[ℝ] Tensor0SSpace 2 I p.1 from
          (connectionDifferenceSection (I := I) (g_fam p.2) q).toSection p.1) (om p.1)))
      ((Set.univ : Set M) ×ˢ D.regular) := by
  classical
  let := tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
  intro p₀ hp₀
  set α := p₀.1
  set e := trivializationAt (Tensor0SModel 2 ℝ E)
    (fun x : M => Tensor0SSpace 2 I x) α with he
  set Bcmm := continuousMultilinearMapBasis (𝕜 := ℝ) (F := E) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) 2
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  have hαsource : α ∈ (chartAt H α).source := mem_chart_source H α
  have hαbase : α ∈ e.baseSet := by
    rw [he]
    exact mem_baseSet_trivializationAt _ _ α
  have hnhd : (chartAt H α).source ×ˢ D.regular ∈
      nhdsWithin p₀ ((Set.univ : Set M) ×ˢ D.regular) := by
    refine mem_nhdsWithin.mpr ⟨(chartAt H α).source ×ˢ D.regular,
      (chartAt H α).open_source.prod D.regular_isOpen,
      ⟨?_, hp₀.2⟩, fun z hz => hz.1⟩
    simpa only [α] using hαsource
  have hcoordEach : ∀ σ : Fin 2 → Fin (Module.finrank ℝ E),
      ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun p : M × ℝ => Bcmm.repr
          (e ⟨p.1, (show Tensor0SSpace 1 I p.1 →L[ℝ] Tensor0SSpace 2 I p.1 from
            (connectionDifferenceSection (I := I) (g_fam p.2) q).toSection p.1) (om p.1)⟩).2 σ)
        ((Set.univ : Set M) ×ˢ D.regular) p₀ := by
    intro σ
    have hscal := conn_pair_joint (I := I) g_fam hG q om α (σ 0) (σ 1)
    have hscalAt := (hscal p₀ ⟨by simpa only [α] using hαsource, hp₀.2⟩).mono_of_mem_nhdsWithin hnhd
    have hcoordinates : ∀ {z : M × ℝ}, z.1 ∈ e.baseSet →
        Bcmm.repr
            (e ⟨z.1, (show Tensor0SSpace 1 I z.1 →L[ℝ] Tensor0SSpace 2 I z.1 from
              (connectionDifferenceSection (I := I) (g_fam z.2) q).toSection z.1) (om z.1)⟩).2 σ =
          ((show Tensor0SSpace 1 I z.1 →L[ℝ] Tensor0SSpace 2 I z.1 from
              connectionDifferenceFib (I := I) (g_fam z.2) q z.1) (om z.1))
            ![DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σ 0) z.1,
              DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σ 1) z.1] := by
      intro z hzbase
      rw [continuousMultilinearMap_basis_repr]
      have hcoe :
          (e ⟨z.1, (show Tensor0SSpace 1 I z.1 →L[ℝ] Tensor0SSpace 2 I z.1 from
            (connectionDifferenceSection (I := I) (g_fam z.2) q).toSection z.1) (om z.1)⟩).2 =
            (e.linearMapAt ℝ z.1)
              ((show Tensor0SSpace 1 I z.1 →L[ℝ] Tensor0SSpace 2 I z.1 from
                (connectionDifferenceSection (I := I) (g_fam z.2) q).toSection z.1) (om z.1)) :=
        (congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (e := e) hzbase) _).symm
      rw [hcoe]
      have happly := TensorMultilinear.tensor0SBundle_linearMapAt_apply_of_mem
        (I := I) α z.1 hzbase
        (Tensor0SSpace.toModel
          ((show Tensor0SSpace 1 I z.1 →L[ℝ] Tensor0SSpace 2 I z.1 from
            (connectionDifferenceSection (I := I) (g_fam z.2) q).toSection z.1) (om z.1)))
        (fun a => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (σ a))
      rw [Tensor0SSpace.toModel,
        (tensor0SSpaceContinuousLinearEquiv (I := I) 2 z.1).symm_apply_apply] at happly
      rw [happly]
      rw [connectionDifferenceSection_toSection]
      change Tensor0SSpace.eval
          ((connectionDifferenceFib (I := I) (g_fam z.2) q z.1) (om z.1))
            (fun a => (trivializationAt E (TangentSpace I) α).symmL ℝ z.1
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (σ a))) = _
      congr 1
      funext a
      fin_cases a <;> rfl
    refine hscalAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hnhd] with z hz
      have hzbaseT : z.1 ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
        rw [trivializationAt_baseSet_eq_chartAt_source (I := I)]
        exact hz.1
      have hzbase : z.1 ∈ e.baseSet := by
        rw [he]
        exact hzbaseT
      exact hcoordinates hzbase
    · exact hcoordinates hαbase
  have hcoordVec : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, (Fin 2 → Fin (Module.finrank ℝ E)) → ℝ) ∞
      (fun p : M × ℝ => fun σ : Fin 2 → Fin (Module.finrank ℝ E) =>
        Bcmm.repr
          (e ⟨p.1, (show Tensor0SSpace 1 I p.1 →L[ℝ] Tensor0SSpace 2 I p.1 from
            (connectionDifferenceSection (I := I) (g_fam p.2) q).toSection p.1) (om p.1)⟩).2 σ)
      ((Set.univ : Set M) ×ˢ D.regular) p₀ :=
    contMDiffWithinAt_pi_space.mpr (fun σ => hcoordEach σ)
  have hfinal : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Tensor0SModel 2 ℝ E) ∞
      (fun p : M × ℝ =>
        (e ⟨p.1, (show Tensor0SSpace 1 I p.1 →L[ℝ] Tensor0SSpace 2 I p.1 from
          (connectionDifferenceSection (I := I) (g_fam p.2) q).toSection p.1) (om p.1)⟩).2)
      ((Set.univ : Set M) ×ˢ D.regular) p₀ := by
    have hequiv :=
      (Bcmm.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap.contMDiffAt
        (x := Bcmm.equivFun
          (e ⟨p₀.1, (show Tensor0SSpace 1 I p₀.1 →L[ℝ] Tensor0SSpace 2 I p₀.1 from
            (connectionDifferenceSection (I := I) (g_fam p₀.2) q).toSection p₀.1)
              (om p₀.1)⟩).2)).comp_contMDiffWithinAt
        p₀ hcoordVec
    refine hequiv.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z _
      exact (Bcmm.equivFun.symm_apply_apply _).symm
    · exact (Bcmm.equivFun.symm_apply_apply _).symm
  exact hfinal

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem connectionDifference_joint
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (q : SmoothRiemannianMetric I M) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel 1 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel 1 2 ℝ E)
        (E := fun x : M => TensorRSSpace 1 2 I x) p.1
        ((connectionDifferenceSection (I := I) (g_fam p.2) q).toSection p.1))
      ((Set.univ : Set M) ×ˢ D.regular) := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel 1 ℝ E) (V₁ := fun x : M => Tensor0SSpace 1 I x)
    (F₂ := Tensor0SModel 2 ℝ E) (V₂ := fun x : M => Tensor0SSpace 2 I x)
    (φ := fun p : M × ℝ =>
      (show Tensor0SSpace 1 I p.1 →L[ℝ] Tensor0SSpace 2 I p.1 from
        (connectionDifferenceSection (I := I) (g_fam p.2) q).toSection p.1))
    (S := D.regular)
  intro om
  exact connectionDifference_app_joint (I := I) g_fam hG q om

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end

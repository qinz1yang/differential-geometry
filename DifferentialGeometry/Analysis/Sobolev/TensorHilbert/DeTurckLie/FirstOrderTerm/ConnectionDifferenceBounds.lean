module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.CometricRaise
public import DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.MetricComparisonStability
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.FirstOrderCoefficient
public import DifferentialGeometry.Analysis.Estimates.ProductBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.RadiusFree
public import DifferentialGeometry.Analysis.FunctionalAnalysis.TensorField.SymmetricPerturbationBound
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.TameEnvelope
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.MetricPrincipalDefect.Defs
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel.LoweredRepresentation
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.UnitModel
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.Linearization
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.EmptyNorm
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.Coefficient.PerOrderEnvelopes
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.LoweredCoefficient
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.LoweredTrilinear

open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame (coframeS coframeS_apply exists_tangent_orthonormalBasis_with_norm_sum)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (fiberNormSqComponent riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise_smul_left tensorInnerPointwise_smul_right)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Geometry.TensorField
    ContinuousLinearMap
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

def lieCorrectionZeroKappaField (g₁ gB : SmoothRiemannianMetric I M) :
    Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞ 3 :=
  letI := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
  ⟨fun x => metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ gB x,
    metricConnectionDifferenceLoweredFib_contMDiff (I := I) g₁ g₁ gB⟩


def lieCorrectionZeroKappa (g₀ g₁ gB : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 3 where
  toSection :=
    MixedSection.fromMultilinearSection (𝕜 := ℝ) (F := E) (IB := I)
      (E := (TangentSpace I : M → Type _)) ∞ (lieCorrectionZeroKappaField (I := I) (M := M) g₁ gB)
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma lieCorrectionZeroKappa_unitModel_apply (g₀ g₁ gB : SmoothRiemannianMetric I M) (x : M)
    (m : Fin 3 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ gB) x m =
      g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ gB x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) := by
  rw [Tensor.CovGrad.UnitModel.unitModel]
  rw [show (lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ gB).toSection x
      (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) =
      (MixedSection.eval₀ (F := E) (E := (TangentSpace I : M → Type _)) x).smulRight
          (lieCorrectionZeroKappaField (I := I) (M := M) g₁ gB x)
          (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))
      from rfl]
  rw [ContinuousLinearMap.smulRight_apply, MixedSection.eval₀_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]
  exact metricConnectionDifferenceLoweredFib_toModel (I := I) g₁ g₁ gB x m

end DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Contraction
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath (metricPerturbationPath convexPerturbation
  convexPerturbation_gFibreOpBound metricPerturbationPath_inner_of_mem Icc_subset_metricPerturbationPathDomain)
open DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism (g0FlatCLM metricComparisonDifferenceEndomorphism)
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert (metricComparisonEndomorphism metricComparisonEndomorphism_apply metricComparisonEndomorphism_eq_diff_add_id)
open DifferentialGeometry.Geometry.Metric (cotangentToDual_g0FlatCLM inverseMetricSharpFib_g0FlatCLM)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

theorem exists_fn_of_forall_exists_bounded (N : ℕ) (Q : ℕ → ℝ → Prop)
    (h : ∀ k, k ≤ N → ∃ c : ℝ, 0 ≤ c ∧ Q k c) :
    ∃ f : ℕ → ℝ, (∀ k, 0 ≤ f k) ∧ ∀ k, k ≤ N → Q k (f k) := by
  induction N with
  | zero =>
    obtain ⟨c, hc0, hc⟩ := h 0 le_rfl
    refine ⟨fun _ => c, fun _ => hc0, ?_⟩
    intro k hk
    rw [Nat.le_zero.mp hk]
    exact hc
  | succ N ih =>
    obtain ⟨f, hf0, hf⟩ := ih (fun k hk => h k (le_trans hk (Nat.le_succ N)))
    obtain ⟨c, hc0, hc⟩ := h (N + 1) le_rfl
    refine ⟨Function.update f (N + 1) c, ?_, ?_⟩
    · intro k
      by_cases hk : k = N + 1
      · rw [hk, Function.update_self]; exact hc0
      · rw [Function.update_of_ne hk]; exact hf0 k
    · intro k hk
      by_cases hkN : k = N + 1
      · rw [hkN, Function.update_self]; exact hc
      · rw [Function.update_of_ne hkN]
        exact hf k (by omega)

def lieFirstOrderSharpModel (g₁ : SmoothRiemannianMetric I M) (x : M)
    (k : Fin (Module.finrank ℝ E)) : TangentSpace I x :=
  CometricDoubleTrace.cometricLmodel (I := I) g₁ x
    (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E) ((Module.finBasis ℝ E).cDualBasis k))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem lieFirstOrder_cometric_collapse (g₁ : SmoothRiemannianMetric I M) (x : M)
    (w : TangentSpace I x) :
    ∑ k : Fin (Module.finrank ℝ E),
        g₁.inner x w
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((Module.finBasis ℝ E) k)) •
          lieFirstOrderSharpModel (I := I) g₁ x k = w := by
  classical
  refine DifferentialGeometry.Geometry.Connection.LeviCivita.Koszul.eq_of_inner_eq (I := I) g₁ (fun u => ?_)
  rw [show g₁.inner x (∑ k : Fin (Module.finrank ℝ E),
        g₁.inner x w
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((Module.finBasis ℝ E) k)) •
          lieFirstOrderSharpModel (I := I) g₁ x k) u =
      ∑ k : Fin (Module.finrank ℝ E),
        g₁.inner x w
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((Module.finBasis ℝ E) k)) *
        g₁.inner x (lieFirstOrderSharpModel (I := I) g₁ x k) u from by
    rw [map_sum, sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
    rfl]
  have hdual : ∀ k : Fin (Module.finrank ℝ E),
      g₁.inner x (lieFirstOrderSharpModel (I := I) g₁ x k) u =
        ((Module.finBasis ℝ E).cDualBasis k)
          (tangentSpaceModelContinuousLinearEquiv (I := I) x u) := fun k =>
    cometricLmodel_covectorOfCLM_inner (I := I) g₁ x ((Module.finBasis ℝ E).cDualBasis k) u
  rw [Finset.sum_congr rfl fun k _ => by rw [hdual k]]
  have hcd : ∀ k : Fin (Module.finrank ℝ E),
      ((Module.finBasis ℝ E).cDualBasis k)
          (tangentSpaceModelContinuousLinearEquiv (I := I) x u) =
        (Module.finBasis ℝ E).repr (tangentSpaceModelContinuousLinearEquiv (I := I) x u) k := by
    intro k
    rw [show ((Module.finBasis ℝ E).cDualBasis k : E →L[ℝ] ℝ)
        = LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).dualBasis k) from rfl,
      LinearMap.coe_toContinuousLinearMap']
    exact Module.Basis.dualBasis_apply (Module.finBasis ℝ E) k
      (tangentSpaceModelContinuousLinearEquiv (I := I) x u)
  rw [Finset.sum_congr rfl fun k _ => by rw [hcd k]]
  have hrepr : (u : TangentSpace I x) = ∑ k : Fin (Module.finrank ℝ E),
      (Module.finBasis ℝ E).repr (tangentSpaceModelContinuousLinearEquiv (I := I) x u) k •
        (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
          ((Module.finBasis ℝ E) k) := by
    apply (tangentSpaceModelContinuousLinearEquiv (I := I) x).injective
    simpa only [map_sum, map_smul, ContinuousLinearEquiv.apply_symm_apply] using
      ((Module.finBasis ℝ E).sum_repr
        (tangentSpaceModelContinuousLinearEquiv (I := I) x u)).symm
  conv_rhs => rw [hrepr]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  rw [smul_eq_mul, mul_comm]

def deTurckLieTraceCoeffPiece (g₀ g₁ : SmoothRiemannianMetric I M) (σ' : Equiv.Perm (Fin 4))
    (ρ : Equiv.Perm (Fin 3)) (Ψ : SmoothCcTensor g₀ 1 2) : SmoothCcTensor g₀ 3 2 :=
  DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 2
    (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 2
      (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ')
      (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3 (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 Ψ)))
    ρ

def lieFirstOrderTraceArg (g₁ : SmoothRiemannianMetric I M) (σ' : Equiv.Perm (Fin 4)) (x : M)
    (m : Fin 2 → TangentSpace I x) (k : Fin (Module.finrank ℝ E)) : Fin 4 → E :=
  (Fin.cons
    (tangentSpaceModelContinuousLinearEquiv (I := I) x
      (lieFirstOrderSharpModel (I := I) g₁ x k))
    (Fin.cons ((Module.finBasis ℝ E) k)
      (fun j : Fin 2 => tangentSpaceModelContinuousLinearEquiv (I := I) x (m j)))) ∘ σ'

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem lieFirstOrderTrace_toModel (g₁ : SmoothRiemannianMetric I M)
    (σ' : Equiv.Perm (Fin 4)) (x : M) (U : Tensor0SSpace 4 I x)
    (m : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.toModel (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieTraceFib (I := I) g₁ σ' x U)
        (fun j : Fin 2 => tangentSpaceModelContinuousLinearEquiv (I := I) x (m j)) =
      ∑ k : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel U (lieFirstOrderTraceArg (I := I) g₁ σ' x m k) := by
  classical
  rw [show Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieTraceFib (I := I) g₁ σ' x U =
      CometricDoubleTrace.cometricDoubleTraceFib (I := I) g₁ 2 x (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.domDomCongrFibPerm (I := I) σ' x U) from rfl]
  rw [cometricDoubleTraceFib_toModel]
  rw [Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.domDomCongrFibPerm_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel]
  rw [modelDoubleTrace_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem lieFirstOrder_slotExtend_twice_toModel (x : M)
    (P : Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x)
    (K : TangentSpace I x → TangentSpace I x → TangentSpace I x)
    (hP : ∀ (om : Tensor0SSpace 1 I x) (YZ : Fin 2 → TangentSpace I x),
      (P om) YZ = om (fun _ : Fin 1 => K (YZ 0) (YZ 1)))
    (D : Tensor0SSpace 3 I x) (w : Fin 4 → E) :
    Tensor0SSpace.toModel
        (OperatorField.Defs.Spectral.slotExtendPointwise (I := I) (M := M) 2 3 x
          (OperatorField.Defs.Spectral.slotExtendPointwise (I := I) (M := M) 1 2 x P) D) w =
      Tensor0SSpace.toModel D
        (Fin.cons (w 0) (Fin.cons (w 1) (fun _ : Fin 1 =>
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            (K ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 2))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 3)))))) := by
  let D₂ : Tensor0SSpace 2 I x :=
    (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x) D (w 0)
  let om : Tensor0SSpace 1 I x :=
    (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x) D₂ (w 1)
  let kE : E := tangentSpaceModelContinuousLinearEquiv (I := I) x
    (K ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 2))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 3)))
  calc Tensor0SSpace.toModel
        (OperatorField.Defs.Spectral.slotExtendPointwise (I := I) (M := M) 2 3 x
          (OperatorField.Defs.Spectral.slotExtendPointwise (I := I) (M := M) 1 2 x P) D) w
      = Tensor0SSpace.toModel
          (OperatorField.Defs.Spectral.slotExtendPointwise (I := I) (M := M) 2 3 x
            (OperatorField.Defs.Spectral.slotExtendPointwise (I := I) (M := M) 1 2 x P) D)
          (Fin.cons (w 0) (Matrix.vecTail w)) :=
        congrArg (Tensor0SSpace.toModel _) (Fin.cons_self_tail w).symm
    _ = Tensor0SSpace.toModel
          (OperatorField.Defs.Spectral.slotExtendPointwise (I := I) (M := M) 1 2 x P D₂)
          (Matrix.vecTail w) :=
        OperatorField.Basic.Spectral.slotExtendFib_apply_eval (I := I) (M := M) 2 3 x _ D (w 0) (Matrix.vecTail w)
    _ = Tensor0SSpace.toModel
          (OperatorField.Defs.Spectral.slotExtendPointwise (I := I) (M := M) 1 2 x P D₂)
          (Fin.cons (Matrix.vecTail w 0) (Matrix.vecTail (Matrix.vecTail w))) :=
        congrArg (Tensor0SSpace.toModel _) (Fin.cons_self_tail (Matrix.vecTail w)).symm
    _ = Tensor0SSpace.toModel (P om) (Matrix.vecTail (Matrix.vecTail w)) :=
        OperatorField.Basic.Spectral.slotExtendFib_apply_eval (I := I) (M := M) 1 2 x P D₂ (Matrix.vecTail w 0)
          (Matrix.vecTail (Matrix.vecTail w))
    _ = om (fun _ : Fin 1 =>
          K ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 2))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 3))) :=
        hP om (fun j : Fin 2 => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
          (Matrix.vecTail (Matrix.vecTail w) j))
    _ = Tensor0SSpace.toModel om (fun _ : Fin 1 => kE) := rfl
    _ = Tensor0SSpace.toModel D₂ (Fin.cons (w 1) (fun _ : Fin 1 => kE)) :=
        tensor0S_curry_apply_eval (I := I) (M := M) (n := 1) D₂ (w 1) (fun _ : Fin 1 => kE)
    _ = Tensor0SSpace.toModel D (Fin.cons (w 0) (Fin.cons (w 1) (fun _ : Fin 1 => kE))) :=
        tensor0S_curry_apply_eval (I := I) (M := M) (n := 2) D (w 0)
          (Fin.cons (w 1) (fun _ : Fin 1 => kE))

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem lieFirstOrderPiece_toModel (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ' : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) (Ψ : SmoothCcTensor g₀ 1 2)
    (K : ∀ y : M, TangentSpace I y → TangentSpace I y → TangentSpace I y) (x : M)
    (hΨ : ∀ (om : Tensor0SSpace 1 I x) (YZ : Fin 2 → TangentSpace I x),
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from Ψ.toSection x) om) YZ =
        om (fun _ : Fin 1 => K x (YZ 0) (YZ 1)))
    (D : Tensor0SSpace 3 I x) (m : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 2 I x from
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ σ' ρ Ψ).toSection x) D)
        (fun j : Fin 2 => tangentSpaceModelContinuousLinearEquiv (I := I) x (m j)) =
      ∑ k : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
          ((Fin.cons (lieFirstOrderTraceArg (I := I) g₁ σ' x m k 0)
            (Fin.cons (lieFirstOrderTraceArg (I := I) g₁ σ' x m k 1)
              (fun _ : Fin 1 =>
                tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (K x
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                      (lieFirstOrderTraceArg (I := I) g₁ σ' x m k 2))
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                      (lieFirstOrderTraceArg (I := I) g₁ σ' x m k 3)))))) ∘ ρ) := by
  classical
  set D' : Tensor0SSpace 3 I x :=
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
      (ContinuousMultilinearMap.domDomCongr ρ (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D))
    with hD'
  have happ : (show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 2 I x from
      (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ σ' ρ Ψ).toSection x) D =
      Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieTraceFib (I := I) g₁ σ' x
        (OperatorField.Defs.Spectral.slotExtendPointwise (I := I) (M := M) 2 3 x
          (OperatorField.Defs.Spectral.slotExtendPointwise (I := I) (M := M) 1 2 x
            (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from Ψ.toSection x)) D') := by
    rfl
  rw [happ]
  set U : Tensor0SSpace 4 I x :=
    OperatorField.Defs.Spectral.slotExtendPointwise (I := I) (M := M) 2 3 x
      (OperatorField.Defs.Spectral.slotExtendPointwise (I := I) (M := M) 1 2 x
        (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from Ψ.toSection x)) D' with hU
  have htr : Tensor0SSpace.toModel (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieTraceFib (I := I) g₁ σ' x U)
      (fun j : Fin 2 => tangentSpaceModelContinuousLinearEquiv (I := I) x (m j)) =
      ∑ k : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel U (lieFirstOrderTraceArg (I := I) g₁ σ' x m k) :=
    lieFirstOrderTrace_toModel (I := I) (M := M) g₁ σ' x U m
  rw [htr]
  refine Finset.sum_congr rfl fun k _ => ?_
  let w : Fin 4 → E := lieFirstOrderTraceArg (I := I) g₁ σ' x m k
  have hslot : Tensor0SSpace.toModel U w =
      Tensor0SSpace.toModel D'
        (Fin.cons (w 0) (Fin.cons (w 1) (fun _ : Fin 1 =>
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            (K x ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 2))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 3)))))) :=
    lieFirstOrder_slotExtend_twice_toModel (I := I) (M := M) x
      (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from Ψ.toSection x)
      (K x) hΨ D' w
  exact hslot.trans (by
    rw [hD', DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel,
      ContinuousMultilinearMap.domDomCongr_apply]
    rfl)

def deTurckLieFirstOrderBackgroundConnectionDifference (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 1 2 where
  toSection := (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g_bg).toSection
  hasCompactSupport := (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g_bg).hasCompactSupport

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
@[simp] theorem deTurckLieFirstOrderBackgroundConnectionDifference_toSection (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M) :
    (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ g_bg).toSection x =
      ConnectionDifference.connectionDifferenceFib (I := I) g₁ g_bg x := rfl

def deTurckLieFirstOrderBackgroundLoweredConnectionDifference (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 3 where
  toSection := (metricLoweredConnectionDifferenceCoefficient (I := I) g₁ g_bg).toSection
  hasCompactSupport := (metricLoweredConnectionDifferenceCoefficient (I := I) g₁ g_bg).hasCompactSupport

def deTurckLieFirstOrderBackgroundCoefficient (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 1 2 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2
    (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
      (domDomCongrSection (I := I) g₀ (⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩ :
        Equiv.Perm (Fin 3))
        (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)))
    (sharpFlatEndoCc (I := I) g₀ g₁)

def lieFirstOrderSigmaA : Equiv.Perm (Fin 4) := ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩

def lieFirstOrderSigmaASwap : Equiv.Perm (Fin 4) := ⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩

def lieFirstOrderSigmaD : Equiv.Perm (Fin 4) := ⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩

def lieFirstOrderSigmaDSwap : Equiv.Perm (Fin 4) := ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩

def lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation : Equiv.Perm (Fin 4) :=
  ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem lieFirstOrder_normSq_eq_integral (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (W : SmoothCcTensor g r s) :
    ‖W‖ ^ 2 = ∫ x, riemannianFiberNormSq (I := I) (M := M) g r s x (W.toSection x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  rw [SmoothCcTensor.norm_def (I := I) (M := M) W,
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g r s W]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem lieFirstOrder_normSq_iteratedCovGrad_domDom_eq (g : SmoothRiemannianMetric I M) {s : ℕ}
    (σ : Equiv.Perm (Fin s)) (S : SmoothCcTensor g 0 s) (i : ℕ) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g 0 s i (domDomCongrSection (I := I) g σ S)‖ ^ 2 =
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 s i S‖ ^ 2 := by
  rw [DifferentialGeometry.Analysis.Sobolev.lieFirstOrder_normSq_eq_integral, DifferentialGeometry.Analysis.Sobolev.lieFirstOrder_normSq_eq_integral]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g σ S i x

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem lieFirstOrder_normSq_iteratedCovGrad_raise_eq (g : SmoothRiemannianMetric I M) (s : ℕ)
    (W : SmoothCcTensor g 0 (s + 2)) (i : ℕ) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g 1 (s + 1) i
        (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g s W)‖ ^ 2 =
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 (s + 2) i W‖ ^ 2 := by
  rw [DifferentialGeometry.Analysis.Sobolev.lieFirstOrder_normSq_eq_integral, DifferentialGeometry.Analysis.Sobolev.lieFirstOrder_normSq_eq_integral]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq (I := I) (M := M) g s W i x

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem lieFirstOrder_riemannianFiberNormSq_deTurckLieTraceCoeff_toSection_eq (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ' : Equiv.Perm (Fin 4)) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
        ((Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ').toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
        ((Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g₀ g₁).toSection x) := by
  rw [deTurckLieTraceCoeff_eq_reindex_traceHessianCoeff (I := I) (M := M) g₀ g₁ σ'
      (Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm⁻¹ * σ') (traceHessianSlotPerm_inv_mul_apply σ'),
    DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots_toSection]
  exact Tensor.CovGrad.Permutation.riemannianFiberNormSq_reindexCoefficientInputSlotsFiber (I := I) (M := M) g₀ 4 2 x
    (Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm⁻¹ * σ')
    (show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
      (Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g₀ g₁).toSection x)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem lieFirstOrder_normSq_iteratedCovGrad_deTurckLieTraceCoeff_eq (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ' : Equiv.Perm (Fin 4)) (i : ℕ) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ')‖ ^ 2 =
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i (Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g₀ g₁)‖ ^ 2 := by
  rw [deTurckLieTraceCoeff_eq_reindex_traceHessianCoeff (I := I) (M := M) g₀ g₁ σ'
      (Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm⁻¹ * σ') (traceHessianSlotPerm_inv_mul_apply σ')]
  exact norm_sq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 4 2
    (Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g₀ g₁) (Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm⁻¹ * σ') i

omit [FiniteDimensional ℝ E] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem lieFirstOrder_gFibreOpBound_nonneg [Nonempty M] (g₀ : SmoothRiemannianMetric I M)
    (h : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) {δ : ℝ}
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ h δ) : 0 ≤ δ := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x₀, v ≠ 0 := by
    have hnontrivial : Nontrivial E :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (Nat.pos_of_ne_zero (NeZero.ne _))
    obtain ⟨e, he⟩ : ∃ e : E, e ≠ 0 :=
      (nontrivial_iff_exists_ne (0 : E)).mp hnontrivial
    refine ⟨(tangentSpaceModelContinuousLinearEquiv (I := I) x₀).symm e, ?_⟩
    intro hzero
    apply he
    have := congrArg (tangentSpaceModelContinuousLinearEquiv (I := I) x₀) hzero
    simpa only [ContinuousLinearEquiv.apply_symm_apply, map_zero] using this
  have hpos : 0 < g₀.inner x₀ v v := g₀.pos x₀ v hv
  have hbound := hδ x₀ v v
  have hsqrt_pos : 0 < Real.sqrt (g₀.inner x₀ v v) := Real.sqrt_pos.mpr hpos
  have habs_nn : 0 ≤ |h x₀ v v| := abs_nonneg _
  by_contra hδc
  have hδc' : δ < 0 := lt_of_not_ge hδc
  have hrhs_neg : δ * Real.sqrt (g₀.inner x₀ v v) * Real.sqrt (g₀.inner x₀ v v) < 0 := by
    have h1 : δ * Real.sqrt (g₀.inner x₀ v v) < 0 := mul_neg_of_neg_of_pos hδc' hsqrt_pos
    exact mul_neg_of_neg_of_pos h1 hsqrt_pos
  linarith [le_trans habs_nn hbound]

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem lieFirstOrder_convexPerturbation_ball (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2) {R : ℝ} (a : ℕ)
    (hTball : ∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R)
    (hT'ball : ∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∀ j : ℕ, j ≤ a + 2 →
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ≤ R := by
  intro j hj
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have h1ms : (0 : ℝ) ≤ 1 - s := by linarith [hs.2]
  have heq : CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)
      = (1 - s) • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
        + s • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T := by
    rw [show convexPerturbation (I := I) g₀ T T' s = (1 - s) • T' + s • T from rfl,
      iteratedCovGrad_add, iteratedCovGrad_smul, iteratedCovGrad_smul]
  rw [heq]
  have hx : CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T' ∈
      Metric.closedBall (0 : SmoothCcTensor g₀ 0 (2 + j)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hT'ball j hj
  have hy : CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T ∈
      Metric.closedBall (0 : SmoothCcTensor g₀ 0 (2 + j)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hTball j hj
  have hconv := convex_closedBall (0 : SmoothCcTensor g₀ 0 (2 + j)) R
  have hmem := hconv (x := CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T')
    hx (y := CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T) hy
    (a := 1 - s) (b := s) h1ms hs0 (by ring)
  simpa only [Metric.mem_closedBall, dist_zero_right] using hmem

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem lieFirstOrder_metricPerturbationPath_pack (g₀ : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_le : δ ≤ δ₀)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_le : δ' ≤ δ₀)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (∀ (y : M) (v w : TangentSpace I y),
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s).inner y v w =
          g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s) y v w) ∧
      DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
        (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s))
        ((1 - s) * δ' + s * δ) ∧
      (1 - s) * δ' + s * δ ≤ δ₀ := by
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have h1ms : (0 : ℝ) ≤ 1 - s := by linarith
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  have hδ'_lt : δ' < 1 := lt_of_le_of_lt hδ'_le hδ₀
  refine ⟨fun y v w =>
      metricPerturbationPath_inner_of_mem (I := I) g₀ T T' hδ hδ'
        (Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt hs) y v w,
    convexPerturbation_gFibreOpBound (I := I) (M := M) g₀ T T' hδ hδ' hs0 hs1, ?_⟩
  have e1 : (1 - s) * δ' ≤ (1 - s) * δ₀ := mul_le_mul_of_nonneg_left hδ'_le h1ms
  have e2 : s * δ ≤ s * δ₀ := mul_le_mul_of_nonneg_left hδ_le hs0
  have e3 : (1 - s) * δ₀ + s * δ₀ = δ₀ := by ring
  linarith [e1, e2, e3]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem lieFirstOrder_sharpFlat_decomp (g₀ g₁ : SmoothRiemannianMetric I M) :
    sharpFlatEndoCc (I := I) g₀ g₁ =
      Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) +
        Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) := by
  rw [DifferentialGeometry.Analysis.Spectral.sharpFlatEndoCc_eq_endoSlotZeroCcTensor (I := I) (M := M) g₀ g₁,
    Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.metricComparisonEndomorphismField_diff_split (I := I) (M := M) g₀ g₁,
    slotInsertEndoCc_add_local (I := I) (M := M) g₀ 0]

theorem lieFirstOrder_sharpFlat_bounds (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ : ℝ) (F : ℕ → ℝ), 0 ≤ Λ ∧ (∀ i, 0 ≤ F i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
            ((sharpFlatEndoCc (I := I) g₀ g₁).toSection x) ≤ Λ) ∧
        (∀ i : ℕ, i ≤ a →
          ∑ q ∈ Finset.range (i + 1),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q (sharpFlatEndoCc (I := I) g₀ g₁)‖ ^ 2 ≤ F i) := by
  classical
  obtain ⟨Cb, hCb_nn, hCb⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨Km, hKm_nn, hKm⟩ :=
    diagonalProductGrid_riemannianFiberNormSq_integral_ballUniform
      (I := I) (M := M) g₀ a ha_super hR
  set IdIns : SmoothCcTensor g₀ 1 1 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) with hIdIns_def
  obtain ⟨S0, hS0_nn, hS0⟩ :=
    Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 1 1 IdIns
  refine ⟨2 * Cb 0 + 2 * S0,
    fun i => ∑ q ∈ Finset.range (i + 1),
      (2 * (Cb q * Km q) + 2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q IdIns‖ ^ 2),
    by have := hCb_nn 0; linarith,
    fun i => Finset.sum_nonneg fun q _ => add_nonneg
      (mul_nonneg (by norm_num) (mul_nonneg (hCb_nn q) (hKm_nn q)))
      (mul_nonneg (by norm_num) (sq_nonneg _)), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hPball
  set DiffIns : SmoothCcTensor g₀ 1 1 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)
    with hDiffIns_def
  have hdecomp : sharpFlatEndoCc (I := I) g₀ g₁ = DiffIns + IdIns :=
    lieFirstOrder_sharpFlat_decomp (I := I) (M := M) g₀ g₁
  refine ⟨?_, ?_⟩
  · intro x
    have hsplit : riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
        ((sharpFlatEndoCc (I := I) g₀ g₁).toSection x) ≤
        2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x (DiffIns.toSection x) +
          2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x (IdIns.toSection x) := by
      rw [hdecomp]
      rw [show ((DiffIns + IdIns).toSection x) = DiffIns.toSection x + IdIns.toSection x from by
        rw [SmoothCcTensor.toSection_add]; rfl]
      exact riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 1 1 x _ _
    have hD0 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x (DiffIns.toSection x) ≤ Cb 0 := by
      have h2 := hCb g₁ P htie hδ_le hδ0 hδ 0 x
      simp only [CovariantGradient.iteratedCovGrad_zero] at h2
      have hgrid0 : (∑ n ∈ Finset.range (0 + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n 0,
          ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) = 1 := by
        simp
      rw [hgrid0, mul_one] at h2
      exact h2
    linarith [hsplit, hD0, hS0 x]
  · intro i hi
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_le : q ≤ a := by have := Finset.mem_range.mp hq; omega
    obtain ⟨hgi, hgb⟩ := hKm P hPball q hq_le
    have hDq : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q DiffIns‖ ^ 2 ≤ Cb q * Km q := by
      have hint : MeasureTheory.Integrable
          (fun x => Cb q *
            (∑ n ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n q,
              ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)))
          (riemannianVolumeMeasure (I := I) (M := M) g₀) := hgi.const_mul _
      have hkey := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀
        1 (1 + q) (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q DiffIns) _ hint
        (fun x => hCb g₁ P htie hδ_le hδ0 hδ q x)
      refine le_trans hkey ?_
      rw [MeasureTheory.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hgb (hCb_nn q)
    have htri : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q (sharpFlatEndoCc (I := I) g₀ g₁)‖ ≤
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q DiffIns‖ +
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q IdIns‖ := by
      rw [hdecomp, iteratedCovGrad_add]
      exact norm_add_le _ _
    nlinarith only [htri, hDq,
      norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q DiffIns),
      norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q IdIns),
      norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q (sharpFlatEndoCc (I := I) g₀ g₁)),
      sq_nonneg (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q DiffIns‖ -
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q IdIns‖)]

theorem lieFirstOrder_connectionDifference_bounds (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ : ℝ) (F : ℕ → ℝ), 0 ≤ Λ ∧ (∀ i, 0 ≤ F i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
            ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) ≤ Λ) ∧
        (∀ i : ℕ, i ≤ a →
          ∑ q ∈ Finset.range (i + 1),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 q (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)‖ ^ 2 ≤ F i) := by
  classical
  obtain ⟨ΛK, FK, hΛK_nn, hFK_nn, hK⟩ :=
    raisedKoszul_order0sup_jetL2_ballUniform (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨Λsf, Fsf, hΛsf_nn, hFsf_nn, hsf⟩ :=
    DifferentialGeometry.Analysis.Sobolev.lieFirstOrder_sharpFlat_bounds (I := I) (M := M) g₀ a ha_super hR hδ₀
  have h2A : ∀ k : ℕ, k ≤ a → ∃ c : ℝ, 0 ≤ c ∧
      ∀ (S : SmoothCcTensor g₀ 1 2) (T : SmoothCcTensor g₀ 1 1)
        (ΛS' ΛT' : ℝ), 0 ≤ ΛS' → 0 ≤ ΛT' →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x (S.toSection x) ≤ ΛS' ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x (T.toSection x) ≤ ΛT' ^ 2) →
        MeasureTheory.Integrable
            (fun x => ∑ n ∈ Finset.range (k + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n S).toSection x)
                * ∑ l ∈ Finset.range (k + 1 - n),
                    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
                      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l T).toSection x))
            (riemannianVolumeMeasure (I := I) (M := M) g₀) ∧
          (∫ x, (∑ n ∈ Finset.range (k + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n S).toSection x)
                * ∑ l ∈ Finset.range (k + 1 - n),
                    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
                      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l T).toSection x))
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
            c * (ΛT' ^ 2 * ∑ n ∈ Finset.range (k + 1),
                  ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n S‖ ^ 2
                + ΛS' ^ 2 * ∑ l ∈ Finset.range (k + 1),
                  ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l T‖ ^ 2) := by
    intro k _
    obtain ⟨C, hC_nn, hC⟩ :=
      exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
        (I := I) (M := M) g₀ 1 1 2 1 k
    exact ⟨C, hC_nn, fun S T ΛS' ΛT' h1 h2 h3 h4 => hC S T ΛS' ΛT' h1 h2 h3 h4⟩
  obtain ⟨C2, hC2_nn, hC2⟩ := exists_fn_of_forall_exists_bounded a _ h2A
  refine ⟨ΛK ^ 2 * Λsf,
    fun i => ∑ q ∈ Finset.range (i + 1),
      diagonalGridGrowthFactor (E := E) q * (C2 q * (Λsf * FK q + ΛK ^ 2 * Fsf q)),
    mul_nonneg (sq_nonneg _) hΛsf_nn,
    fun i => Finset.sum_nonneg fun q _ => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) q)
      (mul_nonneg (hC2_nn q) (add_nonneg (mul_nonneg hΛsf_nn (hFK_nn q))
        (mul_nonneg (sq_nonneg _) (hFsf_nn q)))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hPball
  obtain ⟨hKsup, hKsum⟩ := hK g₁ P hδ_le hδ htie hPball
  obtain ⟨hsfsup, hsfsum⟩ := hsf g₁ P htie hδ_le hδ0 hδ hPball
  have hid : ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀ =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2 (raisedKoszul (I := I) g₀ g₁)
        (sharpFlatEndoCc (I := I) g₀ g₁) :=
    connectionDifferenceSection_eq_operatorFieldComposition_raisedKoszul_sharpFlatEndoCc (I := I) (M := M) g₀ g₁
  refine ⟨?_, ?_⟩
  · intro x
    rw [hid, OperatorField.operatorFieldComposition_toSection]
    refine le_trans (OperatorField.riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 1 1 2 x
      (show TensorRSSpace 1 2 I x from (raisedKoszul (I := I) g₀ g₁).toSection x)
      (show TensorRSSpace 1 1 I x from (sharpFlatEndoCc (I := I) g₀ g₁).toSection x)) ?_
    exact mul_le_mul (hKsup x) (hsfsup x)
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 1 x _) (sq_nonneg ΛK)
  · intro i hi
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_le : q ≤ a := by have := Finset.mem_range.mp hq; omega
    have hsfsup' : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
        ((sharpFlatEndoCc (I := I) g₀ g₁).toSection x) ≤ (Real.sqrt Λsf) ^ 2 := by
      intro x
      rw [Real.sq_sqrt hΛsf_nn]
      exact hsfsup x
    obtain ⟨hgi, hgb⟩ := hC2 q hq_le (raisedKoszul (I := I) g₀ g₁)
      (sharpFlatEndoCc (I := I) g₀ g₁) ΛK (Real.sqrt Λsf) hΛK_nn (Real.sqrt_nonneg _)
      hKsup hsfsup'
    rw [hid]
    have hkey := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀
      1 (2 + q)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 q
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2 (raisedKoszul (I := I) g₀ g₁)
          (sharpFlatEndoCc (I := I) g₀ g₁)))
      (fun x => diagonalGridGrowthFactor (E := E) q *
        ∑ n ∈ Finset.range (q + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n (raisedKoszul (I := I) g₀ g₁)).toSection x)
            * ∑ l ∈ Finset.range (q + 1 - n),
                riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l
                    (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x))
      (hgi.const_mul (diagonalGridGrowthFactor (E := E) q))
      (fun x =>
        DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
        (I := I) (M := M) g₀ q 1 1 2 (raisedKoszul (I := I) g₀ g₁)
        (sharpFlatEndoCc (I := I) g₀ g₁) x)
    refine le_trans hkey ?_
    rw [MeasureTheory.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) q)
    refine le_trans hgb ?_
    refine mul_le_mul_of_nonneg_left ?_ (hC2_nn q)
    rw [Real.sq_sqrt hΛsf_nn]
    have e1 : Λsf * (∑ n ∈ Finset.range (q + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n (raisedKoszul (I := I) g₀ g₁)‖ ^ 2) ≤
        Λsf * FK q := mul_le_mul_of_nonneg_left (hKsum q hq_le) hΛsf_nn
    have e2 : ΛK ^ 2 * (∑ l ∈ Finset.range (q + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l (sharpFlatEndoCc (I := I) g₀ g₁)‖ ^ 2) ≤
        ΛK ^ 2 * Fsf q := mul_le_mul_of_nonneg_left (hsfsum q hq_le) (sq_nonneg ΛK)
    linarith [e1, e2]

def lieFirstOrderFixCd (g₀ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 1 2 where
  toSection := (ConnectionDifference.connectionDifferenceSection (I := I) g₀ g_bg).toSection
  hasCompactSupport := (ConnectionDifference.connectionDifferenceSection (I := I) g₀ g_bg).hasCompactSupport

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem lieFirstOrder_connectionDifferenceBackground_decomp (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ g_bg =
      ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀ + lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [show (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀ + lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg).toSection x =
      (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x +
        (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg).toSection x from by
    rw [SmoothCcTensor.toSection_add]; rfl]
  rw [deTurckLieFirstOrderBackgroundConnectionDifference_toSection, ConnectionDifference.connectionDifferenceSection_toSection,
    show (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg).toSection x =
      ConnectionDifference.connectionDifferenceFib (I := I) g₀ g_bg x from rfl]
  refine ContinuousLinearMap.ext (fun om => ?_)
  rw [show ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
      (ConnectionDifference.connectionDifferenceFib (I := I) g₁ g₀ x + ConnectionDifference.connectionDifferenceFib (I := I) g₀ g_bg x : TensorRSSpace 1 2 I x)) om) =
      (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        ConnectionDifference.connectionDifferenceFib (I := I) g₁ g₀ x) om +
      (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        ConnectionDifference.connectionDifferenceFib (I := I) g₀ g_bg x) om from rfl]
  apply ContinuousMultilinearMap.ext
  intro YZ
  change Tensor0SSpace.eval
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        ConnectionDifference.connectionDifferenceFib (I := I) g₁ g_bg x) om) YZ =
    Tensor0SSpace.eval
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
          ConnectionDifference.connectionDifferenceFib (I := I) g₁ g₀ x) om +
        (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
          ConnectionDifference.connectionDifferenceFib (I := I) g₀ g_bg x) om) YZ
  rw [Tensor0SSpace.eval_add, Tensor0SSpace.eval_eq, Tensor0SSpace.eval_eq,
    Tensor0SSpace.eval_eq]
  rw [ConnectionDifference.connectionDifferenceFib_apply_eval, ConnectionDifference.connectionDifferenceFib_apply_eval, ConnectionDifference.connectionDifferenceFib_apply_eval]
  rw [show DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x (YZ 0) (YZ 1) =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (YZ 0) (YZ 1) +
        DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₀ g_bg x (YZ 0) (YZ 1) from
    DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_cocycle (I := I) g₀ g₁ g_bg x (YZ 0) (YZ 1)]
  exact ConnectionDifference.tensor0SOne_apply_add (I := I) (M := M) x om _ _

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem lieFirstOrder_normSq_iteratedCovGrad_add_le (g : SmoothRiemannianMetric I M) (r s q : ℕ)
    (A B : SmoothCcTensor g r s) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g r s q (A + B)‖ ^ 2 ≤
      2 * ‖CovariantGradient.iteratedCovGrad (I := I) g r s q A‖ ^ 2 +
        2 * ‖CovariantGradient.iteratedCovGrad (I := I) g r s q B‖ ^ 2 := by
  have htri : ‖CovariantGradient.iteratedCovGrad (I := I) g r s q (A + B)‖ ≤
      ‖CovariantGradient.iteratedCovGrad (I := I) g r s q A‖ + ‖CovariantGradient.iteratedCovGrad (I := I) g r s q B‖ := by
    rw [iteratedCovGrad_add]
    exact norm_add_le _ _
  nlinarith [htri, norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g r s q (A + B)),
    norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g r s q A),
    norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g r s q B),
    sq_nonneg (‖CovariantGradient.iteratedCovGrad (I := I) g r s q A‖ - ‖CovariantGradient.iteratedCovGrad (I := I) g r s q B‖)]

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem lieFirstOrder_riemannianFiberNormSq_iteratedCovGrad_sE2_le (g₀ : SmoothRiemannianMetric I M)
    (Ψ : SmoothCcTensor g₀ 1 2) (l : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 Ψ))).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l Ψ).toSection x) := by
  have houter := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 2 3
    (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 Ψ) l x
  have hinner := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 2 Ψ l x
  have hfr : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
  calc riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 Ψ))).toSection x)
      ≤ (Module.finrank ℝ E : ℝ) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 3 l
              (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 Ψ)).toSection x) := houter
    _ ≤ (Module.finrank ℝ E : ℝ) *
          ((Module.finrank ℝ E : ℝ) *
            riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l Ψ).toSection x)) :=
        mul_le_mul_of_nonneg_left hinner hfr
    _ = (Module.finrank ℝ E : ℝ) ^ 2 *
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l Ψ).toSection x) := by ring

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem lieFirstOrder_riemannianFiberNormSq_sE2_zero_le (g₀ : SmoothRiemannianMetric I M)
    (Ψ : SmoothCcTensor g₀ 1 2) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
        ((OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 Ψ)).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x (Ψ.toSection x) := by
  have h := lieFirstOrder_riemannianFiberNormSq_iteratedCovGrad_sE2_le (I := I) (M := M) g₀ Ψ 0 x
  simpa only [CovariantGradient.iteratedCovGrad_zero] using h

omit [I.Boundaryless] in
theorem lieFirstOrder_normSq_iteratedCovGrad_sE2_le (g₀ : SmoothRiemannianMetric I M)
    (Ψ : SmoothCcTensor g₀ 1 2) (l : ℕ) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3 (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 Ψ))‖ ^ 2 ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l Ψ‖ ^ 2 := by
  rw [DifferentialGeometry.Analysis.Sobolev.lieFirstOrder_normSq_eq_integral, DifferentialGeometry.Analysis.Sobolev.lieFirstOrder_normSq_eq_integral]
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_mono ?_ ?_ (fun x => lieFirstOrder_riemannianFiberNormSq_iteratedCovGrad_sE2_le
    (I := I) (M := M) g₀ Ψ l x)
  · exact Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 3 (4 + l)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3 (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 Ψ)))
  · exact (Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 1 (2 + l)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l Ψ)).const_mul _

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem lieFirstOrder_piece_riemannianFiberNormSq_le (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ' : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) (Ψ : SmoothCcTensor g₀ 1 2) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x
        ((deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ σ' ρ Ψ).toSection x) ≤
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
          ((Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ').toSection x) *
        ((Module.finrank ℝ E : ℝ) ^ 2 *
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x (Ψ.toSection x)) := by
  have hdef : deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ σ' ρ Ψ =
      DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 2
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 2
          (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ')
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3 (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 Ψ)))
        ρ := rfl
  rw [hdef, DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots_toSection]
  rw [Tensor.CovGrad.Permutation.riemannianFiberNormSq_reindexCoefficientInputSlotsFiber (I := I) (M := M) g₀ 3 2 x ρ
    (show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 2 I x from
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 2
        (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ')
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3 (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 Ψ))).toSection x)]
  rw [OperatorField.operatorFieldComposition_toSection]
  refine le_trans (OperatorField.riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 3 4 2 x
    (show TensorRSSpace 4 2 I x from
      (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ').toSection x)
    (show TensorRSSpace 3 4 I x from
      (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 Ψ)).toSection x)) ?_
  refine mul_le_mul_of_nonneg_left ?_ (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 4 2 x _)
  exact lieFirstOrder_riemannianFiberNormSq_sE2_zero_le (I := I) (M := M) g₀ Ψ x

omit [I.Boundaryless] in
theorem lieFirstOrder_piece_normSq_le (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ' : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) (Ψ : SmoothCcTensor g₀ 1 2)
    (i : ℕ) (C2i ΛS ΛT FSi FTi : ℝ) (hC2i : 0 ≤ C2i)
    (hFS : ∑ n ∈ Finset.range (i + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
        (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ')‖ ^ 2 ≤ FSi)
    (hFT : ∑ l ∈ Finset.range (i + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 Ψ))‖ ^ 2 ≤ FTi)
    (htwo : MeasureTheory.Integrable
        (fun x => ∑ n ∈ Finset.range (i + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
                (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ')).toSection x)
            * ∑ l ∈ Finset.range (i + 1 - n),
                riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
                    (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
                      (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 Ψ))).toSection x))
        (riemannianVolumeMeasure (I := I) (M := M) g₀) ∧
      (∫ x, (∑ n ∈ Finset.range (i + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
                (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ')).toSection x)
            * ∑ l ∈ Finset.range (i + 1 - n),
                riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
                    (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
                      (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 Ψ))).toSection x))
          ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
        C2i * (ΛT ^ 2 * ∑ n ∈ Finset.range (i + 1),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
                (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ')‖ ^ 2
            + ΛS ^ 2 * ∑ l ∈ Finset.range (i + 1),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
                (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
                  (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 Ψ))‖ ^ 2)) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ σ' ρ Ψ)‖ ^
      2 ≤
      diagonalGridGrowthFactor (E := E) i * (C2i * (ΛT ^ 2 * FSi + ΛS ^ 2 * FTi)) := by
  obtain ⟨hgi, hgb⟩ := htwo
  have hdef : deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ σ' ρ Ψ =
      DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 2
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 2
          (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ')
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3 (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 Ψ)))
        ρ := rfl
  rw [hdef, norm_sq_iteratedCovGrad_reindexCoefficientInputSlots_eq]
  have hkey := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 3 (2 + i)
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 2
        (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ')
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3 (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 Ψ))))
    (fun x => diagonalGridGrowthFactor (E := E) i *
      ∑ n ∈ Finset.range (i + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
              (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ')).toSection x)
          * ∑ l ∈ Finset.range (i + 1 - n),
              riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
                  (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
                    (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 Ψ))).toSection x))
    (hgi.const_mul (diagonalGridGrowthFactor (E := E) i))
    (fun x =>
      DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
      (I := I) (M := M) g₀ i 3 4 2 (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ')
      (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3 (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 Ψ)) x)
  refine le_trans hkey ?_
  rw [MeasureTheory.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) i)
  refine le_trans hgb ?_
  refine mul_le_mul_of_nonneg_left ?_ hC2i
  have e1 := mul_le_mul_of_nonneg_left hFS (sq_nonneg ΛT)
  have e2 := mul_le_mul_of_nonneg_left hFT (sq_nonneg ΛS)
  linarith [e1, e2]

omit [BoundarylessManifold I M] in
theorem lieFirstOrder_twoTerm_top_fn (g₀ : SmoothRiemannianMetric I M) (a : ℕ) :
    ∃ C2 : ℕ → ℝ, (∀ k, 0 ≤ C2 k) ∧ ∀ k, k ≤ a →
      ∀ (S : SmoothCcTensor g₀ 4 2) (T : SmoothCcTensor g₀ 3 4)
        (ΛS ΛT : ℝ), 0 ≤ ΛS → 0 ≤ ΛT →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (S.toSection x) ≤ ΛS ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x (T.toSection x) ≤ ΛT ^ 2) →
        MeasureTheory.Integrable
            (fun x => ∑ n ∈ Finset.range (k + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n S).toSection x)
                * ∑ l ∈ Finset.range (k + 1 - n),
                    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
                      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l T).toSection x))
            (riemannianVolumeMeasure (I := I) (M := M) g₀) ∧
          (∫ x, (∑ n ∈ Finset.range (k + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n S).toSection x)
                * ∑ l ∈ Finset.range (k + 1 - n),
                    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
                      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l T).toSection x))
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
            C2 k * (ΛT ^ 2 * ∑ n ∈ Finset.range (k + 1),
                  ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n S‖ ^ 2
                + ΛS ^ 2 * ∑ l ∈ Finset.range (k + 1),
                  ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l T‖ ^ 2) := by
  have h2A : ∀ k : ℕ, k ≤ a → ∃ c : ℝ, 0 ≤ c ∧
      ∀ (S : SmoothCcTensor g₀ 4 2) (T : SmoothCcTensor g₀ 3 4)
        (ΛS ΛT : ℝ), 0 ≤ ΛS → 0 ≤ ΛT →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (S.toSection x) ≤ ΛS ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x (T.toSection x) ≤ ΛT ^ 2) →
        MeasureTheory.Integrable
            (fun x => ∑ n ∈ Finset.range (k + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n S).toSection x)
                * ∑ l ∈ Finset.range (k + 1 - n),
                    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
                      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l T).toSection x))
            (riemannianVolumeMeasure (I := I) (M := M) g₀) ∧
          (∫ x, (∑ n ∈ Finset.range (k + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n S).toSection x)
                * ∑ l ∈ Finset.range (k + 1 - n),
                    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
                      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l T).toSection x))
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
            c * (ΛT ^ 2 * ∑ n ∈ Finset.range (k + 1),
                  ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n S‖ ^ 2
                + ΛS ^ 2 * ∑ l ∈ Finset.range (k + 1),
                  ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l T‖ ^ 2) := by
    intro k _
    obtain ⟨C, hC_nn, hC⟩ :=
      exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
        (I := I) (M := M) g₀ 4 3 2 4 k
    exact ⟨C, hC_nn, fun S T ΛS ΛT h1 h2 h3 h4 => hC S T ΛS ΛT h1 h2 h3 h4⟩
  obtain ⟨C2, hC2_nn, hC2⟩ := exists_fn_of_forall_exists_bounded a _ h2A
  exact ⟨C2, hC2_nn, hC2⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma lieFirstOrder_normSq_iteratedCovGrad_ccTensor02Symm_le (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (j : ℕ) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T)‖ ^ 2 ≤
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 := by
  rw [DifferentialGeometry.Analysis.Sobolev.lieFirstOrder_normSq_eq_integral, DifferentialGeometry.Analysis.Sobolev.lieFirstOrder_normSq_eq_integral]
  refine MeasureTheory.integral_mono ?_ ?_
    (fun x => Spectral.riemannianFiberNormSq_iteratedCovGrad_ccTensor02Symm_le (I := I) (M := M) g₀ T j x)
  · exact Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 0 (2 + j)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T))
  · exact Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 0 (2 + j)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T)


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] in
private theorem unit_sub
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (S T : SmoothCcTensor g 0 s) (x : M) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g s (S - T) x =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g s S x -
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g s T x := by
  rw [Tensor.CovGrad.UnitModel.unitModel, Tensor.CovGrad.UnitModel.unitModel, Tensor.CovGrad.UnitModel.unitModel]
  have hsec : (S - T).toSection x = S.toSection x - T.toSection x := by
    rw [SmoothCcTensor.toSection_sub]
    rfl
  rw [show ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        (S - T).toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        S.toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) -
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        T.toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) from by
        rw [hsec]
        rfl]
  rw [Tensor0SSpace.toModel_sub]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [SigmaCompactSpace M] in
private theorem conn_self_zero
    (g : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) :
    DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g g x u v = 0 := by
  have h := DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_cocycle (I := I) g g g x u v
  have h' : DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g g x u v +
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g g x u v =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g g x u v + 0 := by
    rw [add_zero]
    exact h.symm
  exact add_left_cancel h'

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [SigmaCompactSpace M] in
private theorem conn_antisymm
    (gA gB : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) :
    DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x u v =
      -DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gB gA x u v := by
  have h := DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_cocycle (I := I) gB gA gA x u v
  rw [conn_self_zero (I := I) (M := M) gA x u v] at h
  exact eq_neg_of_add_eq_zero_left h.symm

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem lie_kappa_unit
    (g₀ g₁ gB : SmoothRiemannianMetric I M)
    (x : M) (m : Fin 3 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3
        (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ gB) x m =
      g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gB g₁ x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) := by
  rw [Tensor.CovGrad.UnitModel.unitModel]
  change Tensor0SSpace.toModel
      (((deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ gB).toSection x)
        (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) m = _
  rw [show ((deTurckLieFirstOrderBackgroundLoweredConnectionDifference
      (I := I) (M := M) g₀ g₁ gB).toSection x)
      (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) =
      (MixedSection.eval₀ (F := E)
        (E := (TangentSpace I : M → Type _)) x).smulRight
          (metricLoweredConnectionDifferenceField (I := I) g₁ gB x)
          (ContinuousMultilinearMap.constOfIsEmpty ℝ
            (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ)) from rfl]
  rw [ContinuousLinearMap.smulRight_apply, MixedSection.eval₀_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]
  change Tensor0SSpace.toModel
      (metricConnectionDifferenceLoweredFib (I := I) g₁ gB g₁ x) m = _
  exact metricConnectionDifferenceLoweredFib_toModel (I := I) g₁ gB g₁ x m

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem deTurckLieFirstOrderBackgroundLoweredConnectionDifference_eq_neg_lieCorrectionZeroKappa
    (g₀ g₁ gB : SmoothRiemannianMetric I M) :
    deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ gB =
      -(TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ gB) := by
  rw [show -(TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ gB) =
      TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ gB -
        (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ gB +
          TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ gB) from by abel]
  apply smoothCcTensor_ext_of_unitModel (I := I) (M := M) g₀
  intro x
  apply ContinuousMultilinearMap.ext
  intro m
  rw [unit_sub (I := I) (M := M) g₀ 3, DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_add (I := I) (M := M) g₀ 3]
  rw [sub_apply, add_apply]
  rw [lie_kappa_unit (I := I) (M := M) g₀ g₁ gB x m,
    TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa_unitModel_apply (I := I) (M := M) g₀ g₁ gB x m]
  rw [conn_antisymm (I := I) (M := M) gB g₁ x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)),
    map_neg, neg_apply]
  ring
section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem raise_sub
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (A B : SmoothCcTensor g 0 (s + 2)) :
    Tensor.cometricRaiseSlot0Field (I := I) (M := M) g s (A - B) =
      Tensor.cometricRaiseSlot0Field (I := I) (M := M) g s A -
        Tensor.cometricRaiseSlot0Field (I := I) (M := M) g s B := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [show
      (Tensor.cometricRaiseSlot0Field (I := I) (M := M) g s A -
        Tensor.cometricRaiseSlot0Field (I := I) (M := M) g s B).toSection x =
      (Tensor.cometricRaiseSlot0Field (I := I) (M := M) g s A).toSection x -
        (Tensor.cometricRaiseSlot0Field (I := I) (M := M) g s B).toSection x from by
    rw [SmoothCcTensor.toSection_sub]
    rfl]
  rw [Tensor.cometricRaiseSlot0Field_toSection,
    Tensor.cometricRaiseSlot0Field_toSection,
    Tensor.cometricRaiseSlot0Field_toSection]
  rw [show
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from
        (A - B).toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from
        A.toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) -
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from
        B.toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) from by
    rw [SmoothCcTensor.toSection_sub]
    rfl]
  exact ContinuousLinearMap.map_sub _ _ _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem reindex_sub_c1
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (A B : SmoothCcTensor g r s) (ρ : Equiv.Perm (Fin r)) :
    Tensor.reindexCoefficientInputSlots (I := I) (M := M) g r s (A - B) ρ =
      Tensor.reindexCoefficientInputSlots (I := I) (M := M) g r s A ρ -
        Tensor.reindexCoefficientInputSlots (I := I) (M := M) g r s B ρ := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    Tensor.reindexCoefficientInputSlots_toSection, Tensor.reindexCoefficientInputSlots_toSection,
    Tensor.reindexCoefficientInputSlots_toSection, SmoothCcTensor.toSection_sub,
    ContMDiffSection.coe_sub, Pi.sub_apply]
  apply ContinuousLinearMap.ext
  intro D
  rw [sub_apply, Tensor.reindexCoefficientInputSlotsFiber_apply,
    Tensor.reindexCoefficientInputSlotsFiber_apply, Tensor.reindexCoefficientInputSlotsFiber_apply,
    sub_apply]

theorem wXi_h2_low
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (metricLoweredConnectionDifference (I := I) (M := M) g gm g) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 3 P) := by
  classical
  let Λ₀ : ℝ := (Module.finrank ℝ E : ℝ) * δ₀
  have hΛ₀0 : 0 ≤ Λ₀ :=
    mul_nonneg (Nat.cast_nonneg _) hδ₀0
  obtain ⟨Flow, hFlow0, hFlow⟩ :=
    metricLoweredConnectionDifference_lowOrder_iteratedCovGrad_norm_sq_le
      (I := I) (M := M) g g
      (2 * Module.finrank ℝ E + 10) hδ₀ hΛ₀0
  refine ⟨Flow 2, hFlow0 2, ?_⟩
  intro gm P hP htie δ hδ_le hδ0 hδ
  have hsymm : SectionDifference.ccTensor02Symm (I := I) (M := M) g P = P :=
    DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_eq_self (I := I) (M := M) g P hP
  have hsup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (P.toSection x) ≤ Λ₀ ^ 2 := by
    intro x
    rw [← hsymm]
    exact FunctionalAnalysis.TensorField.riemannianFiberNormSq_ccTensor02Symm_zero_le_fibreSmall
      (I := I) (M := M) g hδ₀0 P hδ_le hδ0 hδ x
  simpa only [covariantJetNormSq, Nat.reduceAdd] using
    hFlow gm P htie hδ_le hδ0 hδ hsup 2 (by omega)

end

end DifferentialGeometry.Analysis.Sobolev

end

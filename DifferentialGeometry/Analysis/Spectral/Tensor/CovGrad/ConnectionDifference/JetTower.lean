module

public import DifferentialGeometry.Geometry.Connection.CotangentCovariantDerivative
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Permutation.SymmetrizedSectionBound
public import DifferentialGeometry.Geometry.Connection.ConnectionDifference.CovariantDerivative
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.FiberNormJets
public import Mathlib.RingTheory.RegularLocalRing.Defs
import all DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.Riemannian
import all DifferentialGeometry.Geometry.TensorField.Defs
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Nat
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Monoid.Canonical.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Geometry.Manifold.VectorBundle.Hom
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.DedekindDomain.Basic
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.RegularLocalRing.Defs
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.VectorBundle.Constructions

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Geometry.Connection.Realization DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle (contMDiffAt_section_apply contMDiff_section_apply)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]


local instance JetTower.tensorRSRiemannianNormedAddCommGroup
    (r s : ℕ)
    [h : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b)] (b : M) :
    NormedAddCommGroup (TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
theorem g0FlatField_contMDiff (g₀ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel 1 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] Tensor0SModel 1 ℝ E)
        (E := fun z : M => TangentSpace I z →L[ℝ] Tensor0SSpace 1 I z) x
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x)) := by
  classical
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := E) (V₁ := fun z : M => TangentSpace I z)
    (F₂ := Tensor0SModel 1 ℝ E) (V₂ := fun z : M => Tensor0SSpace 1 I z)
    (φ := fun x : M => DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x)
  intro Z
  let := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 1
  refine (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
      (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
      (fun x : M => (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (Z x) :
        Bundle.continuousMultilinearMap ℝ 1 E (TangentSpace I) x))).mpr ?_
  intro σ x₀
  set b := Module.finBasis ℝ E with hb
  set e₁ := trivializationAt E (TangentSpace I : M → Type _) x₀ with he₁def
  have he₁ : x₀ ∈ e₁.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hframe := e₁.isLocalFrameOn_localFrame_baseSet I (⊤ : ℕ∞) b
  obtain ⟨Y, hY⟩ := hframe.exists_contMDiffSection_eqOn_nhd e₁.open_baseSet he₁
  have hscalar : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun x : M => g₀.inner x (Z x) (Y (σ 0) x)) x₀ := by
    have h_total : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun b : M => (⟨b, g₀.inner b (Z b) (Y (σ 0) b)⟩ :
          TotalSpace ℝ (Bundle.Trivial M ℝ))) x₀ :=
      (ContMDiffOn.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ) (b := id)
        g₀.contMDiff.contMDiffOn Z.contMDiff.contMDiffOn
        (Y (σ 0)).contMDiff.contMDiffOn x₀ (mem_univ x₀)).contMDiffAt univ_mem
    rw [Bundle.contMDiffAt_totalSpace_iff] at h_total
    exact h_total.2
  refine hscalar.congr_of_eventuallyEq ?_
  have h_base₁ : ∀ᶠ x in 𝓝 x₀, x ∈ e₁.baseSet := e₁.open_baseSet.mem_nhds he₁
  filter_upwards [h_base₁, hY] with x hx₁ hYx
  rw [continuousMultilinearMap_basis_repr]
  have hframe0 : e₁.symmL ℝ x (b (σ 0)) = (Y (σ 0)) x := by
    rw [hYx (σ 0), Trivialization.localFrame_apply_of_mem_baseSet (hx := hx₁)]
    unfold Bundle.Trivialization.basisAt
    rw [Module.Basis.map_apply]
    exact (congrFun (e₁.symm_continuousLinearEquivAt_eq hx₁) (b (σ 0))).symm
  change (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (Z x)) (fun j : Fin 1 => e₁.symmL ℝ x (b (σ j))) = _
  rw [show (fun j : Fin 1 => e₁.symmL ℝ x (b (σ j))) = (fun _ : Fin 1 => e₁.symmL ℝ x (b (σ 0)))
    from by
    funext j; fin_cases j; rfl]
  rw [hframe0]
  rw [DifferentialGeometry.Geometry.Metric.g0FlatCLM_apply, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem sharpFlatEndoCcFib_contMDiff (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E →L[ℝ] Tensor0SModel 1 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel 1 ℝ E →L[ℝ] Tensor0SModel 1 ℝ E)
        (E := fun z : M => Tensor0SSpace 1 I z →L[ℝ] Tensor0SSpace 1 I z) x
        ((DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x).comp (inverseMetricSharpFib (I := I) g₁ x))) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SModel 1 ℝ E) (V₁ := fun z : M => Tensor0SSpace 1 I z)
    (F₂ := Tensor0SModel 1 ℝ E) (V₂ := fun z : M => Tensor0SSpace 1 I z)
    (φ := fun x : M => (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x).comp (inverseMetricSharpFib (I := I) g₁ x))
  intro Y
  have hsharpY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) x
        (inverseMetricSharpFib (I := I) g₁ x (Y x))) :=
    ContMDiff.clm_bundle_apply (b := id)
      (inverseMetricSharpField_contMDiff (I := I) g₁) Y.contMDiff
  have hflatsharpY : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel 1 ℝ E)
        (E := fun z : M => Tensor0SSpace 1 I z) x
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (inverseMetricSharpFib (I := I) g₁ x (Y x)))) :=
    ContMDiff.clm_bundle_apply (b := id)
      (g0FlatField_contMDiff (I := I) g₀) hsharpY
  refine hflatsharpY.congr (fun x => ?_)
  rfl

def sharpFlatEndoCc (g₀ g₁ : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 1 1 where
  toSection :=
    { toFun := fun x : M => TensorRSSpace.ofCLM
        ((DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x).comp (inverseMetricSharpFib (I := I) g₁ x))
      contMDiff_toFun := sharpFlatEndoCcFib_contMDiff (I := I) g₀ g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
@[simp] lemma sharpFlatEndoCc_toSection (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (sharpFlatEndoCc (I := I) g₀ g₁).toSection x =
      TensorRSSpace.ofCLM
        ((DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x).comp (inverseMetricSharpFib (I := I) g₁ x)) := rfl

def sharpFlatRaiseEndo (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  (inverseMetricSharpFib (I := I) g₀ x).comp (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₁ x)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma sharpFlatRaiseEndo_apply (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) :
    sharpFlatRaiseEndo (I := I) g₀ g₁ x v =
      inverseMetricSharpFib (I := I) g₀ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₁ x v) := rfl

@[irreducible] def raisedKoszulVec (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (a b : TangentSpace I x) : TangentSpace I x :=
  sharpFlatRaiseEndo (I := I) g₀ g₁ x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x a b)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma raisedKoszulVec_apply (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (a b : TangentSpace I x) :
    raisedKoszulVec (I := I) g₀ g₁ x a b =
      inverseMetricSharpFib (I := I) g₀ x
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₁ x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x a b)) := by
  unfold raisedKoszulVec; rfl

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
lemma raisedKoszulVec_continuous₂ (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    Continuous (fun p : TangentSpace I x × TangentSpace I x =>
      raisedKoszulVec (I := I) g₀ g₁ x p.1 p.2) := by
  have hcd : Continuous (fun p : TangentSpace I x × TangentSpace I x =>
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p.1 p.2) :=
    (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x).continuous₂
  have heq : (fun p : TangentSpace I x × TangentSpace I x =>
      raisedKoszulVec (I := I) g₀ g₁ x p.1 p.2) =
      (fun p : TangentSpace I x × TangentSpace I x =>
        sharpFlatRaiseEndo (I := I) g₀ g₁ x
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p.1 p.2)) := by
    funext p; rw [raisedKoszulVec_apply]; rfl
  rw [heq]
  exact (sharpFlatRaiseEndo (I := I) g₀ g₁ x).continuous.comp hcd

def raisedKoszulPairing (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (om : Tensor0SSpace 1 I x) : Tensor0SSpace 2 I x :=
  (show ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace I x) ℝ from
    { toFun := fun YZ => om (fun _ : Fin 1 => raisedKoszulVec (I := I) g₀ g₁ x (YZ 0) (YZ 1))
      map_update_add' := by
        have hne10 : (1 : Fin 2) ≠ 0 := by decide
        have hne01 : (0 : Fin 2) ≠ 1 := by decide
        intro _ YZ i Y Y'
        fin_cases i <;>
          · simp only [Fin.isValue, Fin.mk_zero, Fin.mk_one, Function.update_self,
              Function.update_of_ne, ne_eq, hne10, hne01, not_false_eq_true,
              raisedKoszulVec_apply, add_apply, map_add]
            rw [ConnectionDifference.tensor0SOne_apply_add (I := I) x om]
      map_update_smul' := by
        simp only [RingHom.id_apply]
        have hne10 : (1 : Fin 2) ≠ 0 := by decide
        have hne01 : (0 : Fin 2) ≠ 1 := by decide
        intro _ YZ i c Y
        fin_cases i <;>
          · simp only [Fin.isValue, Fin.mk_zero, Fin.mk_one, Function.update_self,
              Function.update_of_ne, ne_eq, hne10, hne01, not_false_eq_true,
              raisedKoszulVec_apply, smul_apply, map_smul]
            rw [ConnectionDifference.tensor0SOne_apply_smul (I := I) x om]
      cont := by
        have hpair : Continuous (fun YZ : Fin 2 → TangentSpace I x => (YZ 0, YZ 1)) :=
          (continuous_apply 0).prodMk (continuous_apply 1)
        have hbil : Continuous (fun YZ : Fin 2 → TangentSpace I x =>
            raisedKoszulVec (I := I) g₀ g₁ x (YZ 0) (YZ 1)) :=
          (raisedKoszulVec_continuous₂ (I := I) g₀ g₁ x).comp hpair
        exact ((ContinuousMultilinearMap.coe_continuous
          (om : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => TangentSpace I x) ℝ)).comp
          (continuous_pi (fun _ => hbil))) } : Tensor0SSpace 2 I x)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma raisedKoszulPairing_apply (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (om : Tensor0SSpace 1 I x) (YZ : Fin 2 → TangentSpace I x) :
    (raisedKoszulPairing (I := I) g₀ g₁ x om) YZ =
      om (fun _ : Fin 1 => raisedKoszulVec (I := I) g₀ g₁ x (YZ 0) (YZ 1)) := rfl

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
lemma raisedKoszulPairing_add (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (om om' : Tensor0SSpace 1 I x) :
    raisedKoszulPairing (I := I) g₀ g₁ x (om + om') =
      raisedKoszulPairing (I := I) g₀ g₁ x om + raisedKoszulPairing (I := I) g₀ g₁ x om' := by
  apply ContinuousMultilinearMap.ext
  intro YZ
  exact add_apply om om' _

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
lemma raisedKoszulPairing_smul (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (c : ℝ) (om : Tensor0SSpace 1 I x) :
    raisedKoszulPairing (I := I) g₀ g₁ x (c • om) =
      c • raisedKoszulPairing (I := I) g₀ g₁ x om := by
  apply ContinuousMultilinearMap.ext
  intro YZ
  exact smul_apply om c _

def raisedKoszulFib (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    TensorRSSpace 1 2 I x :=
  TensorRSSpace.ofCLM
    (LinearMap.toContinuousLinearMap
      { toFun := fun om => raisedKoszulPairing (I := I) g₀ g₁ x om
        map_add' := raisedKoszulPairing_add g₀ g₁ x
        map_smul' := raisedKoszulPairing_smul g₀ g₁ x })

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma raisedKoszulFib_apply (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (om : Tensor0SSpace 1 I x) :
    (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from raisedKoszulFib (I := I) g₀ g₁ x) om =
      raisedKoszulPairing (I := I) g₀ g₁ x om := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem sharpFlatRaiseEndo_contMDiff (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M => TangentSpace I z →L[ℝ] TangentSpace I z) x
        (sharpFlatRaiseEndo (I := I) g₀ g₁ x)) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := E) (V₁ := fun z : M => TangentSpace I z)
    (F₂ := E) (V₂ := fun z : M => TangentSpace I z)
    (φ := fun x : M => sharpFlatRaiseEndo (I := I) g₀ g₁ x)
  intro Y
  have hflatY : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel 1 ℝ E)
        (E := fun z : M => Tensor0SSpace 1 I z) x
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₁ x (Y x))) :=
    ContMDiff.clm_bundle_apply (b := id)
      (g0FlatField_contMDiff (I := I) g₁) Y.contMDiff
  have hsharpflatY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) x
        (inverseMetricSharpFib (I := I) g₀ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₁ x (Y x)))) :=
    ContMDiff.clm_bundle_apply (b := id)
      (inverseMetricSharpField_contMDiff (I := I) g₀) hflatY
  refine hsharpflatY.congr (fun x => ?_)
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem raisedKoszulFib_contMDiff (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 1 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel 1 2 ℝ E)
        (E := fun z : M => TensorRSSpace 1 2 I z) x (raisedKoszulFib (I := I) g₀ g₁ x)) := by
  classical
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SModel 1 ℝ E) (V₁ := fun x : M => Tensor0SSpace 1 I x)
    (F₂ := Tensor0SModel 2 ℝ E) (V₂ := fun x : M => Tensor0SSpace 2 I x)
    (φ := fun x : M => (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
      raisedKoszulFib (I := I) g₀ g₁ x))
  intro om
  let := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
  have hsec : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) x
        (raisedKoszulPairing (I := I) g₀ g₁ x (om x))) := by
    refine (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
      (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
      (fun x : M => (raisedKoszulPairing (I := I) g₀ g₁ x (om x) :
        Bundle.continuousMultilinearMap ℝ 2 E (TangentSpace I) x))).mpr ?_
    intro σ x₀
    set b := Module.finBasis ℝ E with hb
    set e₁ := trivializationAt E (TangentSpace I : M → Type _) x₀ with he₁def
    have he₁ : x₀ ∈ e₁.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
    have hframe := e₁.isLocalFrameOn_localFrame_baseSet I (⊤ : ℕ∞) b
    obtain ⟨Y, hY⟩ := hframe.exists_contMDiffSection_eqOn_nhd e₁.open_baseSet he₁
    have hvec : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun x : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) x
          (raisedKoszulVec (I := I) g₀ g₁ x (Y (σ 0) x) (Y (σ 1) x))) := by
      have hcd : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
          (fun x : M => (⟨x, DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y (σ 0) x) (Y (σ 1) x)⟩ :
            TotalSpace E (TangentSpace I))) :=
        DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_contMDiff (I := I) g₁ g₀ (Y (σ 0)).contMDiff (Y (σ 1)).contMDiff
      have hcomp : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
          (fun x : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) x
            (sharpFlatRaiseEndo (I := I) g₀ g₁ x
              (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y (σ 0) x) (Y (σ 1) x)))) :=
        ContMDiff.clm_bundle_apply (b := id)
          (sharpFlatRaiseEndo_contMDiff (I := I) g₀ g₁) hcd
      refine hcomp.congr (fun x => ?_)
      rw [raisedKoszulVec_apply]
      rfl
    have hscalar : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun x : M => Tensor0SSpace.toModel (om x)
          (fun _ : Fin 1 => raisedKoszulVec (I := I) g₀ g₁ x (Y (σ 0) x) (Y (σ 1) x))) x₀ :=
      Multilinear.Bundle.contMDiffAt_section_apply (n := 1) (x₀ := x₀)
        (fun x : M => om x) (om.contMDiff x₀)
        (fun _ : Fin 1 => fun x : M => raisedKoszulVec (I := I) g₀ g₁ x (Y (σ 0) x) (Y (σ 1) x))
        (fun _ => (hvec x₀))
    refine hscalar.congr_of_eventuallyEq ?_
    have h_base₁ : ∀ᶠ x in 𝓝 x₀, x ∈ e₁.baseSet := e₁.open_baseSet.mem_nhds he₁
    filter_upwards [h_base₁, hY] with x hx₁ hYx
    rw [continuousMultilinearMap_basis_repr]
    have hframe0 : e₁.symmL ℝ x (b (σ 0)) = (Y (σ 0)) x := by
      rw [hYx (σ 0), Trivialization.localFrame_apply_of_mem_baseSet (hx := hx₁)]
      unfold Bundle.Trivialization.basisAt
      rw [Module.Basis.map_apply]
      exact (congrFun (e₁.symm_continuousLinearEquivAt_eq hx₁) (b (σ 0))).symm
    have hframe1 : e₁.symmL ℝ x (b (σ 1)) = (Y (σ 1)) x := by
      rw [hYx (σ 1), Trivialization.localFrame_apply_of_mem_baseSet (hx := hx₁)]
      unfold Bundle.Trivialization.basisAt
      rw [Module.Basis.map_apply]
      exact (congrFun (e₁.symm_continuousLinearEquivAt_eq hx₁) (b (σ 1))).symm
    change (raisedKoszulPairing (I := I) g₀ g₁ x (om x))
        (fun j : Fin 2 => e₁.symmL ℝ x (b (σ j))) = _
    rw [raisedKoszulPairing_apply]
    rw [Tensor0SSpace.toModel, tensor0SSpace_continuousLinearEquiv_apply]
    rw [hframe0, hframe1]
    rfl
  refine hsec.congr ?_
  intro x
  rfl

def raisedKoszul (g₀ g₁ : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 1 2 where
  toSection :=
    { toFun := fun x : M => raisedKoszulFib (I := I) g₀ g₁ x
      contMDiff_toFun := raisedKoszulFib_contMDiff (I := I) g₀ g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
@[simp] lemma raisedKoszul_toSection (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (raisedKoszul (I := I) g₀ g₁).toSection x = raisedKoszulFib (I := I) g₀ g₁ x := rfl

def ccTensor02SymmCovGrad3 (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) :
    SmoothCcTensor g₀ 0 3 :=
  CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T)

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
@[simp] lemma ccTensor02SymmCovGrad3_def (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) :
    ccTensor02SymmCovGrad3 (I := I) (M := M) g₀ T =
      CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
private lemma connectionDifferencePairing_eq_raisedKoszul_sharpFlat (g₀ g₁ : SmoothRiemannianMetric I M)
    (x : M) (om : Tensor0SSpace 1 I x) (YZ : Fin 2 → TangentSpace I x) :
    om (fun _ : Fin 1 => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (YZ 0) (YZ 1)) =
      (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (inverseMetricSharpFib (I := I) g₁ x om))
        (fun _ : Fin 1 => raisedKoszulVec (I := I) g₀ g₁ x (YZ 0) (YZ 1)) := by
  set D : TangentSpace I x := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (YZ 0) (YZ 1) with hD
  set u : TangentSpace I x := inverseMetricSharpFib (I := I) g₁ x om with hu
  have hLHS : om (fun _ : Fin 1 => D) = g₁.inner x u D := by
    rw [← DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply (I := I) (x := x) om D]
    rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (x := x) om D
          = DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear (I := I) (x := x) om D from rfl]
    rw [← inverseMetricSharpFib_inner (I := I) g₁ x om D]
  rw [hLHS]
  set P : TangentSpace I x := raisedKoszulVec (I := I) g₀ g₁ x (YZ 0) (YZ 1) with hPdef
  rw [show (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x u) (fun _ : Fin 1 => P)
        = DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (x := x) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x u) P from
      (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply (I := I) (x := x) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x u) P).symm]
  rw [DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM (I := I) g₀ x u P]
  rw [g₀.symm x u P]
  have hPval : P = inverseMetricSharpFib (I := I) g₀ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₁ x D) := by
    rw [hPdef, raisedKoszulVec_apply]
  have hPinner : g₀.inner x P u = DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (x := x) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₁ x D)
    u := by
    rw [hPval, ← DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply (I := I) (x := x)]
    rw [inverseMetricSharpFib_inner (I := I) g₀ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₁ x D) u]
  rw [hPinner, DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM (I := I) g₁ x D u]
  rw [g₁.symm x D u, hu]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem connectionDifferenceInner_g1_eq_half_covGrad_ccTensor02Symm
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (hg₁ : ∀ (b : M) (u w : TangentSpace I b),
      g₁.inner b u w = g₀.inner b u w + ccTensorBilinSymm (I := I) g₀ T b u w)
    (x : M) (a b c : TangentSpace I x) :
    g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x a b) c =
      (1 / 2 : ℝ) *
        (Tensor0SSpace.eval
            (unitEvalSection (I := I) (M := M) g₀ 3
              (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T)) x)
            ![b, a, c]
          + Tensor0SSpace.eval
              (unitEvalSection (I := I) (M := M) g₀ 3
                (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T)) x)
              ![a, b, c]
          - Tensor0SSpace.eval
              (unitEvalSection (I := I) (M := M) g₀ 3
                (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T)) x)
              ![c, b, a]) := by
  have hbil : ∀ (b' : M) (u w : TangentSpace I b'),
      Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T) b' u w =
        g₁.inner b' u w - g₀.inner b' u w :=
    RicciDeTurck.SectionDifference.smoothCcTensorBilinForm_ccTensor02Symm_eq_metric_sub (I := I) (M := M) g₀ g₁ T hg₁
  set af : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x a, smoothExtensionTangent_contMDiff (I := I) x a⟩ with haf
  set bf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x b, smoothExtensionTangent_contMDiff (I := I) x b⟩ with hbf
  set cf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x c, smoothExtensionTangent_contMDiff (I := I) x c⟩ with hcf
  have haa : af x = a := smoothExtensionTangent_eq (I := I) x a
  have hbb : bf x = b := smoothExtensionTangent_eq (I := I) x b
  have hcc : cf x = c := smoothExtensionTangent_eq (I := I) x c
  have h := RicciDeTurck.SectionDifference.koszulCovGradCovec_dual_apply_covGrad (I := I) (M := M) g₀ g₁
    (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T) hbil bf af cf x
  rw [RicciDeTurck.SectionDifference.koszulCovGradCovec_dual_apply (I := I) (M := M) g₀ g₁ bf af x (cf x)] at h
  unfold RicciDeTurck.SectionDifference.covGradEval at h
  rw [haa, hbb, hcc] at h
  rw [h]
  rfl

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem covDerivConnectionDifference_g1inner_eq_secondCovGrad_lowerTerms
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (ζ : TangentSpace I x) :
    g₁.inner x
        (covDerivConnectionDifference (I := I) g₀ g₁ (fun b => X b) (fun b => Z b) (fun b => Y b) x) ζ =
      ((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
          (fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I)
            (RicciDeTurck.SectionDifference.koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x (X x)) ζ
        - g₁.inner x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x) (Z x))
            (inverseMetricSharpFib (I := I) g₁ x
              (RicciDeTurck.SectionDifference.koszulCovGradCovec (I := I) (M := M) g₀ g₁ X
                ⟨smoothExtensionTangent (I := I) x ζ,
                  smoothExtensionTangent_contMDiff (I := I) x ζ⟩ x))
        - g₁.inner x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x)
              ((leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x (X x))) ζ
        - g₁.inner x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
              ((leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x (X x)) (Z x)) ζ
        - g₁.inner x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
              (inverseMetricSharpFib (I := I) g₁ x
                (RicciDeTurck.SectionDifference.koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y x)) (X x)) ζ := by
  rw [RicciDeTurck.SectionDifference.covDerivConnectionDifference_eq_invGramSharp_graded (I := I) (M := M) g₀ g₁ X Y Z x]
  rw [map_sub, map_sub, map_sub, sub_apply, sub_apply,
    sub_apply]
  rw [inverseMetricSharpFib_inner (I := I) g₁ x _ ζ, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply,
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply]
  rw [show (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I)
        ((cotangentCov (leviCivitaConnection (I := I) g₁)).toFun
          (fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I)
            (RicciDeTurck.SectionDifference.koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x (X x))) (fun _ : Fin 1 => ζ)
      = ((cotangentCov (leviCivitaConnection (I := I) g₁)).toFun
          (fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I)
            (RicciDeTurck.SectionDifference.koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x (X x)) ζ from by
    rw [← DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_dualToCotangent, ContinuousLinearMap.coe_coe]]
  rw [RicciDeTurck.SectionDifference.covDerivConnectionDifference_principal_align (I := I) (M := M) g₀ g₁ X Y Z x ζ]
  rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (RicciDeTurck.SectionDifference.koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y x)
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x ζ (X x))
      = g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x) (Z x))
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x ζ (X x)) from by
    rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (RicciDeTurck.SectionDifference.koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y x)
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x ζ (X x))
        = DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (RicciDeTurck.SectionDifference.koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y x)
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x ζ (X x)) from rfl]
    exact RicciDeTurck.SectionDifference.koszulCovGradCovec_dual_apply (I := I) (M := M) g₀ g₁ Z Y x _]
  rw [show DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x ζ (X x)
      = inverseMetricSharpFib (I := I) g₁ x
          (RicciDeTurck.SectionDifference.koszulCovGradCovec (I := I) (M := M) g₀ g₁ X
            ⟨smoothExtensionTangent (I := I) x ζ,
              smoothExtensionTangent_contMDiff (I := I) x ζ⟩ x) from by
    have hζfx : (⟨smoothExtensionTangent (I := I) x ζ,
        smoothExtensionTangent_contMDiff (I := I) x ζ⟩
        : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x = ζ :=
      smoothExtensionTangent_eq (I := I) x ζ
    have h := RicciDeTurck.SectionDifference.connectionDifference_eq_operatorFieldApplication_invGram_covGrad (I := I) (M := M) g₀ g₁ X
      ⟨smoothExtensionTangent (I := I) x ζ,
        smoothExtensionTangent_contMDiff (I := I) x ζ⟩ x
    rw [hζfx] at h
    exact h]
  ring

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem connectionDifferenceSection_eq_operatorFieldComposition_raisedKoszul_sharpFlatEndoCc
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀ =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2
        (raisedKoszul (I := I) g₀ g₁) (sharpFlatEndoCc (I := I) g₀ g₁) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [ConnectionDifference.connectionDifferenceSection_toSection, OperatorField.operatorFieldComposition_toSection, sharpFlatEndoCc_toSection,
    raisedKoszul_toSection]
  apply ContinuousLinearMap.ext
  intro om
  apply ContinuousMultilinearMap.ext
  intro YZ
  rw [ContinuousLinearMap.comp_apply]
  change Tensor0SSpace.eval
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        ConnectionDifference.connectionDifferenceFib (I := I) g₁ g₀ x) om) YZ =
    Tensor0SSpace.eval
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        raisedKoszulFib (I := I) g₀ g₁ x)
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          TensorRSSpace.ofCLM
            ((DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x).comp (inverseMetricSharpFib (I := I) g₁ x))) om)) YZ
  rw [Tensor0SSpace.eval_eq, ConnectionDifference.connectionDifferenceFib_apply_eval]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        raisedKoszulFib (I := I) g₀ g₁ x)
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        TensorRSSpace.ofCLM
          ((DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x).comp (inverseMetricSharpFib (I := I) g₁ x))) om)
      = raisedKoszulPairing (I := I) g₀ g₁ x
          ((DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x).comp (inverseMetricSharpFib (I := I) g₁ x) om) from rfl]
  rw [Tensor0SSpace.eval_eq, raisedKoszulPairing_apply]
  rw [ContinuousLinearMap.comp_apply]
  exact connectionDifferencePairing_eq_raisedKoszul_sharpFlat (I := I) g₀ g₁ x om YZ

def dualCotangentCLM (x : M) :
    (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] Tensor0SSpace 1 I x :=
  LinearMap.toContinuousLinearMap
    ((DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric.dualToCotangentLinear (I := I) (x := x)).comp
      (ContinuousLinearMap.coeLM ℝ))

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
omit [IsManifold I ∞ M] in
private lemma cotangentToCLM_apply_vec (x : M) (α : Tensor0SSpace 1 I x) (w : TangentSpace I x) :
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) α w = α (fun _ : Fin 1 => w) := by
  have h := DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply (I := I) α w
  rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) α w = DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) α w from rfl] at h
  exact h

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
omit [IsManifold I ∞ M] in
private lemma cotangentToCLM_add (x : M) (om om' : Tensor0SSpace 1 I x) :
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (om + om') =
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) om + DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) om' := by
  apply ContinuousLinearMap.ext
  intro w
  rw [add_apply, cotangentToCLM_apply_vec, cotangentToCLM_apply_vec,
    cotangentToCLM_apply_vec, add_apply]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
omit [IsManifold I ∞ M] in
private lemma cotangentToCLM_smul (x : M) (c : ℝ) (om : Tensor0SSpace 1 I x) :
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (c • om) = c • DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) om := by
  apply ContinuousLinearMap.ext
  intro w
  rw [smul_apply, cotangentToCLM_apply_vec, cotangentToCLM_apply_vec,
    smul_apply]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
omit [IsManifold I ∞ M] in
private lemma cotangentToCLM_sub (x : M) (om om' : Tensor0SSpace 1 I x) :
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (om - om') =
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) om - DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) om' := by
  apply ContinuousLinearMap.ext
  intro w
  rw [sub_apply, cotangentToCLM_apply_vec, cotangentToCLM_apply_vec,
    cotangentToCLM_apply_vec, sub_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma dualCotangentCLM_eq (x : M) (φ : TangentSpace I x →L[ℝ] ℝ) :
    dualCotangentCLM (I := I) (x := x) φ = DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I) (x := x) φ.toLinearMap := by
  apply DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_injective (I := I) (x := x)
  apply LinearMap.ext
  intro w
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply,
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_dualToCotangent]
  rw [dualCotangentCLM]
  change DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I) φ.toLinearMap (fun _ : Fin 1 => w) = φ w
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent]
  change ((continuousMultilinearCurryFin1 ℝ (TangentSpace I x) ℝ).symm
      (LinearMap.toContinuousLinearMap φ.toLinearMap)) (fun _ : Fin 1 => w) = φ w
  rw [continuousMultilinearCurryFin1_symm_apply]
  rfl

def flatTermVecCLM (g₀ g₁ : SmoothRiemannianMetric I M) (kind : Bool) (x : M)
    (om : Tensor0SSpace 1 I x) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  if kind then
    -(DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (inverseMetricSharpFib (I := I) g₁ x om))
  else
    (inverseMetricSharpFib (I := I) g₁ x).comp
      ((dualCotangentCLM (I := I) (x := x)).comp
        (-((ContinuousLinearMap.compL ℝ (TangentSpace I x) (TangentSpace I x) ℝ
              (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) om)).comp
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x).flip)))

def flatTermVec (g₀ g₁ : SmoothRiemannianMetric I M) (kind : Bool) (x : M)
    (om : Tensor0SSpace 1 I x) (v0 : TangentSpace I x) : TangentSpace I x :=
  if kind then
    - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (inverseMetricSharpFib (I := I) g₁ x om) v0
  else
    inverseMetricSharpFib (I := I) g₁ x
      (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I)
        (-(DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) om).comp
            ((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x).flip v0)).toLinearMap)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
private lemma flatTermVecCLM_apply (g₀ g₁ : SmoothRiemannianMetric I M) (kind : Bool) (x : M)
    (om : Tensor0SSpace 1 I x) (v0 : TangentSpace I x) :
    flatTermVecCLM (I := I) g₀ g₁ kind x om v0 = flatTermVec (I := I) g₀ g₁ kind x om v0 := by
  cases kind with
  | true =>
      simp only [flatTermVecCLM, flatTermVec, ite_true]
      rw [neg_apply]
  | false =>
      simp only [flatTermVecCLM, flatTermVec, ite_eq_right (by decide : ¬ (false = true))]
      simp only [ContinuousLinearMap.comp_apply, neg_apply,
        ContinuousLinearMap.compL_apply, dualCotangentCLM_eq]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
private lemma flatTermVec_add_om (g₀ g₁ : SmoothRiemannianMetric I M) (kind : Bool) (x : M)
    (om om' : Tensor0SSpace 1 I x) (v0 : TangentSpace I x) :
    flatTermVec (I := I) g₀ g₁ kind x (om + om') v0 =
      flatTermVec (I := I) g₀ g₁ kind x om v0 + flatTermVec (I := I) g₀ g₁ kind x om' v0 := by
  cases kind with
  | true =>
      simp only [flatTermVec, ite_true, map_add, add_apply, neg_add]
  | false =>
      simp only [flatTermVec, ite_eq_right (by decide : ¬ (false = true)), ← dualCotangentCLM_eq]
      rw [cotangentToCLM_add]
      rw [show (-(DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) om + DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) om').comp
              ((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x).flip v0))
          = (-(DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) om).comp
              ((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x).flip v0))
            + (-(DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) om').comp
              ((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x).flip v0)) from by
        rw [ContinuousLinearMap.add_comp, neg_add]]
      rw [map_add, map_add]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
private lemma flatTermVec_smul_om (g₀ g₁ : SmoothRiemannianMetric I M) (kind : Bool) (x : M)
    (c : ℝ) (om : Tensor0SSpace 1 I x) (v0 : TangentSpace I x) :
    flatTermVec (I := I) g₀ g₁ kind x (c • om) v0 =
      c • flatTermVec (I := I) g₀ g₁ kind x om v0 := by
  cases kind with
  | true =>
      simp only [flatTermVec, ite_true, map_smul, smul_apply, smul_neg]
  | false =>
      simp only [flatTermVec, ite_eq_right (by decide : ¬ (false = true)), ← dualCotangentCLM_eq]
      rw [cotangentToCLM_smul]
      rw [show (-(c • DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) om).comp
              ((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x).flip v0))
          = c • (-(DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) om).comp
              ((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x).flip v0)) from by
        rw [ContinuousLinearMap.smul_comp, smul_neg]]
      rw [map_smul, map_smul]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
private lemma flatTermVec_add_v0 (g₀ g₁ : SmoothRiemannianMetric I M) (kind : Bool) (x : M)
    (om : Tensor0SSpace 1 I x) (v0 v0' : TangentSpace I x) :
    flatTermVec (I := I) g₀ g₁ kind x om (v0 + v0') =
      flatTermVec (I := I) g₀ g₁ kind x om v0 + flatTermVec (I := I) g₀ g₁ kind x om v0' := by
  rw [← flatTermVecCLM_apply, ← flatTermVecCLM_apply, ← flatTermVecCLM_apply, map_add]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
private lemma flatTermVec_smul_v0 (g₀ g₁ : SmoothRiemannianMetric I M) (kind : Bool) (x : M)
    (c : ℝ) (om : Tensor0SSpace 1 I x) (v0 : TangentSpace I x) :
    flatTermVec (I := I) g₀ g₁ kind x om (c • v0) =
      c • flatTermVec (I := I) g₀ g₁ kind x om v0 := by
  rw [← flatTermVecCLM_apply, ← flatTermVecCLM_apply, map_smul]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
lemma flatTermVec_continuous₂ (g₀ g₁ : SmoothRiemannianMetric I M) (kind : Bool) (x : M)
    (om : Tensor0SSpace 1 I x) :
    Continuous (fun v0 : TangentSpace I x => flatTermVec (I := I) g₀ g₁ kind x om v0) := by
  have heq : (fun v0 : TangentSpace I x => flatTermVec (I := I) g₀ g₁ kind x om v0) =
      (fun v0 : TangentSpace I x => flatTermVecCLM (I := I) g₀ g₁ kind x om v0) := by
    funext v0; rw [flatTermVecCLM_apply]
  rw [heq]
  exact (flatTermVecCLM (I := I) g₀ g₁ kind x om).continuous

def flatTermPairing (g₀ g₁ : SmoothRiemannianMetric I M) (kind : Bool) (x : M)
    (om : Tensor0SSpace 1 I x) : Tensor0SSpace 2 I x :=
  (show ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace I x) ℝ from
    { toFun := fun YZ => g₀.inner x (flatTermVec (I := I) g₀ g₁ kind x om (YZ 0)) (YZ 1)
      map_update_add' := by
        have hne10 : (1 : Fin 2) ≠ 0 := by decide
        have hne01 : (0 : Fin 2) ≠ 1 := by decide
        intro _ YZ i Y Y'
        fin_cases i <;>
          simp only [Fin.isValue, Fin.mk_zero, Fin.mk_one, Function.update_self,
            Function.update_of_ne, ne_eq, hne10, hne01, not_false_eq_true]
        · rw [flatTermVec_add_v0, map_add, add_apply]
        · rw [map_add]
      map_update_smul' := by
        simp only [RingHom.id_apply]
        have hne10 : (1 : Fin 2) ≠ 0 := by decide
        have hne01 : (0 : Fin 2) ≠ 1 := by decide
        intro _ YZ i c Y
        fin_cases i <;>
          simp only [Fin.isValue, Fin.mk_zero, Fin.mk_one, Function.update_self,
            Function.update_of_ne, ne_eq, hne10, hne01, not_false_eq_true]
        · rw [flatTermVec_smul_v0, map_smul, smul_apply]
        · rw [map_smul]
      cont := by
        have hpair : Continuous (fun YZ : Fin 2 → TangentSpace I x => (YZ 0, YZ 1)) :=
          (continuous_apply 0).prodMk (continuous_apply 1)
        have hvec : Continuous (fun YZ : Fin 2 → TangentSpace I x =>
            flatTermVec (I := I) g₀ g₁ kind x om (YZ 0)) :=
          (flatTermVec_continuous₂ (I := I) g₀ g₁ kind x om).comp (continuous_apply 0)
        have hbil : Continuous (fun p : TangentSpace I x × TangentSpace I x =>
            g₀.inner x p.1 p.2) := (g₀.inner x).continuous₂
        exact hbil.comp (hvec.prodMk (continuous_apply 1)) } : Tensor0SSpace 2 I x)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma flatTermPairing_apply (g₀ g₁ : SmoothRiemannianMetric I M) (kind : Bool) (x : M)
    (om : Tensor0SSpace 1 I x) (YZ : Fin 2 → TangentSpace I x) :
    (flatTermPairing (I := I) g₀ g₁ kind x om) YZ =
      g₀.inner x (flatTermVec (I := I) g₀ g₁ kind x om (YZ 0)) (YZ 1) := rfl

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
lemma flatTermPairing_add (g₀ g₁ : SmoothRiemannianMetric I M) (kind : Bool) (x : M)
    (om om' : Tensor0SSpace 1 I x) :
    flatTermPairing (I := I) g₀ g₁ kind x (om + om') =
      flatTermPairing (I := I) g₀ g₁ kind x om + flatTermPairing (I := I) g₀ g₁ kind x om' := by
  apply ContinuousMultilinearMap.ext
  intro YZ
  change Tensor0SSpace.eval (flatTermPairing (I := I) g₀ g₁ kind x (om + om')) YZ =
    Tensor0SSpace.eval
      (flatTermPairing (I := I) g₀ g₁ kind x om +
        flatTermPairing (I := I) g₀ g₁ kind x om') YZ
  rw [Tensor0SSpace.eval_add, Tensor0SSpace.eval_eq, Tensor0SSpace.eval_eq,
    Tensor0SSpace.eval_eq]
  rw [flatTermPairing_apply, flatTermPairing_apply, flatTermPairing_apply,
    flatTermVec_add_om, map_add, add_apply]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
lemma flatTermPairing_smul (g₀ g₁ : SmoothRiemannianMetric I M) (kind : Bool) (x : M)
    (c : ℝ) (om : Tensor0SSpace 1 I x) :
    flatTermPairing (I := I) g₀ g₁ kind x (c • om) =
      c • flatTermPairing (I := I) g₀ g₁ kind x om := by
  apply ContinuousMultilinearMap.ext
  intro YZ
  change Tensor0SSpace.eval (flatTermPairing (I := I) g₀ g₁ kind x (c • om)) YZ =
    Tensor0SSpace.eval (c • flatTermPairing (I := I) g₀ g₁ kind x om) YZ
  rw [Tensor0SSpace.eval_smul, Tensor0SSpace.eval_eq, Tensor0SSpace.eval_eq]
  rw [flatTermPairing_apply, flatTermPairing_apply, flatTermVec_smul_om, map_smul,
    smul_apply]

def flatTermFib (g₀ g₁ : SmoothRiemannianMetric I M) (kind : Bool) (x : M) :
    TensorRSSpace 1 2 I x :=
  TensorRSSpace.ofCLM
    (LinearMap.toContinuousLinearMap
      { toFun := fun om => flatTermPairing (I := I) g₀ g₁ kind x om
        map_add' := flatTermPairing_add g₀ g₁ kind x
        map_smul' := flatTermPairing_smul g₀ g₁ kind x })

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma flatTermFib_apply (g₀ g₁ : SmoothRiemannianMetric I M) (kind : Bool) (x : M)
    (om : Tensor0SSpace 1 I x) :
    (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from flatTermFib (I := I) g₀ g₁ kind x) om =
      flatTermPairing (I := I) g₀ g₁ kind x om := rfl

def flatTermCovec (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (om : Tensor0SSpace 1 I x) (v0 : TangentSpace I x) : Tensor0SSpace 1 I x :=
  DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I)
    (-(DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) om).comp
        ((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x).flip v0)).toLinearMap

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
private lemma flatTermCovec_eval (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (om : Tensor0SSpace 1 I x) (v0 w : TangentSpace I x) :
    flatTermCovec (I := I) g₀ g₁ x om v0 (fun _ : Fin 1 => w) =
      - om (fun _ : Fin 1 => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x w v0) := by
  rw [flatTermCovec, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent_apply]
  change (-(DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) om))
      (((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x).flip v0) w) = _
  rw [neg_apply, ContinuousLinearMap.flip_apply]
  rw [cotangentToCLM_apply_vec]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma flatTermCovec_section_contMDiff (g₀ g₁ : SmoothRiemannianMetric I M)
    (om : ContMDiffSection I (Tensor0SModel 1 ℝ E) ∞ (fun x : M => Tensor0SSpace 1 I x))
    (V0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel 1 ℝ E)
        (E := fun z : M => Tensor0SSpace 1 I z) x
        (flatTermCovec (I := I) g₀ g₁ x (om x) (V0 x))) := by
  classical
  let := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 1
  refine (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
      (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
      (fun x : M => (flatTermCovec (I := I) g₀ g₁ x (om x) (V0 x) :
        Bundle.continuousMultilinearMap ℝ 1 E (TangentSpace I) x))).mpr ?_
  intro σ x₀
  set b := Module.finBasis ℝ E with hb
  set e₁ := trivializationAt E (TangentSpace I : M → Type _) x₀ with he₁def
  have he₁ : x₀ ∈ e₁.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hframe := e₁.isLocalFrameOn_localFrame_baseSet I (⊤ : ℕ∞) b
  obtain ⟨Y, hY⟩ := hframe.exists_contMDiffSection_eqOn_nhd e₁.open_baseSet he₁
  have hconn : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y (σ 0) x) (V0 x))) :=
    DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_contMDiff (I := I) g₁ g₀ (Y (σ 0)).contMDiff V0.contMDiff
  have hscalar : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun x : M => - Tensor0SSpace.toModel (om x)
        (fun _ : Fin 1 => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y (σ 0) x) (V0 x))) x₀ := by
    have hsa : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun x : M => Tensor0SSpace.toModel (om x)
          (fun _ : Fin 1 => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y (σ 0) x) (V0 x))) x₀ :=
      Multilinear.Bundle.contMDiffAt_section_apply (n := 1) (x₀ := x₀)
        (fun x : M => om x) (om.contMDiff x₀)
        (fun _ : Fin 1 => fun x : M =>
          DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y (σ 0) x) (V0 x))
        (fun _ => (hconn x₀))
    exact hsa.neg
  refine hscalar.congr_of_eventuallyEq ?_
  have h_base₁ : ∀ᶠ x in 𝓝 x₀, x ∈ e₁.baseSet := e₁.open_baseSet.mem_nhds he₁
  filter_upwards [h_base₁, hY] with x hx₁ hYx
  rw [continuousMultilinearMap_basis_repr]
  have hframe0 : e₁.symmL ℝ x (b (σ 0)) = (Y (σ 0)) x := by
    rw [hYx (σ 0), Trivialization.localFrame_apply_of_mem_baseSet (hx := hx₁)]
    unfold Bundle.Trivialization.basisAt
    rw [Module.Basis.map_apply]
    exact (congrFun (e₁.symm_continuousLinearEquivAt_eq hx₁) (b (σ 0))).symm
  change (flatTermCovec (I := I) g₀ g₁ x (om x) (V0 x)) (fun j : Fin 1 => e₁.symmL ℝ x (b (σ j))) = _
  rw [show (fun j : Fin 1 => e₁.symmL ℝ x (b (σ j))) = (fun _ : Fin 1 => e₁.symmL ℝ x (b (σ 0)))
    from by
    funext j; fin_cases j; rfl]
  rw [hframe0]
  rw [flatTermCovec_eval]
  rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma flatTermVec_section_contMDiff (g₀ g₁ : SmoothRiemannianMetric I M) (kind : Bool)
    (om : ContMDiffSection I (Tensor0SModel 1 ℝ E) ∞ (fun x : M => Tensor0SSpace 1 I x))
    (V0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) x
        (flatTermVec (I := I) g₀ g₁ kind x (om x) (V0 x))) := by
  cases kind with
  | true =>
      have hsharp : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
          (fun x : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) x
            (inverseMetricSharpFib (I := I) g₁ x (om x))) :=
        ContMDiff.clm_bundle_apply (b := id)
          (inverseMetricSharpField_contMDiff (I := I) g₁) om.contMDiff
      have hconn : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
          (fun x : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
              (inverseMetricSharpFib (I := I) g₁ x (om x)) (V0 x))) :=
        DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_contMDiff (I := I) g₁ g₀ hsharp V0.contMDiff
      refine (hconn.neg_section).congr (fun x => ?_)
      simp only [flatTermVec, ite_true]
      rfl
  | false =>
      have hcovec : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
          (fun x : M => TotalSpace.mk' (Tensor0SModel 1 ℝ E)
            (E := fun z : M => Tensor0SSpace 1 I z) x
            (flatTermCovec (I := I) g₀ g₁ x (om x) (V0 x))) :=
        flatTermCovec_section_contMDiff (I := I) g₀ g₁ om V0
      have hsharp : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
          (fun x : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) x
            (inverseMetricSharpFib (I := I) g₁ x
              (flatTermCovec (I := I) g₀ g₁ x (om x) (V0 x)))) :=
        ContMDiff.clm_bundle_apply (b := id)
          (inverseMetricSharpField_contMDiff (I := I) g₁) hcovec
      refine hsharp.congr (fun x => ?_)
      simp only [flatTermVec, ite_eq_right (by decide : ¬ (false = true))]
      rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma flatTermScalar_section_contMDiff (g₀ g₁ : SmoothRiemannianMetric I M) (kind : Bool)
    (om : ContMDiffSection I (Tensor0SModel 1 ℝ E) ∞ (fun x : M => Tensor0SSpace 1 I x))
    (V0 V1 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x₀ : M) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun x : M => g₀.inner x (flatTermVec (I := I) g₀ g₁ kind x (om x) (V0 x)) (V1 x)) x₀ := by
  have hvec := flatTermVec_section_contMDiff (I := I) g₀ g₁ kind om V0
  have h_total : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun b : M => (⟨b, g₀.inner b (flatTermVec (I := I) g₀ g₁ kind b (om b) (V0 b)) (V1 b)⟩ :
        TotalSpace ℝ (Bundle.Trivial M ℝ))) x₀ :=
    (ContMDiffOn.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ) (b := id)
      g₀.contMDiff.contMDiffOn hvec.contMDiffOn V1.contMDiff.contMDiffOn x₀
      (mem_univ x₀)).contMDiffAt univ_mem
  rw [Bundle.contMDiffAt_totalSpace_iff] at h_total
  exact h_total.2

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem flatTermFib_contMDiff (g₀ g₁ : SmoothRiemannianMetric I M) (kind : Bool) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 1 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel 1 2 ℝ E)
        (E := fun z : M => TensorRSSpace 1 2 I z) x (flatTermFib (I := I) g₀ g₁ kind x)) := by
  classical
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SModel 1 ℝ E) (V₁ := fun x : M => Tensor0SSpace 1 I x)
    (F₂ := Tensor0SModel 2 ℝ E) (V₂ := fun x : M => Tensor0SSpace 2 I x)
    (φ := fun x : M => (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
      flatTermFib (I := I) g₀ g₁ kind x))
  intro om
  let := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
  have hsec : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) x
        (flatTermPairing (I := I) g₀ g₁ kind x (om x))) := by
    refine (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
      (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
      (fun x : M => (flatTermPairing (I := I) g₀ g₁ kind x (om x) :
        Bundle.continuousMultilinearMap ℝ 2 E (TangentSpace I) x))).mpr ?_
    intro σ x₀
    set b := Module.finBasis ℝ E with hb
    set e₁ := trivializationAt E (TangentSpace I : M → Type _) x₀ with he₁def
    have he₁ : x₀ ∈ e₁.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
    have hframe := e₁.isLocalFrameOn_localFrame_baseSet I (⊤ : ℕ∞) b
    obtain ⟨Y, hY⟩ := hframe.exists_contMDiffSection_eqOn_nhd e₁.open_baseSet he₁
    have hscalar : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun x : M => g₀.inner x
          (flatTermVec (I := I) g₀ g₁ kind x (om x) (Y (σ 0) x)) (Y (σ 1) x)) x₀ :=
      flatTermScalar_section_contMDiff (I := I) g₀ g₁ kind ⟨_, om.contMDiff⟩ (Y (σ 0)) (Y (σ 1)) x₀
    refine hscalar.congr_of_eventuallyEq ?_
    have h_base₁ : ∀ᶠ x in 𝓝 x₀, x ∈ e₁.baseSet := e₁.open_baseSet.mem_nhds he₁
    filter_upwards [h_base₁, hY] with x hx₁ hYx
    rw [continuousMultilinearMap_basis_repr]
    have hframe0 : e₁.symmL ℝ x (b (σ 0)) = (Y (σ 0)) x := by
      rw [hYx (σ 0), Trivialization.localFrame_apply_of_mem_baseSet (hx := hx₁)]
      unfold Bundle.Trivialization.basisAt
      rw [Module.Basis.map_apply]
      exact (congrFun (e₁.symm_continuousLinearEquivAt_eq hx₁) (b (σ 0))).symm
    have hframe1 : e₁.symmL ℝ x (b (σ 1)) = (Y (σ 1)) x := by
      rw [hYx (σ 1), Trivialization.localFrame_apply_of_mem_baseSet (hx := hx₁)]
      unfold Bundle.Trivialization.basisAt
      rw [Module.Basis.map_apply]
      exact (congrFun (e₁.symm_continuousLinearEquivAt_eq hx₁) (b (σ 1))).symm
    change (flatTermPairing (I := I) g₀ g₁ kind x (om x))
        (fun j : Fin 2 => e₁.symmL ℝ x (b (σ j))) = _
    rw [flatTermPairing_apply]
    rw [hframe0, hframe1]
  refine hsec.congr ?_
  intro x
  rfl

def flatTermCc (g₀ g₁ : SmoothRiemannianMetric I M) (kind : Bool) : SmoothCcTensor g₀ 1 2 where
  toSection :=
    { toFun := fun x : M => flatTermFib (I := I) g₀ g₁ kind x
      contMDiff_toFun := flatTermFib_contMDiff (I := I) g₀ g₁ kind }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
@[simp] lemma flatTermCc_toSection (g₀ g₁ : SmoothRiemannianMetric I M) (kind : Bool) (x : M) :
    (flatTermCc (I := I) g₀ g₁ kind).toSection x = flatTermFib (I := I) g₀ g₁ kind x := rfl

def omRecoverEndoCc (g₀ g₁ : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 1 1 where
  toSection :=
    { toFun := fun x : M => TensorRSSpace.ofCLM
        ((DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₁ x).comp (inverseMetricSharpFib (I := I) g₀ x))
      contMDiff_toFun := sharpFlatEndoCcFib_contMDiff (I := I) g₁ g₀ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
@[simp] lemma omRecoverEndoCc_toSection (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (omRecoverEndoCc (I := I) g₀ g₁).toSection x =
      TensorRSSpace.ofCLM
        ((DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₁ x).comp (inverseMetricSharpFib (I := I) g₀ x)) := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma omRecoverEndoCc_apply_covec (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 1 I x) :
    (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (omRecoverEndoCc (I := I) g₀ g₁).toSection x) D =
      DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₁ x (inverseMetricSharpFib (I := I) g₀ x D) := by
  rw [omRecoverEndoCc_toSection]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
lemma sharpFlatEndoCc_toSection_apply (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 1 I x) :
    (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (sharpFlatEndoCc (I := I) g₀ g₁).toSection x) D =
      DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (inverseMetricSharpFib (I := I) g₁ x D) := by
  rw [sharpFlatEndoCc_toSection]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma omRecoverEndoCc_comp_sharpFlatEndoCc (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (omRecoverEndoCc (I := I) g₀ g₁).toSection x).comp
      (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (sharpFlatEndoCc (I := I) g₀ g₁).toSection x) =
      ContinuousLinearMap.id ℝ (Tensor0SSpace 1 I x) := by
  apply ContinuousLinearMap.ext
  intro om
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rw [sharpFlatEndoCc_toSection_apply (I := I) g₀ g₁ x om]
  rw [omRecoverEndoCc_apply_covec (I := I) g₀ g₁ x
    (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (inverseMetricSharpFib (I := I) g₁ x om))]
  rw [DifferentialGeometry.Geometry.Metric.inverseMetricSharpFib_g0FlatCLM (I := I) g₀ x (inverseMetricSharpFib (I := I) g₁ x om)]
  rw [DifferentialGeometry.Geometry.Metric.g0FlatCLM_inverseMetricSharpFib (I := I) g₁ x om]

def flatTermCoeffCc (g₀ g₁ : SmoothRiemannianMetric I M) (kind : Bool) : SmoothCcTensor g₀ 1 2 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2
    (flatTermCc (I := I) g₀ g₁ kind) (omRecoverEndoCc (I := I) g₀ g₁)

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
@[simp] lemma flatTermCoeffCc_toSection (g₀ g₁ : SmoothRiemannianMetric I M) (kind : Bool) (x : M) :
    (flatTermCoeffCc (I := I) g₀ g₁ kind).toSection x =
      (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
          (flatTermCc (I := I) g₀ g₁ kind).toSection x).comp
        (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (omRecoverEndoCc (I := I) g₀ g₁).toSection x) := by
  rw [flatTermCoeffCc, OperatorField.operatorFieldComposition_toSection]

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem flatTermCc_eq_operatorFieldComposition_flatTermCoeffCc (g₀ g₁ : SmoothRiemannianMetric I M) (kind : Bool) :
    flatTermCc (I := I) g₀ g₁ kind =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2
        (flatTermCoeffCc (I := I) g₀ g₁ kind) (sharpFlatEndoCc (I := I) g₀ g₁) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [OperatorField.operatorFieldComposition_toSection, flatTermCoeffCc_toSection]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
            (flatTermCc (I := I) g₀ g₁ kind).toSection x).comp
          (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
            (omRecoverEndoCc (I := I) g₀ g₁).toSection x))).comp
        (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (sharpFlatEndoCc (I := I) g₀ g₁).toSection x)
      = (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
            (flatTermCc (I := I) g₀ g₁ kind).toSection x).comp
          ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
              (omRecoverEndoCc (I := I) g₀ g₁).toSection x).comp
            (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
              (sharpFlatEndoCc (I := I) g₀ g₁).toSection x)) from
    (ContinuousLinearMap.comp_assoc _ _ _).symm]
  rw [omRecoverEndoCc_comp_sharpFlatEndoCc (I := I) g₀ g₁ x]
  rw [ContinuousLinearMap.comp_id]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem raisedKoszulVec_contMDiff (g₀ g₁ : SmoothRiemannianMetric I M)
    {σ τ : Π x : M, TangentSpace I x}
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x : M =>
      TotalSpace.mk' E (E := fun z : M => TangentSpace I z) x (σ x)))
    (hτ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x : M =>
      TotalSpace.mk' E (E := fun z : M => TangentSpace I z) x (τ x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) x
        (raisedKoszulVec (I := I) g₀ g₁ x (σ x) (τ x))) := by
  have hconn : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (σ x) (τ x))) :=
    DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_contMDiff (I := I) g₁ g₀ hσ hτ
  have hraise : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) x
        (sharpFlatRaiseEndo (I := I) g₀ g₁ x
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (σ x) (τ x)))) :=
    ContMDiff.clm_bundle_apply (b := id)
      (sharpFlatRaiseEndo_contMDiff (I := I) g₀ g₁) hconn
  refine hraise.congr (fun x => ?_)
  rw [raisedKoszulVec_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma raisedKoszul_tensorCovDerivAt_homSplit
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (om : Cₛ^∞⟮I; Tensor0SModel 1 ℝ E, (fun x : M => Tensor0SSpace 1 I x)⟯)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        CovariantGradient.tensorCovDerivAt (I := I) (M := M) g₀ 1 2 (raisedKoszul (I := I) g₀ g₁) x
          (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x)))
        (om x) =
      TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g₀)
          (fun y : M => raisedKoszulPairing (I := I) g₀ g₁ y (om y)) x (X x) -
        raisedKoszulPairing (I := I) g₀ g₁ x
          (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g₀)
            (fun y : M => om y) x (X x)) := by
  have hτ : MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel 1 2 ℝ E))
      (fun y : M => TotalSpace.mk' (TensorRSModel 1 2 ℝ E)
        (E := fun z : M => TensorRSSpace 1 2 I z) y
        ((raisedKoszul (I := I) g₀ g₁).toSection y)) x :=
    (raisedKoszul (I := I) g₀ g₁).toSection.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hw : MDifferentiableAt I (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E))
      (fun y : M => TotalSpace.mk' (Tensor0SModel 1 ℝ E)
        (E := fun z : M => Tensor0SSpace 1 I z) y (om y)) x :=
    om.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hV : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y (X y)) x :=
    X.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  rw [CovariantGradient.tensorCovDerivAt_def (I := I) (M := M) g₀ 1 2 (raisedKoszul (I := I) g₀ g₁) x
    (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x)),
    ContinuousLinearEquiv.symm_apply_apply]
  have hsplit := TensorNabla.TensorRS.tensorRSCovariantDerivative_apply_of_mdifferentiableAt
    (I := I) (M := M) 1 2 (leviCivitaConnection (I := I) g₀)
    (fun y : M => (raisedKoszul (I := I) g₀ g₁).toSection y) (fun y : M => om y)
    (fun y : M => X y) hτ hw hV
  have hval : (fun y : M =>
        (show Tensor0SSpace 1 I y →L[ℝ] Tensor0SSpace 2 I y from
          (raisedKoszul (I := I) g₀ g₁).toSection y) (om y)) =
      (fun y : M => raisedKoszulPairing (I := I) g₀ g₁ y (om y)) := by
    funext y
    rw [raisedKoszul_toSection]
    rfl
  rw [hsplit, hval]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma tensorSectionMDiffAt_raisedKoszulPairing
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (om : Cₛ^∞⟮I; Tensor0SModel 1 ℝ E, (fun x : M => Tensor0SSpace 1 I x)⟯) (x : M) :
    DifferentialGeometry.Geometry.Connection.TensorSectionMDiffAt (I := I) 2
      (fun y : M => raisedKoszulPairing (I := I) g₀ g₁ y (om y)) x := by
  classical
  have hval : (fun y : M => raisedKoszulPairing (I := I) g₀ g₁ y (om y)) =
      (fun y : M => (show Tensor0SSpace 1 I y →L[ℝ] Tensor0SSpace 2 I y from
        (raisedKoszul (I := I) g₀ g₁).toSection y) (om y)) := by
    funext y
    rw [raisedKoszul_toSection]
    rfl
  rw [hval]
  unfold DifferentialGeometry.Geometry.Connection.TensorSectionMDiffAt
  have hτ : MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel 1 2 ℝ E))
      (fun y : M => TotalSpace.mk' (TensorRSModel 1 2 ℝ E)
        (E := fun z : M => TensorRSSpace 1 2 I z) y
        ((raisedKoszul (I := I) g₀ g₁).toSection y)) x :=
    (raisedKoszul (I := I) g₀ g₁).toSection.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hw : MDifferentiableAt I (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E))
      (fun y : M => TotalSpace.mk' (Tensor0SModel 1 ℝ E)
        (E := fun z : M => Tensor0SSpace 1 I z) y (om y)) x :=
    om.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  exact MDifferentiableAt.clm_bundle_apply (𝕜 := ℝ)
    (F₁ := Tensor0SModel 1 ℝ E) (F₂ := Tensor0SModel 2 ℝ E)
    (E₁ := fun y : M => Tensor0SSpace 1 I y)
    (E₂ := fun y : M => Tensor0SSpace 2 I y)
    (IM := I) (IB := I)
    (b := id)
    (ϕ := fun y : M => (show Tensor0SSpace 1 I y →L[ℝ] Tensor0SSpace 2 I y from
      (raisedKoszul (I := I) g₀ g₁).toSection y))
    (v := fun y : M => om y) hτ hw

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [SigmaCompactSpace M] in
theorem cotangentToCLMField_contMDiff
    (Dsec : ContMDiffSection I (Tensor0SModel 1 ℝ E) ∞ (fun x : M => Tensor0SSpace 1 I x)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M => TangentSpace I z →L[ℝ] ℝ) b
        (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (Dsec b))) := by
  classical
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := E) (V₁ := fun z : M => TangentSpace I z)
    (F₂ := ℝ) (V₂ := fun _ : M => ℝ)
    (φ := fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (Dsec b))
  intro Z
  have hscalar : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun b : M => Tensor0SSpace.toModel (Dsec b) (fun _ : Fin 1 => Z b)) :=
    Multilinear.Bundle.contMDiff_section_apply (n := 1)
      (fun b : M => Dsec b) Dsec.contMDiff
      (fun _ : Fin 1 => fun b : M => Z b) (fun _ => Z.contMDiff)
  have hmk : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun b : M => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) b
        (Tensor0SSpace.toModel (Dsec b) (fun _ : Fin 1 => Z b))) := by
    intro x
    exact (contMDiffAt_section_iff (F := ℝ) (E := Bundle.Trivial M ℝ) x).mpr (hscalar x)
  refine hmk.congr (fun b => ?_)
  change (⟨b, Tensor0SSpace.toModel (Dsec b) (fun _ : Fin 1 => Z b)⟩ :
      TotalSpace ℝ (Bundle.Trivial M ℝ))
    = TotalSpace.mk' ℝ (E := fun _ : M => ℝ) b (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (Dsec b) (Z b))
  rw [cotangentToCLM_apply_vec]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma cotangentToCLM_eq_metricFlat_g0Flat_sharp
    (g₀ g₁ : SmoothRiemannianMetric I M) (y : M) (D : Tensor0SSpace 1 I y) :
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I)
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ y (inverseMetricSharpFib (I := I) g₁ y D)) =
      DifferentialGeometry.Geometry.Connection.metricFlat (I := I) g₀
        (fun b : M => inverseMetricSharpFib (I := I) g₁ b D) y := by
  apply ContinuousLinearMap.ext
  intro u
  rw [cotangentToCLM_apply_vec, ← DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply,
    DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM, DifferentialGeometry.Geometry.Connection.metricFlat_apply]

omit [BoundarylessManifold I M] in
omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma tensor0SDeriv_one_D_eq_dualToCotangent_cotangentCov
    (g₀ : SmoothRiemannianMetric I M)
    (Dsec : ContMDiffSection I (Tensor0SModel 1 ℝ E) ∞ (fun x : M => Tensor0SSpace 1 I x))
    (x : M) (v0 : TangentSpace I x) :
    TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g₀)
        (fun y : M => Dsec y) x v0 =
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I)
        ((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
          (fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (Dsec b)) x v0) := by
  classical
  apply DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_injective (I := I) (x := x)
  apply LinearMap.ext
  intro u
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_dualToCotangent]
  obtain ⟨Y, hYx⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x u
  have hDmd : DifferentialGeometry.Geometry.Connection.TensorSectionMDiffAt (I := I) 1
    (fun y : M => Dsec y) x :=
    (Dsec.contMDiff x).mdifferentiableAt (by norm_num)
  have hbridge := tensor0SCovariantDerivative_one_cotangentToCLM
    (I := I) g₀ (fun y : M => Dsec y) hDmd Y v0
  have hθmd : MDiffAtCotangent (I := I) (fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (Dsec b)) x := by
    have h1 : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun b : M => TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun z : M => TangentSpace I z →L[ℝ] ℝ) b
          (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (Dsec b))) :=
      cotangentToCLMField_contMDiff (I := I) Dsec
    exact (h1 x).mdifferentiableAt (by norm_num)
  have hYmd : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y (Y y)) x :=
    Y.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hpair := cotangentCov_dualPairing (leviCivitaConnection (I := I) g₀)
    (θ := fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (Dsec b)) hθmd (Y := fun b : M => Y b) hYmd v0
  rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I)
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g₀)
          (fun y : M => Dsec y) x v0) u
      = DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I)
          (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g₀)
            (fun y : M => Dsec y) x v0) u from rfl]
  rw [← hYx]
  rw [hbridge, hpair]
  simp only [add_sub_cancel_right, ContinuousLinearMap.coe_coe]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
private lemma sharpFlat_tensorCovDerivAt_homSplit
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (Dsec : ContMDiffSection I (Tensor0SModel 1 ℝ E) ∞ (fun y : M => Tensor0SSpace 1 I y))
    (x : M) (v0 : TangentSpace I x) :
    ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
      CovariantGradient.tensorCovDerivAt (I := I) (M := M) g₀ 1 1 (sharpFlatEndoCc (I := I) g₀ g₁) x
        (tangentSpaceModelContinuousLinearEquiv (I := I) x v0)) (Dsec x)) =
      TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g₀)
          (fun y : M => DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ y
            (inverseMetricSharpFib (I := I) g₁ y (Dsec y))) x v0
        - DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (inverseMetricSharpFib (I := I) g₁ x
            (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 1
              (leviCivitaConnection (I := I) g₀) Dsec x v0)) := by
  have hLeibniz := TensorNabla.TensorRS.tensorRSCovariantDerivative_apply (I := I) (M := M) 1 1
    (leviCivitaConnection (I := I) g₀) (sharpFlatEndoCc (I := I) g₀ g₁).toSection Dsec x v0
  have hfun : (fun y : M =>
      (show Tensor0SSpace 1 I y →L[ℝ] Tensor0SSpace 1 I y from
        (sharpFlatEndoCc (I := I) g₀ g₁).toSection y) (Dsec y)) =
      (fun y : M => DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ y
        (inverseMetricSharpFib (I := I) g₁ y (Dsec y))) := by
    funext y
    exact sharpFlatEndoCc_toSection_apply (I := I) g₀ g₁ y (Dsec y)
  rw [hfun, sharpFlatEndoCc_toSection_apply] at hLeibniz
  rw [CovariantGradient.tensorCovDerivAt_def, ContinuousLinearEquiv.symm_apply_apply]
  exact hLeibniz

omit [BoundarylessManifold I M] in
omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma cotangentToCLM_tensor0SDeriv_metricFlat
    (g₀ : SmoothRiemannianMetric I M)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (x : M) (v0 w : TangentSpace I x) :
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I)
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g₀)
          (fun y : M => DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ y (X y)) x v0) w =
      g₀.inner x ((leviCivitaConnection (I := I) g₀).toFun (fun y : M => X y) x v0) w := by
  let F : ContMDiffSection I (Tensor0SModel 1 ℝ E) ∞
      (fun y : M => Tensor0SSpace 1 I y) :=
    { toFun := fun y : M => DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ y (X y)
      contMDiff_toFun := ContMDiff.clm_bundle_apply (b := id)
        (g0FlatField_contMDiff (I := I) g₀) X.contMDiff }
  have hcot : (fun y : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (F y)) =
      DifferentialGeometry.Geometry.Connection.metricFlat (I := I) g₀ (fun y : M => X y) := by
    funext y
    apply ContinuousLinearMap.ext
    intro u
    change DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ y (X y)) u = _
    rw [cotangentToCLM_apply_vec, ← DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply,
      DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM, DifferentialGeometry.Geometry.Connection.metricFlat_apply]
  change DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I)
      (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g₀)
        (fun y : M => F y) x v0) w = _
  rw [tensor0SDeriv_one_D_eq_dualToCotangent_cotangentCov (I := I) g₀ F x v0,
    cotangentToCLM_apply_vec, ← DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_dualToCotangent, hcot]
  exact cotangentCov_metricDuality (I := I) g₀
    ((X.contMDiff x).mdifferentiableAt (by norm_num)) v0 w

private lemma clm_sub_add_cancel {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (φ : V →L[ℝ] ℝ) (a b c : V) :
    φ (a - b + c) - φ a = φ (-b) + φ c := by
  rw [map_add, map_sub, map_neg]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] [BoundarylessManifold I M] in
private lemma cotangentToCLM_tensorCovDerivAt_sharpFlatEndoCc_eq
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 1 I x) (v0 w : TangentSpace I x) :
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I)
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          CovariantGradient.tensorCovDerivAt (I := I) (M := M) g₀ 1 1
            (sharpFlatEndoCc (I := I) g₀ g₁) x
              (tangentSpaceModelContinuousLinearEquiv (I := I) x v0)) D) w =
      g₀.inner x (flatTermVec (I := I) g₀ g₁ true x D v0) w
        + g₀.inner x (flatTermVec (I := I) g₀ g₁ false x D v0) w := by
  classical
  obtain ⟨Dsec, hDsecx⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := Tensor0SModel 1 ℝ E) (V := fun y : M => Tensor0SSpace 1 I y)
    (n := (⊤ : ℕ∞)) x D
  set X : Π b : M, TangentSpace I b :=
    fun b : M => inverseMetricSharpFib (I := I) g₁ b (Dsec b) with hX
  have hXsmooth : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y (X y)) :=
    ContMDiff.clm_bundle_apply (b := id)
      (inverseMetricSharpField_contMDiff (I := I) g₁) Dsec.contMDiff
  have hXmd : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y (X y)) x :=
    (hXsmooth x).mdifferentiableAt (by norm_num)
  have hDcotmd : MDiffAtCotangent (I := I)
      (fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (Dsec b)) x := by
    have h1 : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun b : M => TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun z : M => TangentSpace I z →L[ℝ] ℝ) b
          (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (Dsec b))) :=
      cotangentToCLMField_contMDiff (I := I) Dsec
    exact (h1 x).mdifferentiableAt (by norm_num)
  have hflatpar :
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I)
          (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g₀)
            (fun y : M => DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ y (X y)) x v0) w =
        g₀.inner x ((leviCivitaConnection (I := I) g₀).toFun X x v0) w := by
    exact cotangentToCLM_tensor0SDeriv_metricFlat (I := I) g₀
      { toFun := X, contMDiff_toFun := hXsmooth } x v0 w
  have hsecondterm :
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I)
          (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (inverseMetricSharpFib (I := I) g₁ x
            (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g₀)
              Dsec x v0))) w =
        g₀.inner x (inverseMetricSharpFib (I := I) g₁ x
          (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I)
            ((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
              (fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (Dsec b)) x v0))) w := by
    rw [tensor0SDeriv_one_D_eq_dualToCotangent_cotangentCov (I := I) g₀ Dsec x v0,
      cotangentToCLM_apply_vec, ← DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply, DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM]
  have hcross := DifferentialGeometry.Geometry.Connection.covGrad_inverseMetricSharpFib_cross
    (I := I) g₀ g₁ (fun b : M => Dsec b) hXmd hDcotmd v0
  rw [← hDsecx]
  calc
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I)
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          CovariantGradient.tensorCovDerivAt (I := I) (M := M) g₀ 1 1
            (sharpFlatEndoCc (I := I) g₀ g₁) x
              (tangentSpaceModelContinuousLinearEquiv (I := I) x v0)) (Dsec x)) w =
        DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I)
          (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g₀)
              (fun y : M => DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ y
                (inverseMetricSharpFib (I := I) g₁ y (Dsec y))) x v0
            - DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (inverseMetricSharpFib (I := I) g₁ x
                (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 1
                  (leviCivitaConnection (I := I) g₀) Dsec x v0))) w :=
      congrArg (fun α : Tensor0SSpace 1 I x => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) α w)
        (sharpFlat_tensorCovDerivAt_homSplit (I := I) g₀ g₁ Dsec x v0)
    _ = g₀.inner x ((leviCivitaConnection (I := I) g₀).toFun X x v0) w -
        g₀.inner x (inverseMetricSharpFib (I := I) g₁ x
          (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I)
            ((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
              (fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (Dsec b)) x v0))) w := by
      rw [cotangentToCLM_sub, sub_apply, hflatpar, hsecondterm]
    _ = g₀.inner x (flatTermVec (I := I) g₀ g₁ true x (Dsec x) v0) w +
        g₀.inner x (flatTermVec (I := I) g₀ g₁ false x (Dsec x) v0) w := by
      rw [hX, hcross]
      exact clm_sub_add_cancel ((g₀.inner x).flip w) _ _ _

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma toModel_tensor0SOne_eq_cotangentToCLM (x : M)
    (α : Tensor0SSpace 1 I x) (w : Fin 1 → E) :
    Tensor0SSpace.toModel α w = DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) α
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 0)) := by
  rw [Tensor0SSpace.toModel_apply_model_vector, cotangentToCLM_apply_vec]
  congr 1
  funext i; fin_cases i; rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma raisedKoszulPairing_covariantDerivative02_eval
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (om : Cₛ^∞⟮I; Tensor0SModel 1 ℝ E, (fun x : M => Tensor0SSpace 1 I x)⟯)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g₀)
          (fun y : M => raisedKoszulPairing (I := I) g₀ g₁ y (om y)) x (X x))
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)]) =
      NormedSpace.fromTangentSpace
          (om x (fun _ : Fin 1 => raisedKoszulVec (I := I) g₀ g₁ x (Y x) (Z x)))
          (mfderiv I 𝓘(ℝ)
            (fun b : M => om b (fun _ : Fin 1 => raisedKoszulVec (I := I) g₀ g₁ b (Y b) (Z b))) x
              (X x))
        - om x (fun _ : Fin 1 =>
            raisedKoszulVec (I := I) g₀ g₁ x ((leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x (X x))
              (Z x))
        - om x (fun _ : Fin 1 =>
            raisedKoszulVec (I := I) g₀ g₁ x (Y x)
              ((leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x (X x)))
      := by
  classical
  set V : Π b : M, Tensor0SSpace 2 I b :=
    fun b => raisedKoszulPairing (I := I) g₀ g₁ b (om b) with hVdef
  have hV : DifferentialGeometry.Geometry.Connection.TensorSectionMDiffAt (I := I) 2 V x :=
    tensorSectionMDiffAt_raisedKoszulPairing (I := I) g₀ g₁ om x
  set W₁ : Π b : M, Tensor0SSpace 1 I b :=
    fun b => Tensor0SBridge.curriedSection I M V b (Y b) with hW₁
  have hW₁_mdiff : DifferentialGeometry.Geometry.Connection.TensorSectionMDiffAt
    (I := I) 1 W₁ x := by
    have hY' : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
        (fun y => TotalSpace.mk' E (E := TangentSpace I) y (Y y)) x :=
      Y.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    unfold DifferentialGeometry.Geometry.Connection.TensorSectionMDiffAt
    have hCurried :=
      DifferentialGeometry.Geometry.Connection.mdifferentiableAt_curriedSection_of_section
      (I := I) (M := M) 1 V hV
    exact MDifferentiableAt.clm_bundle_apply (𝕜 := ℝ)
      (F₁ := E) (F₂ := Tensor0SModel 1 ℝ E)
      (E₁ := fun b : M => TangentSpace I b)
      (E₂ := fun b : M => Tensor0SSpace 1 I b)
      (IM := I) (IB := I)
      (b := id) (ϕ := fun y : M => Tensor0SBridge.curriedSection I M V y)
      (v := fun y : M => Y y) hCurried hY'
  have hpeel1 :=
    DifferentialGeometry.Geometry.Connection.tensor0SCovariantDerivative_succ_consEval_peel
    (I := I) (M := M) g₀ 1 V hV Y (X x)
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)]
  have hpeel2 :=
    DifferentialGeometry.Geometry.Connection.tensor0SCovariantDerivative_succ_consEval_peel
    (I := I) (M := M) g₀ 0 W₁ hW₁_mdiff Z (X x) (fun i => Fin.elim0 i)
  have hbase : Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 0 (leviCivitaConnection (I := I) g₀)
          (fun b : M => Tensor0SBridge.curriedSection I M W₁ b (Z b)) x (X x))
        (fun i => Fin.elim0 i) =
      NormedSpace.fromTangentSpace
        (om x (fun _ : Fin 1 => raisedKoszulVec (I := I) g₀ g₁ x (Y x) (Z x)))
        (mfderiv I 𝓘(ℝ)
          (fun b : M => om b (fun _ : Fin 1 => raisedKoszulVec (I := I) g₀ g₁ b (Y b) (Z b))) x
            (X x)) := by
    rw [DifferentialGeometry.Geometry.Connection.tensor0SCovariantDerivative_zero_toModel_apply
      (I := I) (M := M) g₀
      (fun b : M => Tensor0SBridge.curriedSection I M W₁ b (Z b)) x (X x)]
    refine congrArg (fun g => NormedSpace.fromTangentSpace (g x)
      ((mfderiv I 𝓘(ℝ, ℝ) g x) (X x))) ?_
    funext b
    rw [DifferentialGeometry.Geometry.Connection.scalarFn_eq_toModel_elim0 (I := I) (M := M)]
    show Tensor0SSpace.toModel
        (Tensor0SBridge.curriedSection I M W₁ b (Z b))
        (fun i => Fin.elim0 i) = _
    rw [DifferentialGeometry.Geometry.Connection.Realization.curriedSection_apply (s := 0) (T := W₁)]
    rw [Multilinear.Bundle.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
          (T := W₁ b) (v0 := Z b) (vs := (fun i => Fin.elim0 i))]
    change Tensor0SSpace.toModel (Tensor0SBridge.curriedSection I M V b (Y b))
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b (Z b))
          (fun i => Fin.elim0 i)) = _
    rw [DifferentialGeometry.Geometry.Connection.Realization.curriedSection_apply (s := 1) (T := V)]
    rw [Multilinear.Bundle.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
          (T := V b) (v0 := Y b)
          (vs := Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b (Z b))
            (fun i => Fin.elim0 i))]
    simp only [hVdef]
    rw [Tensor0SSpace.toModel_apply_model_vector]
    rfl
  have hcorr2 : Tensor0SSpace.toModel (W₁ x)
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
            ((leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x (X x)))
          (fun i => Fin.elim0 i)) =
      om x (fun _ : Fin 1 =>
        raisedKoszulVec (I := I) g₀ g₁ x (Y x)
          ((leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x (X x)))
      := by
    have hW₁x : W₁ x = Tensor0SBridge.curriedSection I M V x (Y x) := rfl
    rw [hW₁x, DifferentialGeometry.Geometry.Connection.Realization.curriedSection_apply]
    rw [Multilinear.Bundle.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
      (T := V x) (v0 := Y x)
      (vs := Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x (X x)))
        (fun i => Fin.elim0 i))]
    simp only [hVdef]
    rw [Tensor0SSpace.toModel_apply_model_vector]
    rfl
  have hcorr1 : Tensor0SSpace.toModel (V x)
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
            ((leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x (X x)))
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x))
            (fun i => Fin.elim0 i))) =
      om x (fun _ : Fin 1 =>
        raisedKoszulVec (I := I) g₀ g₁ x ((leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x (X x))
          (Z x))
      := by
    simp only [hVdef]
    rw [Tensor0SSpace.toModel_apply_model_vector]
    rfl
  rw [hpeel1]
  rw [show (fun y : M => Tensor0SBridge.curriedSection I M V y (Y y)) = W₁ from rfl]
  rw [show (![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)] : Fin 1 → E) =
      Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x))
        (fun i => Fin.elim0 i) from by
    funext k; refine Fin.cases rfl (fun j => j.elim0) k]
  rw [hpeel2, hbase, hcorr2, hcorr1]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [SigmaCompactSpace M] in
private lemma raisedKoszulPairing_covariantDerivative01_eval
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (om : Cₛ^∞⟮I; Tensor0SModel 1 ℝ E, (fun x : M => Tensor0SSpace 1 I x)⟯)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    raisedKoszulPairing (I := I) g₀ g₁ x
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g₀)
          (fun y : M => om y) x (X x))
        (Fin.cons (Y x) ![Z x]) =
      NormedSpace.fromTangentSpace
          (om x (fun _ : Fin 1 => raisedKoszulVec (I := I) g₀ g₁ x (Y x) (Z x)))
          (mfderiv I 𝓘(ℝ)
            (fun b : M => om b (fun _ : Fin 1 => raisedKoszulVec (I := I) g₀ g₁ b (Y b) (Z b))) x
              (X x))
        - om x (fun _ : Fin 1 =>
            (leviCivitaConnection (I := I) g₀).toFun
              (fun b => raisedKoszulVec (I := I) g₀ g₁ b (Y b) (Z b)) x (X x)) := by
  classical
  have hWYZ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b
        (raisedKoszulVec (I := I) g₀ g₁ b (Y b) (Z b))) :=
    raisedKoszulVec_contMDiff (I := I) g₀ g₁ Y.contMDiff Z.contMDiff
  set WYZ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ContMDiffSection.mk (fun b : M => raisedKoszulVec (I := I) g₀ g₁ b (Y b) (Z b)) hWYZ with
      hWYZdef
  have hom_mdiff : DifferentialGeometry.Geometry.Connection.TensorSectionMDiffAt (I := I) 1
    (fun y : M => om y) x :=
    om.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hpeel :=
    DifferentialGeometry.Geometry.Connection.tensor0SCovariantDerivative_succ_consEval_peel
    (I := I) (M := M) g₀ 0 (fun y : M => om y) hom_mdiff WYZ (X x) (fun i => Fin.elim0 i)
  have hLHS : raisedKoszulPairing (I := I) g₀ g₁ x
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g₀)
          (fun y : M => om y) x (X x))
        (Fin.cons (Y x) ![Z x]) =
      Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g₀)
          (fun y : M => om y) x (X x))
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (WYZ x))
          (fun i => Fin.elim0 i)) := by
    rw [raisedKoszulPairing_apply]
    rw [Tensor0SSpace.toModel_apply_model_vector]
    refine congrArg _ ?_
    funext k
    refine Fin.cases ?_ (fun j => j.elim0) k
    rw [hWYZdef]
    rfl
  rw [hLHS, hpeel]
  have hbase : Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 0 (leviCivitaConnection (I := I) g₀)
          (fun y : M => Tensor0SBridge.curriedSection I M (fun y : M => om y) y (WYZ y)) x (X x))
        (fun i => Fin.elim0 i) =
      NormedSpace.fromTangentSpace
        (om x (fun _ : Fin 1 => raisedKoszulVec (I := I) g₀ g₁ x (Y x) (Z x)))
        (mfderiv I 𝓘(ℝ)
          (fun b : M => om b (fun _ : Fin 1 => raisedKoszulVec (I := I) g₀ g₁ b (Y b) (Z b))) x
            (X x)) := by
    rw [DifferentialGeometry.Geometry.Connection.tensor0SCovariantDerivative_zero_toModel_apply
      (I := I) (M := M) g₀
      (fun y : M => Tensor0SBridge.curriedSection I M (fun y : M => om y) y (WYZ y)) x (X x)]
    refine congrArg (fun g => NormedSpace.fromTangentSpace (g x)
      ((mfderiv I 𝓘(ℝ, ℝ) g x) (X x))) ?_
    funext b
    rw [DifferentialGeometry.Geometry.Connection.scalarFn_eq_toModel_elim0 (I := I) (M := M)]
    show Tensor0SSpace.toModel
        (Tensor0SBridge.curriedSection I M (fun y : M => om y) b (WYZ b))
        (fun i => Fin.elim0 i) = _
    rw [DifferentialGeometry.Geometry.Connection.Realization.curriedSection_apply (s := 0) (T := fun y : M => om y)]
    rw [Multilinear.Bundle.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
      (T := om b) (v0 := WYZ b) (vs := (fun i => Fin.elim0 i))]
    rw [Tensor0SSpace.toModel_apply_model_vector]
    refine congrArg _ ?_
    funext k
    refine Fin.cases ?_ (fun j => j.elim0) k
    rw [hWYZdef]
    rfl
  have hcorr : Tensor0SSpace.toModel ((fun y : M => om y) x)
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
            ((leviCivitaConnection (I := I) g₀).toFun (fun b => WYZ b) x (X x)))
          (fun i => Fin.elim0 i))
          =
      om x (fun _ : Fin 1 =>
        (leviCivitaConnection (I := I) g₀).toFun
          (fun b => raisedKoszulVec (I := I) g₀ g₁ b (Y b) (Z b)) x (X x)) := by
    change Tensor0SSpace.toModel (om x)
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
            ((leviCivitaConnection (I := I) g₀).toFun (fun b => WYZ b) x (X x)))
          (fun i => Fin.elim0 i)) = _
    rw [Tensor0SSpace.toModel_apply_model_vector]
    refine congrArg _ ?_
    funext k
    refine Fin.cases ?_ (fun j => j.elim0) k
    rw [hWYZdef]
    rfl
  rw [hbase, hcorr]

def covDerivRaisedKoszulVec (g₀ g₁ : SmoothRiemannianMetric I M)
    (X Y Z : Π b : M, TangentSpace I b) (x : M) : TangentSpace I x :=
  (leviCivitaConnection (I := I) g₀).toFun (fun b => raisedKoszulVec (I := I) g₀ g₁ b (Y b) (Z b)) x (X x)
    - raisedKoszulVec (I := I) g₀ g₁ x ((leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x (X x)) (Z x)
    - raisedKoszulVec (I := I) g₀ g₁ x (Y x)
        ((leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x (X x))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem raisedKoszul_covGrad_eq_covDerivRaisedKoszulVec
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (om : Cₛ^∞⟮I; Tensor0SModel 1 ℝ E, (fun x : M => Tensor0SSpace 1 I x)⟯)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (raisedKoszul (I := I) g₀ g₁)).toSection x)
          (om x))
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x))
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)])) =
      om x (fun _ : Fin 1 => covDerivRaisedKoszulVec (I := I) g₀ g₁ X Y Z x) := by
  classical
  rw [CovariantGradient.covGrad_toSection_apply_eval (I := I) (M := M) g₀ 1 2 (raisedKoszul (I := I) g₀ g₁) x
    (om x) (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x))
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)]))]
  rw [show (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x))
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)]) : Fin 3 → E) 0 =
      tangentSpaceModelContinuousLinearEquiv (I := I) x (X x) from rfl]
  rw [show Matrix.vecTail
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x))
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)]) : Fin 3 → E) =
        Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)] from by
      funext k; simp only [Matrix.vecTail, Function.comp]
      refine Fin.cases rfl (fun j => ?_) k
      refine Fin.cases rfl (fun j' => ?_) j
      exact j'.elim0]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
      CovariantGradient.tensorCovDerivAt (I := I) (M := M) g₀ 1 2 (raisedKoszul (I := I) g₀ g₁) x
        (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x))) (om x)
      = _ from raisedKoszul_tensorCovDerivAt_homSplit (I := I) g₀ g₁ om X x]
  rw [show Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g₀)
            (fun y : M => raisedKoszulPairing (I := I) g₀ g₁ y (om y)) x (X x) -
          raisedKoszulPairing (I := I) g₀ g₁ x
            (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g₀)
              (fun y : M => om y) x (X x)))
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)]) =
      Tensor0SSpace.toModel
          (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g₀)
            (fun y : M => raisedKoszulPairing (I := I) g₀ g₁ y (om y)) x (X x))
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)])
        - Tensor0SSpace.toModel
            (raisedKoszulPairing (I := I) g₀ g₁ x
              (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g₀)
                (fun y : M => om y) x (X x)))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
              ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)]) from by
      rw [Tensor0SSpace.toModel_sub]; rfl]
  rw [raisedKoszulPairing_covariantDerivative02_eval (I := I) g₀ g₁ om X Y Z x]
  rw [show Tensor0SSpace.toModel
        (raisedKoszulPairing (I := I) g₀ g₁ x
          (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g₀)
            (fun y : M => om y) x (X x)))
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)]) =
      raisedKoszulPairing (I := I) g₀ g₁ x
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g₀)
          (fun y : M => om y) x (X x))
        (Fin.cons (Y x) ![Z x]) from by
      rw [Tensor0SSpace.toModel_apply_model_vector]
      congr 1]
  rw [raisedKoszulPairing_covariantDerivative01_eval (I := I) g₀ g₁ om X Y Z x]
  have hvec : covDerivRaisedKoszulVec (I := I) g₀ g₁ X Y Z x =
      (leviCivitaConnection (I := I) g₀).toFun (fun b => raisedKoszulVec (I := I) g₀ g₁ b (Y b) (Z b)) x (X x)
        - raisedKoszulVec (I := I) g₀ g₁ x
            ((leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x (X x)) (Z x)
        - raisedKoszulVec (I := I) g₀ g₁ x (Y x)
            ((leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x (X x)) := rfl
  rw [show (fun _ : Fin 1 => covDerivRaisedKoszulVec (I := I) g₀ g₁ X Y Z x)
      = (fun _ : Fin 1 =>
          (leviCivitaConnection (I := I) g₀).toFun (fun b => raisedKoszulVec (I := I) g₀ g₁ b (Y b) (Z b)) x
            (X x)
            - raisedKoszulVec (I := I) g₀ g₁ x
                ((leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x (X x)) (Z x)
            - raisedKoszulVec (I := I) g₀ g₁ x (Y x)
                ((leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x (X x)))
      from by funext k; rw [hvec]]
  rw [ConnectionDifference.tensor0SOne_apply_sub (I := I) x (om x), ConnectionDifference.tensor0SOne_apply_sub (I := I) x (om x)]
  ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem covGrad_sharpFlatEndoCc_eq_terms (g₀ g₁ : SmoothRiemannianMetric I M) :
    CovariantGradient.covGrad (I := I) (M := M) g₀ 1 1 (sharpFlatEndoCc (I := I) g₀ g₁) =
      flatTermCc (I := I) g₀ g₁ true + flatTermCc (I := I) g₀ g₁ false := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective (I := I) (M := M)
  apply ContinuousMultilinearMap.ext
  intro v
  rw [CovariantGradient.covGrad_toSection_apply_eval (I := I) (M := M) g₀ 1 1 (sharpFlatEndoCc (I := I) g₀ g₁) x D v]
  rw [toModel_tensor0SOne_eq_cotangentToCLM (I := I) x
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        CovariantGradient.tensorCovDerivAt (I := I) (M := M) g₀ 1 1 (sharpFlatEndoCc (I := I) g₀ g₁) x (v 0)) D)
      (Matrix.vecTail v)]
  rw [show (Matrix.vecTail v) 0 = v 1 from rfl]
  rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I)
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          CovariantGradient.tensorCovDerivAt (I := I) (M := M) g₀ 1 1
            (sharpFlatEndoCc (I := I) g₀ g₁) x (v 0)) D)
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) =
      g₀.inner x
          (flatTermVec (I := I) g₀ g₁ true x D
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) +
        g₀.inner x
          (flatTermVec (I := I) g₀ g₁ false x D
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) from by
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using
        cotangentToCLM_tensorCovDerivAt_sharpFlatEndoCc_eq (I := I) g₀ g₁ x D
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))]
  have hRHS : Tensor0SSpace.toModel
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
          (flatTermCc (I := I) g₀ g₁ true + flatTermCc (I := I) g₀ g₁ false).toSection x) D) v
      = g₀.inner x
          (flatTermVec (I := I) g₀ g₁ true x D
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
        + g₀.inner x
          (flatTermVec (I := I) g₀ g₁ false x D
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) := by
    rw [show ((flatTermCc (I := I) g₀ g₁ true + flatTermCc (I := I) g₀ g₁ false).toSection x)
          = (flatTermCc (I := I) g₀ g₁ true).toSection x
            + (flatTermCc (I := I) g₀ g₁ false).toSection x from by
      rw [SmoothCcTensor.toSection_add]; rfl]
    rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
          ((flatTermCc (I := I) g₀ g₁ true).toSection x
            + (flatTermCc (I := I) g₀ g₁ false).toSection x)) D
        = (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
            (flatTermCc (I := I) g₀ g₁ true).toSection x) D
          + (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
            (flatTermCc (I := I) g₀ g₁ false).toSection x) D from rfl]
    rw [Tensor0SSpace.toModel_add, add_apply]
    rw [flatTermCc_toSection, flatTermCc_toSection]
    rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
          flatTermFib (I := I) g₀ g₁ true x) D = flatTermPairing (I := I) g₀ g₁ true x D from rfl]
    rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
          flatTermFib (I := I) g₀ g₁ false x) D = flatTermPairing (I := I) g₀ g₁ false x D from rfl]
    rw [Tensor0SSpace.toModel_apply_model_vector, Tensor0SSpace.toModel_apply_model_vector]
    rfl
  rw [hRHS]

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_diagonalProductGrid_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (j : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ≤
      diagonalGridGrowthFactor (E := E) j *
        ∑ i ∈ Finset.range (j + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i (raisedKoszul (I := I) g₀ g₁)).toSection x) *
            ∑ l ∈ Finset.range (j + 1 - i),
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l
                  (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x) := by
  rw [connectionDifferenceSection_eq_operatorFieldComposition_raisedKoszul_sharpFlatEndoCc (I := I) g₀ g₁]
  exact riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
    (I := I) (M := M) g₀ j 1 1 2
    (raisedKoszul (I := I) g₀ g₁) (sharpFlatEndoCc (I := I) g₀ g₁) x

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (j : ℕ) (x : M)
    (B S : ℕ → ℝ)
    (hKos : ∀ i ≤ j,
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i (raisedKoszul (I := I) g₀ g₁)).toSection x) ≤ B i)
    (hSharp : ∀ l ≤ j,
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l
            (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x) ≤ S l)
    (hS0 : ∀ l, 0 ≤ S l) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ≤
      diagonalGridGrowthFactor (E := E) j *
        ∑ i ∈ Finset.range (j + 1), B i * ∑ l ∈ Finset.range (j + 1 - i), S l := by
  refine (riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_diagonalProductGrid_le (I := I)
    (M := M)
    g₀ g₁ j x).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) j)
  refine Finset.sum_le_sum (fun i hi => ?_)
  have hile : i ≤ j := by simp only [Finset.mem_range] at hi; omega
  have hKi_nn : (0 : ℝ) ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i (raisedKoszul (I := I) g₀ g₁)).toSection x) :=
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (2 + i) x _
  have hinner : (∑ l ∈ Finset.range (j + 1 - i),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l
            (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x)) ≤
      ∑ l ∈ Finset.range (j + 1 - i), S l := by
    refine Finset.sum_le_sum (fun l hl => ?_)
    have hlj : l ≤ j := by simp only [Finset.mem_range] at hl; omega
    exact hSharp l hlj
  have hinnerS_nn : (0 : ℝ) ≤ ∑ l ∈ Finset.range (j + 1 - i), S l :=
    Finset.sum_nonneg (fun l _ => hS0 l)
  calc riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i (raisedKoszul (I := I) g₀ g₁)).toSection x) *
        ∑ l ∈ Finset.range (j + 1 - i),
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l
              (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x)
      ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i (raisedKoszul (I := I) g₀ g₁)).toSection x) *
          ∑ l ∈ Finset.range (j + 1 - i), S l :=
        mul_le_mul_of_nonneg_left hinner hKi_nn
    _ ≤ B i * ∑ l ∈ Finset.range (j + 1 - i), S l :=
        mul_le_mul_of_nonneg_right (hKos i hile) hinnerS_nn

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem riemannianFiberNormSq_iteratedCovGrad_sharpFlatEndoCc_succ_le_terms
    (g₀ g₁ : SmoothRiemannianMetric I M) (m : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + (m + 1)) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 (m + 1)
          (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x) ≤
      2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 ((1 + 1) + m) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 m
              (flatTermCc (I := I) g₀ g₁ true)).toSection x) +
        2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 ((1 + 1) + m) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 m
              (flatTermCc (I := I) g₀ g₁ false)).toSection x) := by
  rw [← Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_db (I := I) (M := M) g₀ 1 1 m
    (sharpFlatEndoCc (I := I) g₀ g₁) x]
  rw [covGrad_sharpFlatEndoCc_eq_terms (I := I) g₀ g₁]
  rw [iteratedCovGrad_add]
  exact riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 1 ((1 + 1) + m) x _ _

private lemma diagonalGrid_power_closure (G Bc : ℝ) (hG : 0 ≤ G) (hB : 0 ≤ Bc)
    (j : ℕ) (r : ℝ) (hr : 1 ≤ r) (Q : ℕ → ℝ)
    (hQ_nn : ∀ i, 0 ≤ Q i)
    (hQ_le : ∀ i ≤ j, Q i ≤ Bc * r ^ (2 * (i + 1))) :
    G * ∑ i ∈ Finset.range (j + 1), Q i *
        ∑ l ∈ Finset.range (j + 1 - i), Q l ≤
      (G * (↑(j + 1) * Bc) ^ 2) * r ^ (2 * (j + 2)) := by
  have hBr_nn : ∀ k, 0 ≤ Bc * r ^ (2 * (k + 1)) := fun k => by positivity
  have hcell : ∀ i ∈ Finset.range (j + 1),
      Q i * ∑ l ∈ Finset.range (j + 1 - i), Q l ≤
        (↑(j + 1) * Bc ^ 2) * r ^ (2 * (j + 2)) := by
    intro i hi
    have hij : i ≤ j := by simp only [Finset.mem_range] at hi; omega
    have hQi : Q i ≤ Bc * r ^ (2 * (i + 1)) := hQ_le i hij
    have hQi_nn : 0 ≤ Q i := hQ_nn i
    have hinner : ∑ l ∈ Finset.range (j + 1 - i), Q l ≤
        ↑(j + 1) * (Bc * r ^ (2 * (j - i + 1))) := by
      have hterm : ∀ l ∈ Finset.range (j + 1 - i),
          Q l ≤ Bc * r ^ (2 * (j - i + 1)) := by
        intro l hl
        have hlj : l ≤ j - i := by simp only [Finset.mem_range] at hl; omega
        have hlj' : l ≤ j := by omega
        refine le_trans (hQ_le l hlj') ?_
        refine mul_le_mul_of_nonneg_left ?_ hB
        exact pow_le_pow_right₀ hr (by omega)
      refine le_trans (Finset.sum_le_card_nsmul _ _ _ hterm) ?_
      rw [Finset.card_range, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hBr_nn _)
      exact_mod_cast Nat.cast_le.mpr (by omega : j + 1 - i ≤ j + 1)
    have hinner_nn : 0 ≤ ∑ l ∈ Finset.range (j + 1 - i), Q l :=
      Finset.sum_nonneg (fun l _ => hQ_nn l)
    calc Q i * ∑ l ∈ Finset.range (j + 1 - i), Q l
        ≤ (Bc * r ^ (2 * (i + 1))) * (↑(j + 1) * (Bc * r ^ (2 * (j - i + 1)))) :=
          mul_le_mul hQi hinner hinner_nn (hBr_nn _)
      _ = (↑(j + 1) * Bc ^ 2) * (r ^ (2 * (i + 1)) * r ^ (2 * (j - i + 1))) := by ring
      _ ≤ (↑(j + 1) * Bc ^ 2) * r ^ (2 * (j + 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← pow_add]
          exact pow_le_pow_right₀ hr (by omega)
  have hsum : ∑ i ∈ Finset.range (j + 1), Q i *
        ∑ l ∈ Finset.range (j + 1 - i), Q l ≤
      ↑(j + 1) * ((↑(j + 1) * Bc ^ 2) * r ^ (2 * (j + 2))) := by
    refine le_trans (Finset.sum_le_sum hcell) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc G * ∑ i ∈ Finset.range (j + 1), Q i *
          ∑ l ∈ Finset.range (j + 1 - i), Q l
      ≤ G * (↑(j + 1) * ((↑(j + 1) * Bc ^ 2) * r ^ (2 * (j + 2)))) :=
        mul_le_mul_of_nonneg_left hsum hG
    _ = (G * (↑(j + 1) * Bc) ^ 2) * r ^ (2 * (j + 2)) := by ring

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem norm_iteratedCovGrad_two_ccTensor02Symm_le
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) (x : M) :
    letI instTens : Bundle.RiemannianBundle
        (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I y) :=
      DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 4
    letI : ∀ y : M, NormedAddCommGroup (DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I y) :=
      fun y => JetTower.tensorRSRiemannianNormedAddCommGroup (I := I) 0 4 (h := instTens) y
    ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T)).toSection x :
        DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I x)‖ ≤
      ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T).toSection x :
          DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I x)‖ := by
  let instTens : Bundle.RiemannianBundle
      (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I y) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 4
  let : ∀ y : M, NormedAddCommGroup (DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I y) :=
    fun y => JetTower.tensorRSRiemannianNormedAddCommGroup (I := I) 0 4 (h := instTens) y
  have h := DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_ccTensor02Symm_le
    (I := I) (M := M) g₀ T 2 x
  rw [riemannianFiberNormSq_eq_bundle_norm_sq (I := I) (M := M) g₀ 0 4 x,
    riemannianFiberNormSq_eq_bundle_norm_sq (I := I) (M := M) g₀ 0 4 x] at h
  exact le_of_sq_le_sq h (norm_nonneg _)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem covDerivConnectionDifference_g1inner_eq_half_secondCovGrad_sub_connectionDifferenceSq
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (hg₁ : ∀ (b : M) (u w : TangentSpace I b),
      g₁.inner b u w = g₀.inner b u w + ccTensorBilinSymm (I := I) g₀ T b u w)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : M) (ζ : TangentSpace I x) :
    g₁.inner x
        (covDerivConnectionDifference (I := I) g₀ g₁ (fun b => X b) (fun b => Z b) (fun b => Y b) x) ζ =
      (1 / 2 : ℝ) *
        ( Tensor0SSpace.eval
            (unitEvalSection (I := I) (M := M) g₀ 4
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T)) x)
            ![X x, Z x, Y x, ζ]
        + Tensor0SSpace.eval
            (unitEvalSection (I := I) (M := M) g₀ 4
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T)) x)
            ![X x, Y x, Z x, ζ]
        - Tensor0SSpace.eval
            (unitEvalSection (I := I) (M := M) g₀ 4
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T)) x)
            ![X x, ζ, Z x, Y x]
              )
      - g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x) (Z x))
          (inverseMetricSharpFib (I := I) g₁ x
            (RicciDeTurck.SectionDifference.koszulCovGradCovec (I := I) (M := M) g₀ g₁ X
              ⟨smoothExtensionTangent (I := I) x ζ,
                smoothExtensionTangent_contMDiff (I := I) x ζ⟩ x))
      - g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
            (inverseMetricSharpFib (I := I) g₁ x
              (RicciDeTurck.SectionDifference.koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y x)) (X x)) ζ := by
  rw [covDerivConnectionDifference_g1inner_eq_secondCovGrad_lowerTerms (I := I) (M := M) g₀ g₁ X Y Z x ζ]
  have hbil := RicciDeTurck.SectionDifference.smoothCcTensorBilinForm_ccTensor02Symm_eq_metric_sub (I := I) (M := M) g₀ g₁ T hg₁
  have hTerm1 := RicciDeTurck.SectionDifference.koszulCovGradCovec_covDeriv_eq_secondCovGrad (I := I) (M := M) g₀ g₁
    (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T) hbil X Y Z x ζ
  have e1 : ((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
        (fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I)
          (RicciDeTurck.SectionDifference.koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x (X x)) ζ
      = (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (x := x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I)
            ((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
              (fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I)
                (RicciDeTurck.SectionDifference.koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x (X x)))) ζ := by
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_dualToCotangent, ContinuousLinearMap.coe_coe]
  rw [e1, hTerm1]
  rw [connectionDifferenceInner_g1_eq_half_covGrad_ccTensor02Symm (I := I) g₀ g₁ T hg₁ x
        (Y x) ((leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x (X x)) ζ]
  rw [connectionDifferenceInner_g1_eq_half_covGrad_ccTensor02Symm (I := I) g₀ g₁ T hg₁ x
        ((leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x (X x)) (Z x) ζ]
  have hcancel (a b c d e f p q r : ℝ) :
      p + (1 / 2 : ℝ) * (a + b + c + d - e - f) - q
          - (1 / 2 : ℝ) * (a + d - e)
          - (1 / 2 : ℝ) * (b + c - f) - r = p - q - r := by
    ring
  exact hcancel _ _ _ _ _ _ _ _ _




end DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference

end

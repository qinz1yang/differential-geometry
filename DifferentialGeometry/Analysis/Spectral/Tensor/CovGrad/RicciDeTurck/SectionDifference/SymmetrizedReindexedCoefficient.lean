module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Iterated.Linear
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.PrincipalEndomorphismTrace
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
import all DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
import all DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.PrincipalEndomorphismTrace
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.FunLike.IsApply
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.Abel
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Module
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.VectorBundle.Constructions

@[expose] public section

open DifferentialGeometry.Geometry.Connection.Realization DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck

section NormedSpaceModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

noncomputable def ccTensor02Symm (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) :
    SmoothCcTensor g₀ 0 2 :=
  (1 / 2 : ℝ) • (T + domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma unitModel_eq_ccTensorBilin (g₀ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) (b : M) (u w : TangentSpace I b) :
    unitModel (I := I) (M := M) g₀ 2 S b ![u, w] = smoothCcTensorBilinForm (I := I) g₀ S b u w := by
  rw [ccTensorBilin_apply (I := I) g₀ S b u w, ccTensorModel]
  rw [show ccTensorMultilinear (I := I) g₀ S b =
      (show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace 2 I b from S.toSection b)
        (unitZeroSec (I := I) (M := M) b) from rfl]
  rw [unitModel]
  refine congrArg _ ?_
  funext k
  fin_cases k <;> rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma ccTensorBilin_domDomCongrSection_swap (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (b : M) (u w : TangentSpace I b) :
    smoothCcTensorBilinForm (I := I) g₀
        (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T) b u w =
      smoothCcTensorBilinForm (I := I) g₀ T b w u := by
  rw [← unitModel_eq_ccTensorBilin (I := I) (M := M) g₀ _ b u w,
      ← unitModel_eq_ccTensorBilin (I := I) (M := M) g₀ T b w u]
  rw [domDomCongrSection_unitModel (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T b,
      ContinuousMultilinearMap.domDomCongr_apply]
  congr 1
  funext k
  fin_cases k <;> rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma ccTensorBilin_add (g₀ : SmoothRiemannianMetric I M)
    (S T : SmoothCcTensor g₀ 0 2) (b : M) (u w : TangentSpace I b) :
    smoothCcTensorBilinForm (I := I) g₀ (S + T) b u w =
      smoothCcTensorBilinForm (I := I) g₀ S b u w + smoothCcTensorBilinForm (I := I) g₀ T b u
        w := by
  rw [← unitModel_eq_ccTensorBilin (I := I) (M := M) g₀ (S + T) b u w,
      ← unitModel_eq_ccTensorBilin (I := I) (M := M) g₀ S b u w,
      ← unitModel_eq_ccTensorBilin (I := I) (M := M) g₀ T b u w]
  rw [DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_add
    (I := I) (M := M) g₀ 2 S T b, add_apply]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma ccTensorBilin_smul (g₀ : SmoothRiemannianMetric I M)
    (c : ℝ) (S : SmoothCcTensor g₀ 0 2) (b : M) (u w : TangentSpace I b) :
    smoothCcTensorBilinForm (I := I) g₀ (c • S) b u w =
      c * smoothCcTensorBilinForm (I := I) g₀ S b u w := by
  rw [ccTensorBilin_apply, ccTensorBilin_apply, ccTensorModel_smul,
    smul_apply, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem smoothCcTensorBilinForm_ccTensor02Symm (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (b : M) (u w : TangentSpace I b) :
    smoothCcTensorBilinForm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ T) b u w =
      ccTensorBilinSymm (I := I) g₀ T b u w := by
  rw [ccTensor02Symm, ccTensorBilin_smul, ccTensorBilin_add,
    ccTensorBilin_domDomCongrSection_swap (I := I) (M := M) g₀ T b u w,
    ccTensorBilinSymm_apply]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem ccTensor02Symm_eq_self (g₀ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2)
    (hsymm : ∀ (x : M) (u w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ S x u w = smoothCcTensorBilinForm (I := I) g₀ S x w u) :
    ccTensor02Symm (I := I) (M := M) g₀ S = S := by
  have hswap : domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) S = S := by
    refine smoothCcTensor_ext_of_unitModel (I := I) (M := M) g₀ (fun x => ?_)
    rw [domDomCongrSection_unitModel]
    refine ContinuousMultilinearMap.ext (fun v => ?_)
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    have hv : ∀ u w : TangentSpace I x,
        unitModel (I := I) (M := M) g₀ 2 S x ![u, w] =
          unitModel (I := I) (M := M) g₀ 2 S x ![w, u] := by
      intro u w
      rw [unitModel_eq_ccTensorBilin (I := I) (M := M) g₀ S x u w,
        unitModel_eq_ccTensorBilin (I := I) (M := M) g₀ S x w u]
      exact hsymm x u w
    have hveta : (fun i => v ((Equiv.swap (0 : Fin 2) 1) i)) = ![v 1, v 0] := by
      funext i
      fin_cases i <;> rfl
    have hveta' : v = ![v 0, v 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hveta]
    conv_rhs => rw [hveta']
    exact hv (v 1) (v 0)
  have htwo : S + S = (2 : ℝ) • S := (two_smul ℝ S).symm
  rw [ccTensor02Symm, hswap, htwo, smul_smul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem smoothCcTensorBilinForm_ccTensor02Symm_eq_metric_sub (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (hg₁ : ∀ (b : M) (u w : TangentSpace I b),
      g₁.inner b u w = g₀.inner b u w + ccTensorBilinSymm (I := I) g₀ T b u w)
    (b : M) (u w : TangentSpace I b) :
    smoothCcTensorBilinForm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ T) b u w =
      g₁.inner b u w - g₀.inner b u w := by
  rw [smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ T b u w, hg₁ b u w]
  ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma unitModel_domDomCongrSection_swap_add (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2) (x : M) :
    unitModel (I := I) (M := M) g₀ 2
        (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) (T + T')) x =
      unitModel (I := I) (M := M) g₀ 2
          (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T) x +
        unitModel (I := I) (M := M) g₀ 2
          (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T') x := by
  rw [domDomCongrSection_unitModel, domDomCongrSection_unitModel, domDomCongrSection_unitModel,
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_add]
  apply ContinuousMultilinearMap.ext
  intro m
  rw [ContinuousMultilinearMap.domDomCongr_apply, add_apply,
    add_apply, ContinuousMultilinearMap.domDomCongr_apply,
    ContinuousMultilinearMap.domDomCongr_apply]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma unitModel_domDomCongrSection_swap_smul (g₀ : SmoothRiemannianMetric I M)
    (c : ℝ) (T : SmoothCcTensor g₀ 0 2) (x : M) :
    unitModel (I := I) (M := M) g₀ 2
        (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) (c • T)) x =
      c • unitModel (I := I) (M := M) g₀ 2
        (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T) x := by
  rw [domDomCongrSection_unitModel, domDomCongrSection_unitModel]
  have hsmul : unitModel (I := I) (M := M) g₀ 2 (c • T) x =
      c • unitModel (I := I) (M := M) g₀ 2 T x := by
    simp only [unitModel]
    rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
      smul_apply, Tensor0SSpace.toModel_smul]
  rw [hsmul]
  apply ContinuousMultilinearMap.ext
  intro m
  rw [ContinuousMultilinearMap.domDomCongr_apply, smul_apply,
    smul_apply, ContinuousMultilinearMap.domDomCongr_apply]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem ccTensor02Symm_add (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2) :
    ccTensor02Symm (I := I) (M := M) g₀ (T + T') =
      ccTensor02Symm (I := I) (M := M) g₀ T + ccTensor02Symm (I := I) (M := M) g₀ T' := by
  apply smoothCcTensor_ext_of_unitModel
  intro x
  simp only [ccTensor02Symm, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_smul, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_add, unitModel_domDomCongrSection_swap_add]
  module

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem ccTensor02Symm_smul (g₀ : SmoothRiemannianMetric I M) (c : ℝ) (T : SmoothCcTensor g₀ 0 2) :
    ccTensor02Symm (I := I) (M := M) g₀ (c • T) = c • ccTensor02Symm (I := I) (M := M) g₀ T := by
  apply smoothCcTensor_ext_of_unitModel
  intro x
  simp only [ccTensor02Symm, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_smul, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_add, unitModel_domDomCongrSection_swap_smul]
  module

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem ccTensor02Symm_neg (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) :
    ccTensor02Symm (I := I) (M := M) g₀ (-T) = -ccTensor02Symm (I := I) (M := M) g₀ T := by
  have h := ccTensor02Symm_smul (I := I) (M := M) g₀ (-1 : ℝ) T
  rw [neg_one_smul, neg_one_smul] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem ccTensor02Symm_sub (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2) :
    ccTensor02Symm (I := I) (M := M) g₀ (T - T') =
      ccTensor02Symm (I := I) (M := M) g₀ T - ccTensor02Symm (I := I) (M := M) g₀ T' := by
  rw [sub_eq_add_neg, ccTensor02Symm_add, ccTensor02Symm_neg, sub_eq_add_neg]


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem ccTensor_ext_bilin (g : SmoothRiemannianMetric I M)
    {S S' : SmoothCcTensor g 0 2}
    (h : ∀ (x : M) (u w : TangentSpace I x),
      ccTensorBilin (I := I) g S x u w = ccTensorBilin (I := I) g S' x u w) :
    S = S' := by
  refine smoothCcTensor_ext_of_unitModel (I := I) (M := M) g (fun x => ?_)
  refine ContinuousMultilinearMap.ext (fun v => ?_)
  have key : ∀ W : SmoothCcTensor g 0 2,
      unitModel (I := I) (M := M) g 2 W x v =
        ccTensorBilin (I := I) g W x (v 0) (v 1) := by
    intro W
    rw [← unitModel_eq_ccTensorBilin (I := I) (M := M) g W x (v 0) (v 1)]
    congr 1
    funext k
    fin_cases k <;> rfl
  rw [key S, key S']
  exact h x (v 0) (v 1)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem bilin_ddc_swap (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) (b : M) (u w : TangentSpace I b) :
    ccTensorBilin (I := I) g
        (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) T) b u w =
      ccTensorBilin (I := I) g T b w u := by
  rw [← unitModel_eq_ccTensorBilin (I := I) (M := M) g
      (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) T) b u w,
    ← unitModel_eq_ccTensorBilin (I := I) (M := M) g T b w u,
    domDomCongrSection_unitModel (I := I) g (Equiv.swap (0 : Fin 2) 1) T b,
    ContinuousMultilinearMap.domDomCongr_apply]
  congr 1
  funext k
  fin_cases k <;> rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem ddc_swap_swap (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) :
    domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
        (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) T) = T := by
  refine ccTensor_ext_bilin (I := I) (M := M) g (fun x u w => ?_)
  rw [bilin_ddc_swap (I := I) (M := M) g, bilin_ddc_swap (I := I) (M := M) g]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma ccTensorBilin_sub (g : SmoothRiemannianMetric I M)
    (S T : SmoothCcTensor g 0 2) (x : M) (v w : TangentSpace I x) :
    ccTensorBilin (I := I) g (S - T) x v w =
      ccTensorBilin (I := I) g S x v w - ccTensorBilin (I := I) g T x v w := by
  change smoothCcTensorBilinForm (I := I) g (S - T) x v w =
    smoothCcTensorBilinForm (I := I) g S x v w -
      smoothCcTensorBilinForm (I := I) g T x v w
  rw [sub_eq_add_neg, ccTensorBilin_add]
  have hneg : smoothCcTensorBilinForm (I := I) g (-T) x v w =
      -smoothCcTensorBilinForm (I := I) g T x v w := by
    have h := ccTensorBilin_smul (I := I) g (-1 : ℝ) T x v w
    simpa using h
  rw [hneg]
  ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem ddc_swap_sub (g : SmoothRiemannianMetric I M)
    (A B : SmoothCcTensor g 0 2) :
    domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) (A - B) =
      domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) A -
        domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) B := by
  refine ccTensor_ext_bilin (I := I) (M := M) g (fun x u w => ?_)
  simp only [bilin_ddc_swap (I := I) (M := M) g,
    ccTensorBilin_sub (I := I) (M := M) g]
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem ccTensor02Symm_of_swap (g₀ : SmoothRiemannianMetric I M) {X : SmoothCcTensor g₀ 0 2}
    (h : domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) X = X) :
    ccTensor02Symm (I := I) (M := M) g₀ X = X := by
  simp only [ccTensor02Symm, ccTensor02Symm, h, ← two_smul ℝ X, smul_smul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem swap_ccTensor02Symm (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) :
    domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1)
        (ccTensor02Symm (I := I) (M := M) g₀ T) =
      ccTensor02Symm (I := I) (M := M) g₀ T := by
  refine ccTensor_ext_bilin (I := I) (M := M) g₀ (fun x u w => ?_)
  rw [bilin_ddc_swap (I := I) (M := M) g₀]
  simp only [smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀]
  exact ccTensorBilinSymm_symm (I := I) g₀ T x w u

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem ccTensor02Symm_idem (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) :
    ccTensor02Symm (I := I) (M := M) g₀ (ccTensor02Symm (I := I) (M := M) g₀ T) =
      ccTensor02Symm (I := I) (M := M) g₀ T :=
  ccTensor02Symm_of_swap (I := I) (M := M) g₀ (swap_ccTensor02Symm (I := I) (M := M) g₀ T)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem swap_of_ccTensor02Symm (g₀ : SmoothRiemannianMetric I M) {X : SmoothCcTensor g₀ 0 2}
    (h : ccTensor02Symm (I := I) (M := M) g₀ X = X) :
    domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) X = X := by
  conv_lhs => rw [← h]
  rw [swap_ccTensor02Symm (I := I) (M := M) g₀, h]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem bilin_symm_of_ccTensor02Symm (g₀ : SmoothRiemannianMetric I M)
    {X : SmoothCcTensor g₀ 0 2} (h : ccTensor02Symm (I := I) (M := M) g₀ X = X)
    (x : M) (v w : TangentSpace I x) :
    ccTensorBilin (I := I) g₀ X x v w = ccTensorBilin (I := I) g₀ X x w v := by
  conv_lhs => rw [← h]
  conv_rhs => rw [← h]
  rw [smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ X x v w,
    smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ X x w v,
    ccTensorBilinSymm_symm (I := I) g₀ X x v w]

end NormedSpaceModel

section InnerProductSpaceModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def alignedPrincipalEndoCrossMetric (g₀ gop gcov : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : E →ₗ[ℝ] E where
  toFun := fun v => tangentSpaceModelContinuousLinearEquiv (I := I) x
    (inverseMetricSharpFib (I := I) gop x
      (dualToCotangent (I := I)
        (((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
          (fun b => cotangentToCLM (I := I)
            (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v) :
          TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))
  map_add' := fun v v' => by
    let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
    let A := (cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
      (fun b => cotangentToCLM (I := I)
        (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x
    change e (inverseMetricSharpFib (I := I) gop x
        (dualToCotangent (I := I)
          ((A (e.symm (v + v')) : TangentSpace I x →L[ℝ] ℝ) :
            Module.Dual ℝ (TangentSpace I x)))) =
      e (inverseMetricSharpFib (I := I) gop x
          (dualToCotangent (I := I)
            ((A (e.symm v) : TangentSpace I x →L[ℝ] ℝ) :
              Module.Dual ℝ (TangentSpace I x)))) +
        e (inverseMetricSharpFib (I := I) gop x
          (dualToCotangent (I := I)
            ((A (e.symm v') : TangentSpace I x →L[ℝ] ℝ) :
              Module.Dual ℝ (TangentSpace I x))))
    rw [map_add, map_add]
    change e (inverseMetricSharpFib (I := I) gop x
        (dualToCotangent (I := I)
          (((A (e.symm v) : TangentSpace I x →L[ℝ] ℝ) :
              Module.Dual ℝ (TangentSpace I x)) +
            ((A (e.symm v') : TangentSpace I x →L[ℝ] ℝ) :
              Module.Dual ℝ (TangentSpace I x))))) = _
    rw [dualToCotangent_add, map_add, map_add]
  map_smul' := fun c v => by
    let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
    let A := (cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
      (fun b => cotangentToCLM (I := I)
        (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x
    change e (inverseMetricSharpFib (I := I) gop x
        (dualToCotangent (I := I)
          ((A (e.symm (c • v)) : TangentSpace I x →L[ℝ] ℝ) :
            Module.Dual ℝ (TangentSpace I x)))) =
      c • e (inverseMetricSharpFib (I := I) gop x
        (dualToCotangent (I := I)
          ((A (e.symm v) : TangentSpace I x →L[ℝ] ℝ) :
            Module.Dual ℝ (TangentSpace I x))))
    rw [map_smul, map_smul]
    change e (inverseMetricSharpFib (I := I) gop x
        (dualToCotangent (I := I)
          (c • ((A (e.symm v) : TangentSpace I x →L[ℝ] ℝ) :
            Module.Dual ℝ (TangentSpace I x))))) = _
    rw [dualToCotangent_smulC, map_smul, map_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
@[simp] private lemma alignedPrincipalEndoCcross_apply (g₀ gop gcov : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x) :
    alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov Z Y x
        (tangentSpaceModelContinuousLinearEquiv (I := I) x v) =
      tangentSpaceModelContinuousLinearEquiv (I := I) x
        (inverseMetricSharpFib (I := I) gop x
          (dualToCotangent (I := I)
            (((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
              (fun b => cotangentToCLM (I := I)
                (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x v :
              TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))) := by
  simp [alignedPrincipalEndoCrossMetric]

private def g1PrincipalVecCcross (g₀ gop gcov : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x) :
    TangentSpace I x :=
  inverseMetricSharpFib (I := I) gop x
    (dualToCotangent (I := I)
      (((cotangentCov (leviCivitaConnection (I := I) gop)).toFun
        (fun b => cotangentToCLM (I := I)
          (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x v :
        TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))

def alignCorrectionVecCrossMetric (g₀ gop gcov : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x) :
    TangentSpace I x :=
  inverseMetricSharpFib (I := I) gop x
    (dualToCotangent (I := I)
      (-(LinearMap.toContinuousLinearMap
        { toFun := fun w => cotangentToCLM (I := I)
            (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y x)
            (RicciFlow.DeTurck.connectionDifference (I := I) gop g₀ x w v)
          map_add' := by
            intro w w'
            rw [show RicciFlow.DeTurck.connectionDifference (I := I) gop g₀ x (w + w') v =
              RicciFlow.DeTurck.connectionDifference (I := I) gop g₀ x w v +
                RicciFlow.DeTurck.connectionDifference (I := I) gop g₀ x w' v from by rw [map_add]; rfl]
            rw [map_add]
          map_smul' := by
            intro c w
            rw [show RicciFlow.DeTurck.connectionDifference (I := I) gop g₀ x (c • w) v =
              c • RicciFlow.DeTurck.connectionDifference (I := I) gop g₀ x w v from by rw [map_smul]; rfl]
            rw [map_smul]; rfl } : TangentSpace I x →L[ℝ] ℝ)))

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma g1Principal_splitCcross
    (g₀ gop gcov : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x) :
    g1PrincipalVecCcross (I := I) (M := M) g₀ gop gcov Z Y x v =
      inverseMetricSharpFib (I := I) gop x
        (dualToCotangent (I := I)
          (((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
            (fun b => cotangentToCLM (I := I)
              (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x v :
            TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))
        + alignCorrectionVecCrossMetric (I := I) (M := M) g₀ gop gcov Z Y x v := by
  classical
  rw [g1PrincipalVecCcross, alignCorrectionVecCrossMetric]
  rw [← map_add]
  congr 1
  rw [← dualToCotangent_add]
  congr 1
  ext w
  rw [LinearMap.add_apply]
  have hθ := koszulCovGradCovecCLM_mdiffAtCotangent (I := I) (M := M) g₀ gcov Z Y x
  have halign := cotangentCov_leviCivita_diff (I := I) (M := M) g₀ gop hθ v w
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe]
  rw [show ((cotangentCov (leviCivitaConnection (I := I) gop)).toFun
        (fun b => cotangentToCLM (I := I)
          (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x v) w =
      ((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
          (fun b => cotangentToCLM (I := I)
            (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x v) w
        - cotangentToCLM (I := I)
            (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y x)
            (RicciFlow.DeTurck.connectionDifference (I := I) gop g₀ x w v) from by linarith [halign]]
  rw [show ((-(LinearMap.toContinuousLinearMap
        { toFun := fun w => cotangentToCLM (I := I)
            (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y x)
            (RicciFlow.DeTurck.connectionDifference (I := I) gop g₀ x w v)
          map_add' := by
            intro w w'
            rw [show RicciFlow.DeTurck.connectionDifference (I := I) gop g₀ x (w + w') v =
              RicciFlow.DeTurck.connectionDifference (I := I) gop g₀ x w v +
                RicciFlow.DeTurck.connectionDifference (I := I) gop g₀ x w' v from by rw [map_add]; rfl]
            rw [map_add]
          map_smul' := by
            intro c w
            rw [show RicciFlow.DeTurck.connectionDifference (I := I) gop g₀ x (c • w) v =
              c • RicciFlow.DeTurck.connectionDifference (I := I) gop g₀ x w v from by rw [map_smul]; rfl]
            rw [map_smul]; rfl } : TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)) w)
              =
      -(cotangentToCLM (I := I)
        (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y x)
        (RicciFlow.DeTurck.connectionDifference (I := I) gop g₀ x w v)) from rfl]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma alignedPrincipalEndoCcross_inner_secondKoszul
    (g₀ gop gcov : SmoothRiemannianMetric I M) (S' : SmoothCcTensor g₀ 0 2)
    (hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ S' b u w = gcov.inner b u w - g₀.inner b u w)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v ζ : TangentSpace I x) :
    gop.inner x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
          (alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov Z Y x
            (tangentSpaceModelContinuousLinearEquiv (I := I) x v))) ζ =
      (1 / 2 : ℝ) *
          (Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 4
              (iteratedCovGrad (I := I) g₀ 0 2 2 S') x)
              ![v, Z x, Y x, ζ]
            + Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 4
                (iteratedCovGrad (I := I) g₀ 0 2 2 S') x)
                ![v, Y x, Z x, ζ]
            - Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 4
                (iteratedCovGrad (I := I) g₀ 0 2 2 S') x)
                ![v, ζ, Z x, Y x])
        + (1 / 2 : ℝ) *
          (Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
              (covGrad (I := I) (M := M) g₀ 0 2 S') x)
              ![(leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x v, Y x, ζ]
            + Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
                (covGrad (I := I) (M := M) g₀ 0 2 S') x)
                ![Z x, (leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x v, ζ]
            + Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
                (covGrad (I := I) (M := M) g₀ 0 2 S') x)
                ![(leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x v, Z x, ζ]
            + Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
                (covGrad (I := I) (M := M) g₀ 0 2 S') x)
                ![Y x, (leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x v, ζ]
            - Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
                (covGrad (I := I) (M := M) g₀ 0 2 S') x)
                ![ζ, (leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x v, Y x]
            - Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
                (covGrad (I := I) (M := M) g₀ 0 2 S') x)
                ![ζ, Z x, (leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x v]) := by
  classical
  let Xf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x v, smoothExtensionTangent_contMDiff (I := I) x v⟩
  have hXfx : Xf x = v := smoothExtensionTangent_eq (I := I) x v
  rw [alignedPrincipalEndoCcross_apply]
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [inverseMetricSharpFib_inner (I := I) gop x _ ζ, cotangentToDualLinear_apply]
  rw [← hXfx]
  have hbridge := koszulCovGradCovec_covDeriv_eq_secondCovGrad (I := I) (M := M) g₀ gcov S' hbil Xf
    Y Z x ζ
  rw [hXfx]
  rw [hXfx] at hbridge
  exact hbridge

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma alignedPrincipalEndoCcross_trace_eq
    (g₀ gop gcov : SmoothRiemannianMetric I M) (S' : SmoothCcTensor g₀ 0 2)
    (hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ S' b u w = gcov.inner b u w - g₀.inner b u w)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    LinearMap.trace ℝ E (alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov Z Y x) =
      unitModel (I := I) (M := M) g₀ 2
          (operatorFieldApply (I := I) (M := M) g₀ 4 2
            (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ gop)
            (iteratedCovGrad (I := I) g₀ 0 2 2 S')) x
              (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![Z x, Y x] i))
        + secondKoszulFrameRemainder (I := I) (M := M) g₀ gop S' Z Y x := by
  classical
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  rw [← trace_eq_cometricLmodel_pairing_sum (I := I) (M := M) gop x
    (alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov Z Y x)]
  have hcoord : (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![Z x, Y x] i)) =
      ![e (Z x), e (Y x)] := by
    funext i
    fin_cases i <;> rfl
  rw [hcoord]
  rw [covDerivConnectionDifference_tracedPrincipal_eq_operatorFieldApply (I := I) (M := M)
    g₀ gop S' x ![e (Z x), e (Y x)]]
  rw [secondKoszulFrameRemainder]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  let d := cometricLmodel (I := I) gop x
    (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
      ((Module.finBasis ℝ E).cDualBasis k))
  let b := (Module.finBasis ℝ E) k
  have h := alignedPrincipalEndoCcross_inner_secondKoszul (I := I) (M := M)
    g₀ gop gcov S' hbil Z Y x (e.symm d) (e.symm b)
  convert h using 1
  all_goals with_unfolding_all rfl

def alignmentTraceRemainderCross (g₀ gop gcov : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
      (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (alignCorrectionVecCrossMetric (I := I) (M := M) g₀ gop gcov Z Y x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)))) i

def palatiniTracedPrincipalRemainderCrossMetric (g₀ gop gcov : SmoothRiemannianMetric I M)
    (S' : SmoothCcTensor g₀ 0 2) (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  secondKoszulFrameRemainder (I := I) (M := M) g₀ gop S' Z Y x
    + alignmentTraceRemainderCross (I := I) (M := M) g₀ gop gcov Z Y x

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem palatini_tracedPrincipal_cross_eq_combinedTrace
    (g₀ gop gcov : SmoothRiemannianMetric I M) (S' : SmoothCcTensor g₀ 0 2)
    (hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ S' b u w = gcov.inner b u w - g₀.inner b u w)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (∑ i : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (inverseMetricSharpFib (I := I) gop x
            (dualToCotangent (I := I)
              (((cotangentCov (leviCivitaConnection (I := I) gop)).toFun
                (fun b => cotangentToCLM (I := I)
                  (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) :
                TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i) =
      unitModel (I := I) (M := M) g₀ 2
          (operatorFieldApply (I := I) (M := M) g₀ 4 2
            (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ gop)
            (iteratedCovGrad (I := I) g₀ 0 2 2 S')) x
              (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![Z x, Y x] i))
        + palatiniTracedPrincipalRemainderCrossMetric (I := I) (M := M)
            g₀ gop gcov S' Z Y x := by
  classical
  have hsumeq : (∑ i : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (inverseMetricSharpFib (I := I) gop x
            (dualToCotangent (I := I)
              (((cotangentCov (leviCivitaConnection (I := I) gop)).toFun
                (fun b => cotangentToCLM (I := I)
                  (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) :
                TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i) =
      ∑ i : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
            (alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov Z Y x
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) i
          + (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
              (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (alignCorrectionVecCrossMetric (I := I) (M := M) g₀ gop gcov Z Y x
                  ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)))) i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
    have hsplit := g1Principal_splitCcross (I := I) (M := M) g₀ gop gcov Z Y x
      (e.symm ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))
    unfold g1PrincipalVecCcross at hsplit
    have hsplitE := congrArg e hsplit
    rw [hsplitE]
    rw [map_add, map_add, Finsupp.add_apply]
    rw [← alignedPrincipalEndoCcross_apply]
    simp only [e, ContinuousLinearEquiv.apply_symm_apply]
  rw [hsumeq, Finset.sum_add_distrib]
  rw [trace_eq_basis_repr_sum
    (alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov Z Y x)]
  rw [alignedPrincipalEndoCcross_trace_eq (I := I) (M := M) g₀ gop gcov S' hbil Z Y x]
  rw [palatiniTracedPrincipalRemainderCrossMetric, alignmentTraceRemainderCross]
  ring

def palatiniTracedPrincipalDiffRemainder (g₀ g₁ g₁' : SmoothRiemannianMetric I M)
    (S S' : SmoothCcTensor g₀ 0 2) (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  palatiniTracedPrincipalRemainder (I := I) (M := M) g₀ g₁ S Z Y x
    - palatiniTracedPrincipalRemainderCrossMetric (I := I) (M := M) g₀ g₁ g₁' S' Z Y x

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem palatini_tracedPrincipalDiff_covector_eq_combinedTrace
    (g₀ g₁ g₁' : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    (hg₁ : ∀ (b : M) (u w : TangentSpace I b),
      g₁.inner b u w = g₀.inner b u w + ccTensorBilinSymm (I := I) g₀ T b u w)
    (hg₁' : ∀ (b : M) (u w : TangentSpace I b),
      g₁'.inner b u w = g₀.inner b u w + ccTensorBilinSymm (I := I) g₀ T' b u w)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (∑ i : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (inverseMetricSharpFib (I := I) g₁ x
              (dualToCotangent (I := I)
                (((cotangentCov (leviCivitaConnection (I := I) g₁)).toFun
                  (fun b => cotangentToCLM (I := I)
                    (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x
                      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) :
                  TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i)
      - (∑ i : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (inverseMetricSharpFib (I := I) g₁ x
              (dualToCotangent (I := I)
                (((cotangentCov (leviCivitaConnection (I := I) g₁)).toFun
                  (fun b => cotangentToCLM (I := I)
                    (koszulCovGradCovec (I := I) (M := M) g₀ g₁' Z Y b)) x
                      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) :
                  TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i) =
      unitModel (I := I) (M := M) g₀ 2
          (operatorFieldApply (I := I) (M := M) g₀ 4 2
            (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁)
            (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))) x
              (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![Z x, Y x] i))
        + palatiniTracedPrincipalDiffRemainder (I := I) (M := M) g₀ g₁ g₁'
            (ccTensor02Symm (I := I) (M := M) g₀ T) (ccTensor02Symm (I := I) (M := M) g₀ T') Z Y
              x := by
  classical
  let S : SmoothCcTensor (I := I) (M := M) g₀ 0 2 := ccTensor02Symm (I := I) (M := M) g₀ T
  let S' : SmoothCcTensor (I := I) (M := M) g₀ 0 2 := ccTensor02Symm (I := I) (M := M) g₀ T'
  let Φ : SmoothCcTensor (I := I) (M := M) g₀ 4 2 := ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁
  let v : Fin 2 → E := fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![Z x, Y x] i)
  let P : SmoothCcTensor (I := I) (M := M) g₀ 0 2 → ℝ := fun U =>
    unitModel (I := I) (M := M) g₀ 2
      (operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ
        (iteratedCovGrad (I := I) g₀ 0 2 2 U)) x v
  have hsub (a b : SmoothCcTensor (I := I) (M := M) g₀ 0 2) :
      unitModel (I := I) (M := M) g₀ 2 (a - b) x v =
        unitModel (I := I) (M := M) g₀ 2 a x v -
          unitModel (I := I) (M := M) g₀ 2 b x v := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ b,
      DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_add
        (I := I) (M := M) g₀ 2 a ((-1 : ℝ) • b) x,
      DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_smul
        (I := I) (M := M) g₀ 2 (-1 : ℝ) b x,
      add_apply, smul_apply, smul_eq_mul, neg_one_mul, sub_eq_add_neg]
  have hprincipal : P (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) =
      P S - P S' := by
    dsimp only [P]
    rw [ccTensor02Symm_sub (I := I) (M := M) g₀ T T',
      iteratedCovGrad_sub (I := I) (M := M) g₀ 0 2 2 S S',
      operatorFieldApplication_sub_right (I := I) (M := M) g₀ 4 2 Φ
        (iteratedCovGrad (I := I) (M := M) g₀ 0 2 2 S)
        (iteratedCovGrad (I := I) (M := M) g₀ 0 2 2 S'), hsub]
  have hbil := smoothCcTensorBilinForm_ccTensor02Symm_eq_metric_sub
    (I := I) (M := M) g₀ g₁ T hg₁
  have hbil' := smoothCcTensorBilinForm_ccTensor02Symm_eq_metric_sub
    (I := I) (M := M) g₀ g₁' T' hg₁'
  have htrace := palatini_tracedPrincipal_eq_combinedTrace
    (I := I) (M := M) g₀ g₁ S hbil Z Y x
  have htrace' := palatini_tracedPrincipal_cross_eq_combinedTrace
    (I := I) (M := M) g₀ g₁ g₁' S' hbil' Z Y x
  refine (congrArg₂ (fun a b : ℝ => a - b) htrace htrace').trans ?_
  change (P S + palatiniTracedPrincipalRemainder (I := I) (M := M) g₀ g₁ S Z Y x) -
      (P S' + palatiniTracedPrincipalRemainderCrossMetric (I := I) (M := M)
        g₀ g₁ g₁' S' Z Y x) =
    P (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) +
      (palatiniTracedPrincipalRemainder (I := I) (M := M) g₀ g₁ S Z Y x -
        palatiniTracedPrincipalRemainderCrossMetric (I := I) (M := M) g₀ g₁ g₁' S' Z Y x)
  exact (add_sub_add_comm _ _ _ _).trans
    (congrArg (fun a : ℝ => a +
      (palatiniTracedPrincipalRemainder (I := I) (M := M) g₀ g₁ S Z Y x -
        palatiniTracedPrincipalRemainderCrossMetric (I := I) (M := M) g₀ g₁ g₁' S' Z Y x))
      hprincipal.symm)

def palatiniTracedPrincipalZRemainderCross (g₀ gop gcov : SmoothRiemannianMetric I M)
    (S' : SmoothCcTensor g₀ 0 2) (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  (∑ i : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
      (alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov
          (⟨smoothExtensionTangent (I := I) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)),
            smoothExtensionTangent_contMDiff (I := I) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))⟩)
          W x (tangentSpaceModelContinuousLinearEquiv (I := I) x (V x))
        - alignedPrincipalEndoZSlot (I := I) (M := M) g₀ gop S' V W x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) i)
  + (∑ i : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
      (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (alignCorrectionVecCrossMetric (I := I) (M := M) g₀ gop gcov
          (⟨smoothExtensionTangent (I := I) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)),
            smoothExtensionTangent_contMDiff (I := I) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))⟩)
          W x (V x))) i)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem palatini_tracedPrincipal_Zslot_cross_eq_combinedTrace
    (g₀ gop gcov : SmoothRiemannianMetric I M) (S' : SmoothCcTensor g₀ 0 2)
    (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (∑ i : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (inverseMetricSharpFib (I := I) gop x
            (dualToCotangent (I := I)
              (((cotangentCov (leviCivitaConnection (I := I) gop)).toFun
                (fun b => cotangentToCLM (I := I)
                  (koszulCovGradCovec (I := I) (M := M) g₀ gcov
                    (⟨smoothExtensionTangent (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)),
                      smoothExtensionTangent_contMDiff (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))⟩) W b)) x (V x) :
                TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i) =
      unitModel (I := I) (M := M) g₀ 2
          (operatorFieldApply (I := I) (M := M) g₀ 4 2
            (ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ gop)
            (iteratedCovGrad (I := I) g₀ 0 2 2 S')) x
              (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![V x, W x] i))
        + palatiniTracedPrincipalZRemainderCross (I := I) (M := M) g₀ gop gcov S' V W x := by
  classical
  rw [← alignedPrincipalEndo_metricPerturbation_trace_eq (I := I) (M := M) g₀ gop S' V W x]
  rw [← trace_eq_basis_repr_sum (alignedPrincipalEndoZSlot (I := I) (M := M) g₀ gop S' V W x)]
  rw [palatiniTracedPrincipalZRemainderCross]
  have hsumeq : ∀ i : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (inverseMetricSharpFib (I := I) gop x
            (dualToCotangent (I := I)
              (((cotangentCov (leviCivitaConnection (I := I) gop)).toFun
                (fun b => cotangentToCLM (I := I)
                  (koszulCovGradCovec (I := I) (M := M) g₀ gcov
                    (⟨smoothExtensionTangent (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)),
                      smoothExtensionTangent_contMDiff (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))⟩) W b)) x (V x) :
                TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i =
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
            (alignedPrincipalEndoZSlot (I := I) (M := M) g₀ gop S' V W x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) i
          + ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
              (alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov
                  (⟨smoothExtensionTangent (I := I) x
                      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)),
                    smoothExtensionTangent_contMDiff (I := I) x
                      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))⟩) W x
                    (tangentSpaceModelContinuousLinearEquiv (I := I) x (V x))
                - alignedPrincipalEndoZSlot (I := I) (M := M) g₀ gop S' V W x
                  ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) i
            + (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
                (tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (alignCorrectionVecCrossMetric (I := I) (M := M) g₀ gop gcov
                    (⟨smoothExtensionTangent (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)),
                      smoothExtensionTangent_contMDiff (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))⟩) W x (V x))) i) := by
    intro i
    let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
    set ei : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨smoothExtensionTangent (I := I) x (e.symm ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)),
        smoothExtensionTangent_contMDiff (I := I) x (e.symm ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))⟩ with hei
    have hsplit := g1Principal_splitCcross (I := I) (M := M) g₀ gop gcov ei W x (V x)
    unfold g1PrincipalVecCcross at hsplit
    have hsplitE := congrArg e hsplit
    rw [hsplitE]
    rw [map_add, map_add, Finsupp.add_apply, ← alignedPrincipalEndoCcross_apply]
    rw [show (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov ei W x (e (V x))) i =
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
            (alignedPrincipalEndoZSlot (I := I) (M := M) g₀ gop S' V W x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) i
          + (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
              (alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov ei W x (e (V x))
                - alignedPrincipalEndoZSlot (I := I) (M := M) g₀ gop S' V W x
                  ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) i from by
      rw [map_sub, Finsupp.sub_apply]
      ring]
    rw [add_assoc]
  rw [Finset.sum_congr rfl fun i _ => hsumeq i]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]

def palatiniTracedPrincipalZDiffRemainder (g₀ g₁ g₁' : SmoothRiemannianMetric I M)
    (S S' : SmoothCcTensor g₀ 0 2) (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  palatiniTracedPrincipalZRemainder (I := I) (M := M) g₀ g₁ S V W x
    - palatiniTracedPrincipalZRemainderCross (I := I) (M := M) g₀ g₁ g₁' S' V W x

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem palatini_tracedPrincipalDiff_Zslot_eq_combinedTrace
    (g₀ g₁ g₁' : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (∑ i : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (inverseMetricSharpFib (I := I) g₁ x
              (dualToCotangent (I := I)
                (((cotangentCov (leviCivitaConnection (I := I) g₁)).toFun
                  (fun b => cotangentToCLM (I := I)
                    (koszulCovGradCovec (I := I) (M := M) g₀ g₁
                      (⟨smoothExtensionTangent (I := I) x
                          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)),
                        smoothExtensionTangent_contMDiff (I := I) x
                          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))⟩) W b)) x (V x) :
                  TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i)
      - (∑ i : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (inverseMetricSharpFib (I := I) g₁ x
              (dualToCotangent (I := I)
                (((cotangentCov (leviCivitaConnection (I := I) g₁)).toFun
                  (fun b => cotangentToCLM (I := I)
                    (koszulCovGradCovec (I := I) (M := M) g₀ g₁'
                      (⟨smoothExtensionTangent (I := I) x
                          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)),
                        smoothExtensionTangent_contMDiff (I := I) x
                          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))⟩) W b)) x (V x) :
                  TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i) =
      unitModel (I := I) (M := M) g₀ 2
          (operatorFieldApply (I := I) (M := M) g₀ 4 2
            (ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ g₁)
            (iteratedCovGrad (I := I) g₀ 0 2 2
              (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))) x
              (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![V x, W x] i))
        + palatiniTracedPrincipalZDiffRemainder (I := I) (M := M) g₀ g₁ g₁'
            (ccTensor02Symm (I := I) (M := M) g₀ T) (ccTensor02Symm (I := I) (M := M) g₀ T')
              V W x := by
  classical
  rw [palatini_tracedPrincipal_Zslot_eq_combinedTrace (I := I) (M := M) g₀ g₁
        (ccTensor02Symm (I := I) (M := M) g₀ T) V W x]
  rw [palatini_tracedPrincipal_Zslot_cross_eq_combinedTrace (I := I) (M := M) g₀ g₁ g₁'
        (ccTensor02Symm (I := I) (M := M) g₀ T') V W x]
  rw [palatiniTracedPrincipalZDiffRemainder]
  rw [ccTensor02Symm_sub (I := I) (M := M) g₀ T T']
  rw [iteratedCovGrad_sub (I := I) g₀ 0 2 2
        (ccTensor02Symm (I := I) (M := M) g₀ T) (ccTensor02Symm (I := I) (M := M) g₀ T')]
  have hoperatorFieldApplication_sub : operatorFieldApply (I := I) (M := M) g₀ 4 2
    (ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ g₁)
        (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T)
          - iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T')) =
      operatorFieldApply (I := I) (M := M) g₀ 4 2
        (ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ g₁)
          (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T))
        - operatorFieldApply (I := I) (M := M) g₀ 4 2
          (ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ g₁)
            (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T')) := by
    rw [show (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T)
          - iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T')) =
        iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T)
          + (-1 : ℝ) • iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T')
            from by
      rw [neg_one_smul]; abel]
    rw [operatorFieldApplication_add_right, operatorFieldApplication_smul_right, neg_one_smul]
    abel
  rw [hoperatorFieldApplication_sub]
  have hsub : ∀ (a b : SmoothCcTensor g₀ 0 2),
      unitModel (I := I) (M := M) g₀ 2 (a - b) x
          (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![V x, W x] i)) =
        unitModel (I := I) (M := M) g₀ 2 a x
            (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![V x, W x] i))
          - unitModel (I := I) (M := M) g₀ 2 b x
            (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![V x, W x] i)) := by
    intro a b
    rw [show a - b = a + (-1 : ℝ) • b from by rw [neg_one_smul]; abel,
        DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_add, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_smul]
    rw [add_apply, smul_apply]
    simp only [smul_eq_mul]
    ring
  rw [hsub]
  ring

end InnerProductSpaceModel

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

namespace DifferentialGeometry.Analysis.Spectral

export DifferentialGeometry.Analysis.Parabolic.TensorSpectral (ccTensor02Symm_eq_self)

end DifferentialGeometry.Analysis.Spectral

end

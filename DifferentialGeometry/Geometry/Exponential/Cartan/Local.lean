module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

public import DifferentialGeometry.Geometry.Exponential.Cartan.Norm
public import DifferentialGeometry.Geometry.Exponential.DiagonalExponential.FixedBasePartialDiffeomorph
public import DifferentialGeometry.Geometry.Exponential.Inverse.Radius
public import DifferentialGeometry.Geometry.Metric.Polarization
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.Existence
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Frame
public import DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation.Basic
public import DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Coordinates
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Basic
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Velocity
public import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
public import DifferentialGeometry.Geometry.Exponential.Variation.Jacobi
public import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Neighborhoods

open DifferentialGeometry.Geometry.Connection.ParallelTransport

@[expose] public section

open Bundle Manifold
open scoped ContDiff

open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

open Bundle Function Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry
namespace Geometry
namespace Exponential.Cartan


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]

variable {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  [I'.Boundaryless]
variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [T2Space M'] [SigmaCompactSpace M']
  [T2Space (TangentBundle I' M')]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [ConnectedSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable [RiemannianBundle (fun x : M' ↦ TangentSpace I' x)]
  [PseudoEMetricSpace M'] [IsRiemannianManifold I' M'] [CompleteSpace M']
  [ConnectedSpace M']
  [IsContinuousRiemannianBundle E (fun x : M' ↦ TangentSpace I' x)]

def cartanMap
    {g : SmoothRiemannianMetric I M}
    {hEnorm : ∀ (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w))}
    {c : M} (B : DiagonalExponential.DiagonalInverseBranch (I := I) g hEnorm c) (p : M)
    (g' : SmoothRiemannianMetric I' M')
    (hEnorm' : ∀ (x : M') (w : TangentSpace I' x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g'.inner x w w)))
    (p' : M') (i : E ≃L[ℝ] E) (x : M) : M' :=
  Intrinsic.Geodesic.expMapIntrinsic (I := I') g' hEnorm' p'
    (show TangentSpace I' p' from i ((B.inv (p, x)).snd : E))

omit [CompleteSpace E] [T2Space (TangentBundle I M)]
  [T2Space (TangentBundle I' M')] [ConnectedSpace M] [ConnectedSpace M'] in
theorem cartanMap_smooth
    {g : SmoothRiemannianMetric I M}
    {hEnorm : ∀ (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w))}
    {c : M} (B : DiagonalExponential.DiagonalInverseBranch (I := I) g hEnorm c) (p : M)
    (g' : SmoothRiemannianMetric I' M')
    (hEnorm' : ∀ (x : M') (w : TangentSpace I' x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g'.inner x w w)))
    (p' : M') (i : E ≃L[ℝ] E) :
    ContMDiffOn I I' ∞ (cartanMap B p g' hEnorm' p' i)
      ((fun x : M => (p, x)) ⁻¹' B.dom) := by
  let U : Set M := (fun x : M => (p, x)) ⁻¹' B.dom
  let invf : M → E := fun x => ((B.inv (p, x)).snd : E)
  have hinv : ContMDiffOn I 𝓘(ℝ, E) ∞ invf U := by
    simpa only [U, invf] using
      B.inv_fiberCoordinates_contMDiffOn_at_fixed_base (S := U) (fun x hx => hx)
  have hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun u : E => i u) :=
    i.contDiff.contMDiff
  have hmid : ContMDiffOn I 𝓘(ℝ, E) ∞
      ((fun u : E => i u) ∘ invf) U :=
    hi.comp_contMDiffOn hinv
  have hexp : ContMDiff 𝓘(ℝ, E) I' ∞
      (fun u : E =>
        Intrinsic.Geodesic.expMapIntrinsic (I := I') g' hEnorm' p'
          (show TangentSpace I' p' from u)) :=
    Intrinsic.intrinsicFiber_smooth (I := I') g' hEnorm' p'
  exact (hexp.comp_contMDiffOn hmid).congr fun _ _ => rfl

omit [T2Space (TangentBundle I M)]
  [T2Space (TangentBundle I' M')]
  [ConnectedSpace M]
  [ConnectedSpace M'] in
theorem cartanMap_sq
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (g' : SmoothRiemannianMetric I' M')
    (hEnorm' : ∀ (x : M') (w : TangentSpace I' x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g'.inner x w w)))
    {c : M} (B : DiagonalExponential.DiagonalInverseBranch (I := I) g hEnorm c) (p : M)
    (p' : M') (i : E ≃L[ℝ] E)
    (hi : ∀ a b : E, g'.inner p' (i a) (i b) = g.inner p a b)
    (hR : ∀ (x : M) (X Y Z : TangentSpace I x),
      (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) x)
        X Y Z =
          g.inner x Y Z • X - g.inner x X Z • Y)
    (hR' : ∀ (x : M') (X Y Z : TangentSpace I' x),
      (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I') g') x)
        X Y Z =
          g'.inner x Y Z • X - g'.inner x X Z • Y)
    {x : M} (hx : (p, x) ∈ B.dom) (Y : TangentSpace I x) :
    g'.inner (cartanMap B p g' hEnorm' p' i x)
        (mfderiv I I' (cartanMap B p g' hEnorm' p' i) x Y)
        (mfderiv I I' (cartanMap B p g' hEnorm' p' i) x Y) =
      g.inner x Y Y := by
  let invf : M → E := fun z => ((B.inv (p, z)).snd : E)
  let midf : M → E := (fun z : E => i z) ∘ invf
  let expf : E → M := fun u =>
    Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
      (show TangentSpace I p from u)
  let expf' : E → M' := fun u =>
    Intrinsic.Geodesic.expMapIntrinsic (I := I') g' hEnorm' p'
      (show TangentSpace I' p' from u)
  let u : E := invf x
  let w : E := mfderiv I 𝓘(ℝ, E) invf x Y
  let U : Set M := (fun z : M => (p, z)) ⁻¹' B.dom
  have hUopen : IsOpen U := by
    exact B.hom.open_target.preimage (continuous_const.prodMk continuous_id)
  have hxU : x ∈ U := hx
  have hinvOn : ContMDiffOn I 𝓘(ℝ, E) ∞ invf U :=
    B.inv_fiberCoordinates_contMDiffOn_at_fixed_base (S := U) (fun z hz => hz)
  have hinv : MDifferentiableAt I 𝓘(ℝ, E) invf x :=
    (hinvOn.contMDiffAt (hUopen.mem_nhds hxU)).mdifferentiableAt
      (by simp)
  have hiDiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E)
      (fun z : E => i z) (invf x) :=
    i.mdifferentiableAt
  have hmid : MDifferentiableAt I 𝓘(ℝ, E) midf x := by
    exact hiDiff.comp x hinv
  have hexpInf : ContMDiffAt 𝓘(ℝ, E) I' ∞ expf' (midf x) :=
    (Intrinsic.intrinsicFiber_smooth (I := I') g' hEnorm' p').contMDiffAt
  have hexp' : MDifferentiableAt 𝓘(ℝ, E) I' expf' (midf x) :=
    hexpInf.mdifferentiableAt (by simp)
  have hmidDeriv :
      mfderiv I 𝓘(ℝ, E) midf x Y = i w := by
    have hchain :=
      mfderiv_comp_apply
        (I := I) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E))
        (g := fun z : E => i z) (f := invf) (x := x)
        hiDiff hinv Y
    rw [ContinuousLinearEquiv.mfderiv_eq] at hchain
    change mfderiv I 𝓘(ℝ, E) ((fun z : E => i z) ∘ invf) x Y =
      i.toContinuousLinearMap (mfderiv I 𝓘(ℝ, E) invf x Y)
    exact hchain
  have hmapDeriv :
      mfderiv I I' (cartanMap B p g' hEnorm' p' i) x Y =
        mfderiv 𝓘(ℝ, E) I' expf' (i u) (i w) := by
    change mfderiv I I' (expf' ∘ midf) x Y =
      mfderiv 𝓘(ℝ, E) I' expf' (i u) (i w)
    calc
      _ = mfderiv 𝓘(ℝ, E) I' expf' (midf x)
          (mfderiv I 𝓘(ℝ, E) midf x Y) :=
        mfderiv_comp_apply
          (I := I) (I' := 𝓘(ℝ, E)) (I'' := I')
          (g := expf') (f := midf) (x := x) hexp' hmid Y
      _ = _ := congrArg (mfderiv 𝓘(ℝ, E) I' expf' (midf x)) hmidDeriv
  have hbase : expf u = x := B.exp_eq hx
  have hright :
      mfderiv 𝓘(ℝ, E) I expf u w = Y := by
    have hx' : x ∈ (B.fixed p).dom := by
      simpa only [DiagonalExponential.DiagonalInverseBranch.fixed_target] using hx
    have h := Inverse.exp_inv_mfderiv (I := I) (B.fixed p) hx' Y
    dsimp only at h
    simp only [ContinuousLinearEquiv.symm_apply_apply] at h
    change
      tangentSpaceModelContinuousLinearEquiv (I := I) (expf u)
          (mfderiv 𝓘(ℝ, E) I expf u w) =
        tangentSpaceModelContinuousLinearEquiv (I := I) x Y at h
    rw [hbase] at h
    apply (tangentSpaceModelContinuousLinearEquiv (I := I) x).injective
    exact h
  have htransfer' :
      g'.inner (expf' (i u))
          (mfderiv 𝓘(ℝ, E) I' expf' (i u) (i w))
          (mfderiv 𝓘(ℝ, E) I' expf' (i u) (i w)) =
        g.inner (expf u)
          (mfderiv 𝓘(ℝ, E) I expf u w)
          (mfderiv 𝓘(ℝ, E) I expf u w) :=
    expDiff_sq_xfer (I := I) (I' := I')
      g hEnorm g' hEnorm' p p' u w i hi hR hR'
  rw [hright, hbase] at htransfer'
  rw [hmapDeriv]
  exact htransfer'

omit [T2Space (TangentBundle I M)]
  [T2Space (TangentBundle I' M')]
  [ConnectedSpace M]
  [ConnectedSpace M'] in
theorem cartanMap_inner
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (g' : SmoothRiemannianMetric I' M')
    (hEnorm' : ∀ (x : M') (w : TangentSpace I' x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g'.inner x w w)))
    {c : M} (B : DiagonalExponential.DiagonalInverseBranch (I := I) g hEnorm c) (p : M)
    (p' : M') (i : E ≃L[ℝ] E)
    (hi : ∀ a b : E, g'.inner p' (i a) (i b) = g.inner p a b)
    (hR : ∀ (x : M) (X Y Z : TangentSpace I x),
      (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) x)
        X Y Z =
          g.inner x Y Z • X - g.inner x X Z • Y)
    (hR' : ∀ (x : M') (X Y Z : TangentSpace I' x),
      (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I') g') x)
        X Y Z =
          g'.inner x Y Z • X - g'.inner x X Z • Y)
    {x : M} (hx : (p, x) ∈ B.dom)
    (Y Z : TangentSpace I x) :
    g'.inner (cartanMap B p g' hEnorm' p' i x)
        (mfderiv I I' (cartanMap B p g' hEnorm' p' i) x Y)
        (mfderiv I I' (cartanMap B p g' hEnorm' p' i) x Z) =
      g.inner x Y Z := by
  exact DifferentialGeometry.Geometry.Metric.inner_eq_of_diag g g' x (cartanMap B p g' hEnorm' p' i x)
    (mfderiv I I' (cartanMap B p g' hEnorm' p' i) x)
    (cartanMap_sq g hEnorm g' hEnorm' B p p' i hi hR hR' hx) Y Z

noncomputable def pdTrans
    {H₀ H₁ H₂ : Type*}
    [TopologicalSpace H₀] [TopologicalSpace H₁] [TopologicalSpace H₂]
    {I₀ : ModelWithCorners ℝ E H₀}
    {I₁ : ModelWithCorners ℝ E H₁}
    {I₂ : ModelWithCorners ℝ E H₂}
    {M₀ M₁ M₂ : Type*}
    [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    (Φ : PartialDiffeomorph I₀ I₁ M₀ M₁ ∞)
    (Ψ : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞) :
    PartialDiffeomorph I₀ I₂ M₀ M₂ ∞ where
  toPartialEquiv := Φ.toPartialEquiv.trans Ψ.toPartialEquiv
  open_source := by
    have hsrc :
        (Φ.toPartialEquiv.trans Ψ.toPartialEquiv).source =
          Φ.source ∩ (Φ : M₀ → M₁) ⁻¹' Ψ.source := rfl
    rw [hsrc]
    exact Φ.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
      Φ.open_source Ψ.open_source
  open_target := by
    have htgt :
        (Φ.toPartialEquiv.trans Ψ.toPartialEquiv).target =
          Ψ.target ∩ (Ψ.symm : M₂ → M₁) ⁻¹' Φ.target := by
      rw [PartialEquiv.trans_target]
      rfl
    rw [htgt]
    exact Ψ.symm.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
      Ψ.open_target Φ.open_target
  contMDiffOn_toFun := by
    have hsrc :
        (Φ.toPartialEquiv.trans Ψ.toPartialEquiv).source =
          Φ.source ∩ (Φ : M₀ → M₁) ⁻¹' Ψ.source := rfl
    rw [hsrc]
    exact Ψ.contMDiffOn_toFun.comp
      (Φ.contMDiffOn_toFun.mono inter_subset_left)
      (fun _ hx => hx.2)
  contMDiffOn_invFun := by
    have htgt :
        (Φ.toPartialEquiv.trans Ψ.toPartialEquiv).target =
          Ψ.target ∩ (Ψ.symm : M₂ → M₁) ⁻¹' Φ.target := by
      rw [PartialEquiv.trans_target]
      rfl
    rw [htgt]
    exact Φ.symm.contMDiffOn_toFun.comp
      (Ψ.symm.contMDiffOn_toFun.mono inter_subset_left)
      (fun _ hx => hx.2)

omit [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
@[simp]
private theorem pdTrans_source
    {H₀ H₁ H₂ : Type*}
    [TopologicalSpace H₀] [TopologicalSpace H₁] [TopologicalSpace H₂]
    {I₀ : ModelWithCorners ℝ E H₀}
    {I₁ : ModelWithCorners ℝ E H₁}
    {I₂ : ModelWithCorners ℝ E H₂}
    {M₀ M₁ M₂ : Type*}
    [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    (Φ : PartialDiffeomorph I₀ I₁ M₀ M₁ ∞)
    (Ψ : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞) :
    (pdTrans Φ Ψ).source =
      Φ.source ∩ (Φ : M₀ → M₁) ⁻¹' Ψ.source :=
  rfl

omit [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
@[simp]
private theorem pdTrans_apply
    {H₀ H₁ H₂ : Type*}
    [TopologicalSpace H₀] [TopologicalSpace H₁] [TopologicalSpace H₂]
    {I₀ : ModelWithCorners ℝ E H₀}
    {I₁ : ModelWithCorners ℝ E H₁}
    {I₂ : ModelWithCorners ℝ E H₂}
    {M₀ M₁ M₂ : Type*}
    [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    (Φ : PartialDiffeomorph I₀ I₁ M₀ M₁ ∞)
    (Ψ : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞) (x : M₀) :
    pdTrans Φ Ψ x = Ψ (Φ x) :=
  rfl

def cartanPartialDiffeomorph
    {g : SmoothRiemannianMetric I M}
    {hEnorm : ∀ (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w))}
    {p : M} (B : DiagonalExponential.DiagonalInverseBranch (I := I) g hEnorm p)
    {g' : SmoothRiemannianMetric I' M'}
    {hEnorm' : ∀ (x : M') (w : TangentSpace I' x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g'.inner x w w))}
    {p' : M'} (B' : DiagonalExponential.DiagonalInverseBranch (I := I') g' hEnorm' p')
    (i : E ≃L[ℝ] E) :
    PartialDiffeomorph I I' M M' ∞ :=
  let L : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
    i.toDiffeomorph.toPartialDiffeomorph
  pdTrans (pdTrans B.fixedBasePartialDiffeomorph.symm L) B'.fixedBasePartialDiffeomorph

omit [CompleteSpace E] [T2Space (TangentBundle I M)]
  [T2Space (TangentBundle I' M')] [ConnectedSpace M] [ConnectedSpace M'] in
theorem cartanPartialDiffeomorph_coe
    {g : SmoothRiemannianMetric I M}
    {hEnorm : ∀ (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w))}
    {p : M} (B : DiagonalExponential.DiagonalInverseBranch (I := I) g hEnorm p)
    {g' : SmoothRiemannianMetric I' M'}
    {hEnorm' : ∀ (x : M') (w : TangentSpace I' x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g'.inner x w w))}
    {p' : M'} (B' : DiagonalExponential.DiagonalInverseBranch (I := I') g' hEnorm' p')
    (i : E ≃L[ℝ] E) :
    (cartanPartialDiffeomorph B B' i : M → M') =
      cartanMap B p g' hEnorm' p' i := by
  funext x
  rfl

omit [CompleteSpace E] [T2Space (TangentBundle I M)]
  [T2Space (TangentBundle I' M')] [ConnectedSpace M] [ConnectedSpace M'] in
theorem cartanPartialDiffeomorph_center_mem_source
    {g : SmoothRiemannianMetric I M}
    {hEnorm : ∀ (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w))}
    {p : M} (B : DiagonalExponential.DiagonalInverseBranch (I := I) g hEnorm p)
    {g' : SmoothRiemannianMetric I' M'}
    {hEnorm' : ∀ (x : M') (w : TangentSpace I' x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g'.inner x w w))}
    {p' : M'} (B' : DiagonalExponential.DiagonalInverseBranch (I := I') g' hEnorm' p')
    (i : E ≃L[ℝ] E) :
    p ∈ (cartanPartialDiffeomorph B B' i).source := by
  change
    p ∈ B.fixedBasePartialDiffeomorph.target ∩
      (B.fixedBasePartialDiffeomorph.symm : M → E) ⁻¹' Set.univ ∩
        (fun x : M => i (B.fixedBasePartialDiffeomorph.symm x)) ⁻¹' B'.fixedBasePartialDiffeomorph.source
  refine ⟨⟨B.fixedBasePartialDiffeomorph_center_mem_target, Set.mem_univ _⟩, ?_⟩
  simp only [Set.mem_preimage, B.fixedBasePartialDiffeomorph_symm_center, map_zero]
  exact B'.fixedBasePartialDiffeomorph_zero_mem_source

omit [T2Space (TangentBundle I M)]
  [T2Space (TangentBundle I' M')]
  [ConnectedSpace M]
  [ConnectedSpace M'] in
theorem cartanPartialDiffeomorph_inner
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (g' : SmoothRiemannianMetric I' M')
    (hEnorm' : ∀ (x : M') (w : TangentSpace I' x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g'.inner x w w)))
    {p : M} (B : DiagonalExponential.DiagonalInverseBranch (I := I) g hEnorm p)
    {p' : M'} (B' : DiagonalExponential.DiagonalInverseBranch (I := I') g' hEnorm' p')
    (i : E ≃L[ℝ] E)
    (hi : ∀ a b : E, g'.inner p' (i a) (i b) = g.inner p a b)
    (hR : ∀ (x : M) (X Y Z : TangentSpace I x),
      (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) x)
        X Y Z =
          g.inner x Y Z • X - g.inner x X Z • Y)
    (hR' : ∀ (x : M') (X Y Z : TangentSpace I' x),
      (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I') g') x)
        X Y Z =
          g'.inner x Y Z • X - g'.inner x X Z • Y)
    {x : M} (hx : x ∈ (cartanPartialDiffeomorph B B' i).source)
    (Y Z : TangentSpace I x) :
    g'.inner (cartanPartialDiffeomorph B B' i x)
        (mfderiv I I' (cartanPartialDiffeomorph B B' i) x Y)
        (mfderiv I I' (cartanPartialDiffeomorph B B' i) x Z) =
      g.inner x Y Z := by
  have hdom : (p, x) ∈ B.dom := by
    have hx' := hx.1.1
    change (p, x) ∈ B.dom at hx'
    exact hx'
  rw [cartanPartialDiffeomorph_coe B B' i]
  exact cartanMap_inner g hEnorm g' hEnorm' B p p' i hi hR hR'
    hdom Y Z


end Exponential.Cartan
end Geometry
end DifferentialGeometry

section CartanScaled

open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Exponential.Variation
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open Set Function Manifold Bundle
open scoped Topology Manifold ContDiff
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation
open scoped EuclideanSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

variable {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  [I'.Boundaryless]
variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [T2Space M'] [SigmaCompactSpace M']

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable [RiemannianBundle (fun x : M' ↦ TangentSpace I' x)]
  [PseudoEMetricSpace M'] [IsRiemannianManifold I' M'] [CompleteSpace M']
  [IsContinuousRiemannianBundle E (fun x : M' ↦ TangentSpace I' x)]

namespace DifferentialGeometry.Geometry

theorem expDiff_sq_xfer_smul (κ : ℝ)
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (g' : SmoothRiemannianMetric I' M')
    (hEnorm' : ∀ (x : M') (v : TangentSpace I' x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g'.inner x v v)))
    (p : M) (p' : M') (u w : E)
    (i : E ≃L[ℝ] E)
    (hi : ∀ a b : E, g'.inner p' (i a) (i b) = g.inner p a b)
    (hR : ∀ (x : M) (X Y Z : TangentSpace I x),
      (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
          (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g) x)
        X Y Z =
          κ • (g.inner x Y Z • X - g.inner x X Z • Y))
    (hR' : ∀ (x : M') (X Y Z : TangentSpace I' x),
      (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I') g')
          (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I') g') x)
        X Y Z =
          κ • (g'.inner x Y Z • X - g'.inner x X Z • Y)) :
    g'.inner
        (expMapIntrinsic (I := I') g' hEnorm' p'
          (show TangentSpace I' p' from i u))
        (mfderiv 𝓘(ℝ, E) I'
          (fun v : E => expMapIntrinsic (I := I') g' hEnorm' p'
            (show TangentSpace I' p' from v))
          (i u) (i w))
        (mfderiv 𝓘(ℝ, E) I'
          (fun v : E => expMapIntrinsic (I := I') g' hEnorm' p'
            (show TangentSpace I' p' from v))
          (i u) (i w))
      =
    g.inner
        (expMapIntrinsic (I := I) g hEnorm p
          (show TangentSpace I p from u))
        (mfderiv 𝓘(ℝ, E) I
          (fun v : E => expMapIntrinsic (I := I) g hEnorm p
            (show TangentSpace I p from v))
          u w)
        (mfderiv 𝓘(ℝ, E) I
          (fun v : E => expMapIntrinsic (I := I) g hEnorm p
            (show TangentSpace I p from v))
          u w) := by
  classical
  let _ : TopologicalSpace E := inferInstance
  let _ : Nonempty (Fin (Module.finrank ℝ (TangentSpace I p))) :=
    ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))⟩⟩
  let Fvar : ℝ → ℝ → M := fun s =>
    intrinsicGeodesic (I := I) g hEnorm p
      (show TangentSpace I p from u + s • w)
  let Fvar' : ℝ → ℝ → M' := fun s =>
    intrinsicGeodesic (I := I') g' hEnorm' p'
      (show TangentSpace I' p' from i u + s • i w)
  let γ : ℝ → M :=
    intrinsicGeodesic (I := I) g hEnorm p
      (show TangentSpace I p from u)
  let γ' : ℝ → M' :=
    intrinsicGeodesic (I := I') g' hEnorm' p'
      (show TangentSpace I' p' from i u)
  let Y : ∀ t : ℝ, TangentSpace I (γ t) := fun t =>
    mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => Fvar s t) 0 (1 : ℝ)
  let Y' : ∀ t : ℝ, TangentSpace I' (γ' t) := fun t =>
    mfderiv 𝓘(ℝ, ℝ) I' (fun s : ℝ => Fvar' s t) 0 (1 : ℝ)
  let V : ∀ t : ℝ, TangentSpace I (γ t) := fun t =>
    mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)
  let V' : ∀ t : ℝ, TangentSpace I' (γ' t) := fun t =>
    mfderiv 𝓘(ℝ, ℝ) I' γ' t (1 : ℝ)
  have hFvar : Comparison.Variation.Coordinates.IsSmoothVariation (I := I) Fvar := by
    change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I (8 : ℕ)
      (fun q : ℝ × ℝ => Fvar q.1 q.2)
    exact (Exponential.Intrinsic.intrinsicVar_smooth (I := I) g hEnorm p u w).of_le
      ENat.LEInfty.out
  have hFvar' : Comparison.Variation.Coordinates.IsSmoothVariation (I := I') Fvar' := by
    change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I' (8 : ℕ)
      (fun q : ℝ × ℝ => Fvar' q.1 q.2)
    exact (Exponential.Intrinsic.intrinsicVar_smooth (I := I') g' hEnorm' p' (i u) (i w)).of_le
      ENat.LEInfty.out
  have hcentral : Fvar 0 = γ := by
    funext t
    simp only [Fvar, γ, zero_smul, add_zero]
  have hcentral' : Fvar' 0 = γ' := by
    funext t
    simp only [Fvar', γ', zero_smul, add_zero]
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I (8 : ℕ) γ := by
    have hincl : ContMDiff 𝓘(ℝ, ℝ)
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (8 : ℕ)
        (fun t : ℝ => ((0 : ℝ), t)) :=
      contMDiff_const.prodMk contMDiff_id
    have hs := (hFvar : ContMDiff _ _ _ _).comp hincl
    change ContMDiff 𝓘(ℝ, ℝ) I (8 : ℕ) (Fvar 0) at hs
    rw [hcentral] at hs
    exact hs
  have hγ' : ContMDiff 𝓘(ℝ, ℝ) I' (8 : ℕ) γ' := by
    have hincl : ContMDiff 𝓘(ℝ, ℝ)
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (8 : ℕ)
        (fun t : ℝ => ((0 : ℝ), t)) :=
      contMDiff_const.prodMk contMDiff_id
    have hs := (hFvar' : ContMDiff _ _ _ _).comp hincl
    change ContMDiff 𝓘(ℝ, ℝ) I' (8 : ℕ) (Fvar' 0) at hs
    rw [hcentral'] at hs
    exact hs
  have hγ0 : γ 0 = p := by
    exact intrinsicGeodesic_zero (I := I) g hEnorm p
      (show TangentSpace I p from u)
  have hγ0' : γ' 0 = p' := by
    exact intrinsicGeodesic_zero (I := I') g' hEnorm' p'
      (show TangentSpace I' p' from i u)
  obtain ⟨basis, hbasis⟩ :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis
      (I := I) g p
  have hseed : ∀ a b,
      g.inner (γ 0) (basis a) (basis b) =
        if a = b then (1 : ℝ) else 0 := by
    intro a b
    rw [hγ0]
    exact hbasis a b
  have hseed' : ∀ a b,
      g'.inner (γ' 0) (i (basis a)) (i (basis b)) =
        if a = b then (1 : ℝ) else 0 := by
    intro a b
    rw [hγ0']
    exact (hi (basis a) (basis b)).trans (hbasis a b)
  have hγ2 : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ :=
    hγ.of_le (by norm_num)
  have hγ2' : ContMDiff 𝓘(ℝ, ℝ) I' (2 : ℕ∞) γ' :=
    hγ'.of_le (by norm_num)
  obtain ⟨frame, hframe0, hframeDiff, hframePar, hframeON⟩ :=
    exists_parallel_orthonormal_frame_of_contMDiff (I := I) g γ (N := 2) (by norm_num) hγ2
      (by norm_num : (0 : ℝ) < 1) basis hseed
  obtain ⟨frame', hframe0', hframeDiff', hframePar', hframeON'⟩ :=
    exists_parallel_orthonormal_frame_of_contMDiff (I := I') g' γ' (N := 2) (by norm_num) hγ2'
      (by norm_num : (0 : ℝ) < 1) (fun a => i (basis a)) hseed'
  have hVdiff : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t := by
    intro t _
    have h :=
      velocityField_chartRep_differentiableAt (I := I) Fvar hFvar t
    rw [hcentral] at h
    simpa only [V] using h
  have hVdiff' : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (chartRepAt (I := I') γ' V' t) t := by
    intro t _
    have h :=
      velocityField_chartRep_differentiableAt (I := I') Fvar' hFvar' t
    rw [hcentral'] at h
    simpa only [V'] using h
  have hVpar : ∀ t ∈ Icc (0 : ℝ) 1,
      covDerivAlong (I := I) g γ V t = 0 := by
    intro t _
    apply Derivative.covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two
      (I := I) g γ t
      (hγ.contMDiffAt.of_le (by norm_num))
    simpa only [γ] using
      intrinsicGeodesic_isGeodesic (I := I) g hEnorm p
        (show TangentSpace I p from u) t
  have hVpar' : ∀ t ∈ Icc (0 : ℝ) 1,
      covDerivAlong (I := I') g' γ' V' t = 0 := by
    intro t _
    apply Derivative.covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two
      (I := I') g' γ' t
      (hγ'.contMDiffAt.of_le (by norm_num))
    simpa only [γ'] using
      intrinsicGeodesic_isGeodesic (I := I') g' hEnorm' p'
        (show TangentSpace I' p' from i u) t
  have hV0 : (V 0 : E) = u := by
    exact intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm p
      (show TangentSpace I p from u)
  have hV0' : (V' 0 : E) = i u := by
    exact intrinsicGeodesic_mfderiv_zero (I := I') g' hEnorm' p'
      (show TangentSpace I' p' from i u)
  have hvelCoord : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a,
      g.inner (γ t) (frame a t) (V t) = g.inner p (basis a) u := by
    intro t ht a
    have hconst :=
      ParallelTransport.Construction.parallel_transport_preserves_inner_product (I := I) g γ
        (N := 2) (by norm_num) hγ2
        (frame a) V (hframeDiff a) hVdiff (hframePar a) hVpar t ht
    rw [hframe0 a, hγ0] at hconst
    simpa only [hV0] using hconst
  have hvelCoord' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a,
      g'.inner (γ' t) (frame' a t) (V' t) =
        g.inner p (basis a) u := by
    intro t ht a
    have hconst :=
      ParallelTransport.Construction.parallel_transport_preserves_inner_product (I := I') g' γ'
        (N := 2) (by norm_num) hγ2'
        (frame' a) V' (hframeDiff' a) hVdiff' (hframePar' a) hVpar' t ht
    rw [hframe0' a, hγ0'] at hconst
    rw [show V' 0 = i u from hV0'] at hconst
    exact hconst.trans (hi (basis a) u)
  have hspeed : ∀ t : ℝ,
      g.inner (γ t) (V t) (V t) = g.inner p u u := by
    intro t
    exact Exponential.intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p
      (show TangentSpace I p from u) t
  have hspeed' : ∀ t : ℝ,
      g'.inner (γ' t) (V' t) (V' t) = g.inner p u u := by
    intro t
    exact (Exponential.intrinsicGeodesic_speedSq_eq (I := I') g' hEnorm' p'
      (show TangentSpace I' p' from i u) t).trans (hi u u)
  let a0 : Fin (Module.finrank ℝ (TangentSpace I p)) →
      Fin (Module.finrank ℝ (TangentSpace I p)) → ℝ := fun a b =>
    κ * (g.inner p u u * (if a = b then 1 else 0) -
      g.inner p (basis b) u * g.inner p (basis a) u)
  have hcoef : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b,
      g.inner (γ t) (frame a t)
          ((DifferentialGeometry.Geometry.Curvature.riemannOp
              (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
              (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g) (γ t))
            (frame b t) (V t) (V t))
        = a0 a b := by
    intro t ht a b
    rw [hR]
    simp only [map_sub, map_smul, smul_eq_mul]
    rw [hspeed t, hframeON t ht a b, hvelCoord t ht b, hvelCoord t ht a]
  have hcoef' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b,
      g'.inner (γ' t) (frame' a t)
          ((DifferentialGeometry.Geometry.Curvature.riemannOp
              (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I') g')
              (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I') g') (γ' t))
            (frame' b t) (V' t) (V' t))
        = a0 a b := by
    intro t ht a b
    rw [hR']
    simp only [map_sub, map_smul, smul_eq_mul]
    rw [hspeed' t, hframeON' t ht a b, hvelCoord' t ht b, hvelCoord' t ht a]
  let C : ℝ := ∑ a, ∑ b, |a0 a b|
  have hC : 0 ≤ C :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hCbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b,
      |g.inner (γ t) (frame a t)
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
            (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g) (γ t))
          (frame b t) (V t) (V t))| ≤ C := by
    intro t ht a b
    rw [hcoef t ht a b]
    calc
      |a0 a b| ≤ ∑ b', |a0 a b'| :=
        Finset.single_le_sum
          (s := Finset.univ)
          (f := fun b' => |a0 a b'|)
          (fun b' _ => abs_nonneg (a0 a b'))
          (Finset.mem_univ b)
      _ ≤ ∑ a', ∑ b', |a0 a' b'| :=
        Finset.single_le_sum
          (s := Finset.univ)
          (f := fun a' => ∑ b', |a0 a' b'|)
          (fun a' _ => Finset.sum_nonneg fun b' _ => abs_nonneg (a0 a' b'))
          (Finset.mem_univ a)
      _ = C := rfl
  have hYdiff : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (chartRepAt (I := I) γ Y t) t := by
    intro t _
    have h :=
      variationField_chartRep_differentiableAt (I := I) Fvar hFvar t
    rw [hcentral] at h
    change DifferentiableAt ℝ (chartRepAt (I := I) γ Y t) t at h
    exact h
  have hYdiff' : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (chartRepAt (I := I') γ' Y' t) t := by
    intro t _
    have h :=
      variationField_chartRep_differentiableAt (I := I') Fvar' hFvar' t
    rw [hcentral'] at h
    change DifferentiableAt ℝ (chartRepAt (I := I') γ' Y' t) t at h
    exact h
  have hDYdiff : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (chartRepAt (I := I) γ
        (fun s => covDerivAlong (I := I) g γ Y s) t) t := by
    intro t _
    have h := variationField_covDeriv_chartRep_differentiableAt
      (I := I) g Fvar hFvar t
    rw [hcentral] at h
    change DifferentiableAt ℝ (chartRepAt (I := I) γ
      (fun s => covDerivAlong (I := I) g γ Y s) t) t at h
    exact h
  have hDYdiff' : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (chartRepAt (I := I') γ'
        (fun s => covDerivAlong (I := I') g' γ' Y' s) t) t := by
    intro t _
    have h := variationField_covDeriv_chartRep_differentiableAt
      (I := I') g' Fvar' hFvar' t
    rw [hcentral'] at h
    change DifferentiableAt ℝ (chartRepAt (I := I') γ'
      (fun s => covDerivAlong (I := I') g' γ' Y' s) t) t at h
    exact h
  have hJ : ∀ t ∈ Icc (0 : ℝ) 1, Comparison.Variation.Jacobi.IsJacobiAt (I := I) g γ Y t := by
    intro t _
    simpa only [γ, Y, Fvar, zero_smul, add_zero] using
      intrinsic_jacobi (I := I) g hEnorm p u w t
  have hJ' : ∀ t ∈ Icc (0 : ℝ) 1, Comparison.Variation.Jacobi.IsJacobiAt (I := I') g' γ' Y' t := by
    intro t _
    simpa only [γ', Y', Fvar', zero_smul, add_zero] using
      intrinsic_jacobi (I := I') g' hEnorm' p' (i u) (i w) t
  have hY0 : Y 0 = 0 := by
    have hconst : (fun s : ℝ => Fvar s 0) = fun _ : ℝ => p := by
      funext s
      exact intrinsicGeodesic_zero (I := I) g hEnorm p
        (show TangentSpace I p from u + s • w)
    simp only [Y]
    rw [hconst, mfderiv_const]
    rfl
  have hY0' : Y' 0 = 0 := by
    have hconst : (fun s : ℝ => Fvar' s 0) = fun _ : ℝ => p' := by
      funext s
      exact intrinsicGeodesic_zero (I := I') g' hEnorm' p'
        (show TangentSpace I' p' from i u + s • i w)
    simp only [Y']
    rw [hconst, mfderiv_const]
    rfl
  have hD0 : (covDerivAlong (I := I) g γ Y 0 : E) = w := by
    simpa only [γ, Y, Fvar, zero_smul, add_zero] using
      intrinsic_jacobi_d0 (I := I) g hEnorm p u w
  have hD0' : (covDerivAlong (I := I') g' γ' Y' 0 : E) = i w := by
    simpa only [γ', Y', Fvar', zero_smul, add_zero] using
      intrinsic_jacobi_d0 (I := I') g' hEnorm' p' (i u) (i w)
  have hcoord : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a,
      g.inner (γ t) (frame a t) (Y t) =
        g'.inner (γ' t) (frame' a t) (Y' t) := by
    apply Comparison.Variation.Jacobi.jacobi_coord_xfer (I := I) (I' := I') (n := (8 : ℕ))
      (by norm_num) g γ g' γ' frame frame' Y Y' hC
      (fun t _ => hγ.contMDiffAt) (fun t _ => hγ'.contMDiffAt)
      hframeDiff hframeDiff' hframePar hframePar' hframeON hframeON'
      (fun _ _ => by rw [Fintype.card_fin]; rfl)
      (fun _ _ => by rw [Fintype.card_fin]; rfl)
      hYdiff hYdiff' hDYdiff hDYdiff' hJ hJ'
      (fun t ht a b => (hcoef t ht a b).trans (hcoef' t ht a b).symm)
      hCbound
    · intro a
      rw [hY0, hY0']
      simp
    · intro a
      rw [show covDerivAlong (I := I) g γ Y 0 = w from hD0,
        show covDerivAlong (I := I') g' γ' Y' 0 = i w from hD0',
        hframe0 a, hframe0' a, hγ0, hγ0']
      exact (hi (basis a) w).symm
  have hnormY :
      g'.inner (γ' 1) (Y' 1) (Y' 1) =
        g.inner (γ 1) (Y 1) (Y 1) := by
    rw [DifferentialGeometry.Geometry.Metric.Coordinates.inner_self_eq_sum_sq (I := I') g' (γ' 1)
        (by rw [Fintype.card_fin]; rfl)
        (fun a => frame' a 1) (hframeON' 1 (by norm_num)),
      DifferentialGeometry.Geometry.Metric.Coordinates.inner_self_eq_sum_sq (I := I) g (γ 1)
        (by rw [Fintype.card_fin]; rfl)
        (fun a => frame a 1) (hframeON 1 (by norm_num))]
    exact Finset.sum_congr rfl fun a _ => by
      rw [hcoord 1 (by norm_num) a]
  have hYone := intrinsic_jacobi_one (I := I) g hEnorm p u w
  have hYone' :=
    intrinsic_jacobi_one (I := I') g' hEnorm' p' (i u) (i w)
  dsimp only [Y, Y', Fvar, Fvar'] at hnormY
  rw [hYone, hYone'] at hnormY
  dsimp only [γ, γ', expMapIntrinsic] at hnormY
  exact hnormY

theorem cartanMap_sq_smul (κ : ℝ)
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (g' : SmoothRiemannianMetric I' M')
    (hEnorm' : ∀ (x : M') (w : TangentSpace I' x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g'.inner x w w)))
    {c : M} (B : Exponential.DiagonalExponential.DiagonalInverseBranch (I := I) g hEnorm c) (p : M)
    (p' : M') (i : E ≃L[ℝ] E)
    (hi : ∀ a b : E, g'.inner p' (i a) (i b) = g.inner p a b)
    (hR : ∀ (x : M) (X Y Z : TangentSpace I x),
      (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
          (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g) x)
        X Y Z =
          κ • (g.inner x Y Z • X - g.inner x X Z • Y))
    (hR' : ∀ (x : M') (X Y Z : TangentSpace I' x),
      (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I') g')
          (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I') g') x)
        X Y Z =
          κ • (g'.inner x Y Z • X - g'.inner x X Z • Y))
    {x : M} (hx : (p, x) ∈ B.dom) (Y : TangentSpace I x) :
    g'.inner (Exponential.Cartan.cartanMap B p g' hEnorm' p' i x)
        (mfderiv I I' (Exponential.Cartan.cartanMap B p g' hEnorm' p' i) x Y)
        (mfderiv I I' (Exponential.Cartan.cartanMap B p g' hEnorm' p' i) x Y) =
      g.inner x Y Y := by
  let invf : M → E := fun z => ((B.inv (p, z)).snd : E)
  let midf : M → E := (fun z : E => i z) ∘ invf
  let expf : E → M := fun u =>
    expMapIntrinsic (I := I) g hEnorm p
      (show TangentSpace I p from u)
  let expf' : E → M' := fun u =>
    expMapIntrinsic (I := I') g' hEnorm' p'
      (show TangentSpace I' p' from u)
  let u : E := invf x
  let w : E := mfderiv I 𝓘(ℝ, E) invf x Y
  let U : Set M := (fun z : M => (p, z)) ⁻¹' B.dom
  have hUopen : IsOpen U := by
    exact B.hom.open_target.preimage (continuous_const.prodMk continuous_id)
  have hxU : x ∈ U := hx
  have hinvOn : ContMDiffOn I 𝓘(ℝ, E) ∞ invf U := by
    simpa only [invf, U] using
      B.inv_fiberCoordinates_contMDiffOn_at_fixed_base (S := U) (fun z hz => hz)
  have hinv : MDifferentiableAt I 𝓘(ℝ, E) invf x :=
    (hinvOn.contMDiffAt (hUopen.mem_nhds hxU)).mdifferentiableAt
      (by simp)
  have hiDiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E)
      (fun z : E => i z) (invf x) :=
    i.mdifferentiableAt
  have hmid : MDifferentiableAt I 𝓘(ℝ, E) midf x := by
    exact hiDiff.comp x hinv
  have hexpInf : ContMDiffAt 𝓘(ℝ, E) I' ∞ expf' (midf x) :=
    (Exponential.Intrinsic.intrinsicFiber_smooth (I := I') g' hEnorm' p').contMDiffAt
  have hexp' : MDifferentiableAt 𝓘(ℝ, E) I' expf' (midf x) :=
    hexpInf.mdifferentiableAt (by simp)
  have hmidDeriv :
      mfderiv I 𝓘(ℝ, E) midf x Y = i w := by
    have hchain :=
      mfderiv_comp_apply
        (I := I) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E))
        (g := fun z : E => i z) (f := invf) (x := x)
        hiDiff hinv Y
    rw [ContinuousLinearEquiv.mfderiv_eq] at hchain
    change mfderiv I 𝓘(ℝ, E) ((fun z : E => i z) ∘ invf) x Y =
      i.toContinuousLinearMap (mfderiv I 𝓘(ℝ, E) invf x Y)
    exact hchain
  have hmapDeriv :
      mfderiv I I' (Exponential.Cartan.cartanMap B p g' hEnorm' p' i) x Y =
        mfderiv 𝓘(ℝ, E) I' expf' (i u) (i w) := by
    have hchain :=
      mfderiv_comp_apply
        (I := I) (I' := 𝓘(ℝ, E)) (I'' := I')
        (g := expf') (f := midf) (x := x)
        hexp' hmid Y
    rw [hmidDeriv] at hchain
    have hfun : Exponential.Cartan.cartanMap B p g' hEnorm' p' i = expf' ∘ midf := by
      funext z
      rfl
    rw [hfun]
    have hmidU : midf x = i u := by
      rfl
    rw [hmidU] at hchain
    exact hchain
  have htransfer :=
    expDiff_sq_xfer_smul (I := I) (I' := I') κ
      g hEnorm g' hEnorm' p p' u w i hi hR hR'
  have hbase : expf u = x := by
    simpa only [expf, invf, u] using B.exp_eq hx
  have hright :
      mfderiv 𝓘(ℝ, E) I expf u w = Y := by
    have hx' : x ∈ (B.fixed p).dom := by
      simpa only [Exponential.DiagonalExponential.DiagonalInverseBranch.fixed_target] using hx
    have h := Exponential.Inverse.exp_inv_mfderiv (I := I) (B.fixed p) hx' Y
    have hinvFun : (B.fixed p).inv = invf := by
      rfl
    rw [hinvFun] at h
    have hexp :
        (fun z : E =>
          expMapIntrinsic (I := I) g hEnorm p
            ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm z)) =
          expf := by
      funext z
      simp only [expf, tangentSpaceModelContinuousLinearEquiv_symm_apply]
    dsimp only at h
    rw [hexp] at h
    simp only [ContinuousLinearEquiv.symm_apply_apply] at h
    change
      tangentSpaceModelContinuousLinearEquiv (I := I) (expf u)
          (mfderiv 𝓘(ℝ, E) I expf u w) =
        tangentSpaceModelContinuousLinearEquiv (I := I) x Y at h
    rw [hbase] at h
    apply (tangentSpaceModelContinuousLinearEquiv (I := I) x).injective
    exact h
  have htransfer' :
      g'.inner (expf' (i u))
          (mfderiv 𝓘(ℝ, E) I' expf' (i u) (i w))
          (mfderiv 𝓘(ℝ, E) I' expf' (i u) (i w)) =
        g.inner (expf u)
          (mfderiv 𝓘(ℝ, E) I expf u w)
          (mfderiv 𝓘(ℝ, E) I expf u w) := by
    simpa only [expf, expf'] using htransfer
  have hsource :
      g.inner (expf u)
          (mfderiv 𝓘(ℝ, E) I expf u w)
          (mfderiv 𝓘(ℝ, E) I expf u w) =
        g.inner x Y Y := by
    rw [hbase] at hright ⊢
    rw [hright]
  rw [hmapDeriv]
  change
    g'.inner (expf' (i u))
        (mfderiv 𝓘(ℝ, E) I' expf' (i u) (i w))
        (mfderiv 𝓘(ℝ, E) I' expf' (i u) (i w)) =
      g.inner x Y Y
  exact htransfer'.trans hsource

theorem cartanMap_inner_smul (κ : ℝ)
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (g' : SmoothRiemannianMetric I' M')
    (hEnorm' : ∀ (x : M') (w : TangentSpace I' x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g'.inner x w w)))
    {c : M} (B : Exponential.DiagonalExponential.DiagonalInverseBranch (I := I) g hEnorm c) (p : M)
    (p' : M') (i : E ≃L[ℝ] E)
    (hi : ∀ a b : E, g'.inner p' (i a) (i b) = g.inner p a b)
    (hR : ∀ (x : M) (X Y Z : TangentSpace I x),
      (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
          (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g) x)
        X Y Z =
          κ • (g.inner x Y Z • X - g.inner x X Z • Y))
    (hR' : ∀ (x : M') (X Y Z : TangentSpace I' x),
      (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I') g')
          (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I') g') x)
        X Y Z =
          κ • (g'.inner x Y Z • X - g'.inner x X Z • Y))
    {x : M} (hx : (p, x) ∈ B.dom)
    (Y Z : TangentSpace I x) :
    g'.inner (Exponential.Cartan.cartanMap B p g' hEnorm' p' i x)
        (mfderiv I I' (Exponential.Cartan.cartanMap B p g' hEnorm' p' i) x Y)
        (mfderiv I I' (Exponential.Cartan.cartanMap B p g' hEnorm' p' i) x Z) =
      g.inner x Y Z := by
  exact DifferentialGeometry.Geometry.Metric.inner_eq_of_diag g g' x (Exponential.Cartan.cartanMap B p g' hEnorm' p' i x)
    (mfderiv I I' (Exponential.Cartan.cartanMap B p g' hEnorm' p' i) x)
    (cartanMap_sq_smul κ g hEnorm g' hEnorm' B p p' i hi hR hR' hx) Y Z

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.Exponential.Cartan

open DifferentialGeometry.Geometry

theorem cartanPartialDiffeomorph_inner_smul (κ : ℝ)
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (g' : SmoothRiemannianMetric I' M')
    (hEnorm' : ∀ (x : M') (w : TangentSpace I' x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g'.inner x w w)))
    {p : M} (B : DiagonalExponential.DiagonalInverseBranch (I := I) g hEnorm p)
    {p' : M'} (B' : DiagonalExponential.DiagonalInverseBranch (I := I') g' hEnorm' p')
    (i : E ≃L[ℝ] E)
    (hi : ∀ a b : E, g'.inner p' (i a) (i b) = g.inner p a b)
    (hR : ∀ (x : M) (X Y Z : TangentSpace I x),
      (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
          (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g) x)
        X Y Z =
          κ • (g.inner x Y Z • X - g.inner x X Z • Y))
    (hR' : ∀ (x : M') (X Y Z : TangentSpace I' x),
      (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I') g')
          (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I') g') x)
        X Y Z =
          κ • (g'.inner x Y Z • X - g'.inner x X Z • Y))
    {x : M} (hx : x ∈ (cartanPartialDiffeomorph B B' i).source)
    (Y Z : TangentSpace I x) :
    g'.inner (cartanPartialDiffeomorph B B' i x)
        (mfderiv I I' (cartanPartialDiffeomorph B B' i) x Y)
        (mfderiv I I' (cartanPartialDiffeomorph B B' i) x Z) =
      g.inner x Y Z := by
  have hdom : (p, x) ∈ B.dom := by
    have hx' := hx.1.1
    change (p, x) ∈ B.dom at hx'
    exact hx'
  rw [cartanPartialDiffeomorph_coe B B' i]
  exact cartanMap_inner_smul κ g hEnorm g' hEnorm' B p p' i hi hR hR'
    hdom Y Z

end DifferentialGeometry.Geometry.Exponential.Cartan

end CartanScaled

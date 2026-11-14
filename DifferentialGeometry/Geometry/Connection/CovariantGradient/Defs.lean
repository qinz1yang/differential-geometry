module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.ContinuousOn
public import DifferentialGeometry.Analysis.Integration.L2.Pairing.Defs
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Defs
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
public import DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS.Basic
public import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.Riemannian
public import DifferentialGeometry.Analysis.Calculus.Matrix.Continuity
public import DifferentialGeometry.Geometry.Connection.CovariantDerivativeSupport
public import DifferentialGeometry.Geometry.TensorField.Reindexing.CovariantSlot
public import DifferentialGeometry.Geometry.Connection.CovariantDerivative.CompactSupport

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Tensor.TensorRSRiemannian
open DifferentialGeometry.TensorRSNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

noncomputable def tensorCovDerivAt
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (x : M) (v : E) :
    TensorRSSpace r s I x :=
  tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g)
    (fun y : M => S.toSection y) x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma tensorCovDerivAt_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (x : M) (v : E) :
    tensorCovDerivAt (I := I) (M := M) g r s S x v =
      tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g)
        (fun y : M => S.toSection y) x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v) := rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma tensorCovDerivAt_add
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S₁ S₂ : SmoothCcTensor g r s) (x : M) (v : E) :
    tensorCovDerivAt (I := I) (M := M) g r s (S₁ + S₂) x v =
      tensorCovDerivAt (I := I) (M := M) g r s S₁ x v +
        tensorCovDerivAt (I := I) (M := M) g r s S₂ x v := by
  unfold tensorCovDerivAt
  have hpt : (fun y : M => (S₁ + S₂).toSection y) =
      (fun y : M => S₁.toSection y) + (fun y : M => S₂.toSection y) := by
    funext y
    rw [SmoothCcTensor.toSection_add]
    rfl
  rw [hpt]
  have hadd := (tensorRSCovariantDerivative I M r s
    (leviCivitaConnection (I := I) g)).isCovariantDerivativeOn.add
    (σ := fun y : M => S₁.toSection y)
    (σ' := fun y : M => S₂.toSection y)
    (S₁.toSection.contMDiff.mdifferentiable (by norm_num)).mdifferentiableAt
    (S₂.toSection.contMDiff.mdifferentiable (by norm_num)).mdifferentiableAt
    (by trivial : x ∈ (Set.univ : Set M))
  have hclm : (tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g)).toFun
        (fun y : M => S₁.toSection y + S₂.toSection y) x =
      (tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g)).toFun
          (fun y : M => S₁.toSection y) x +
      (tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g)).toFun
          (fun y : M => S₂.toSection y) x := hadd
  change (tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g)).toFun
      (fun y : M => S₁.toSection y + S₂.toSection y) x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v) = _
  rw [hclm]
  rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma tensorCovDerivAt_smul
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (c : ℝ) (S : SmoothCcTensor g r s) (x : M) (v : E) :
    tensorCovDerivAt (I := I) (M := M) g r s (c • S) x v =
      c • tensorCovDerivAt (I := I) (M := M) g r s S x v := by
  unfold tensorCovDerivAt
  have hpt : (fun y : M => (c • S).toSection y) =
      (fun _ : M => c) • (fun y : M => S.toSection y) := by
    funext y
    rw [SmoothCcTensor.toSection_smul]
    rfl
  rw [hpt]
  have hf_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun _ : M => c) := contMDiff_const
  have hf_mdiff : MDiffAt (fun y : M => c) x :=
    (hf_smooth.mdifferentiable (by norm_num)).mdifferentiableAt
  have hcov_leibniz :=
    (tensorRSCovariantDerivative I M r s
        (leviCivitaConnection (I := I) g)).isCovariantDerivativeOn.leibniz
      (σ := fun y : M => S.toSection y)
      (g := fun _ : M => c)
      (hσ := (S.toSection.contMDiff.mdifferentiable (by norm_num)).mdifferentiableAt)
      (hg := hf_mdiff)
      (hx := (by trivial : x ∈ (Set.univ : Set M)))
  have hext_zero : mvfderiv (I := I) (fun _ : M => c) x = 0 := by
    unfold mvfderiv
    simp [mfderiv_const]
  change (tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g)).toFun
      ((fun _ : M => c) • fun y : M => S.toSection y) x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v) = _
  rw [hcov_leibniz]
  rw [hext_zero]
  rw [ContinuousLinearMap.zero_smulRight, add_zero]
  rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma tensorCovDerivAt_eq_zero_of_eventuallyEq_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (x : M)
    (hx_nhds : ∀ᶠ y in 𝓝 x, S.toSection y = 0) (v : E) :
    tensorCovDerivAt (I := I) (M := M) g r s S x v = 0 := by
  classical
  rw [tensorCovDerivAt_def]
  exact CovariantDerivative.eq_zero_of_eventuallyEq_zero
    (I := I) (M := M)
    (nabla := tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g))
    (sigma := fun y : M => S.toSection y) hx_nhds _

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma tensorCovDerivAt_eq_zero_off_tsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) {x : M} (hx : x ∉ tsupport S.toFun) (v : E) :
    tensorCovDerivAt (I := I) (M := M) g r s S x v = 0 := by
  classical
  have hopen : IsOpen (tsupport S.toFun)ᶜ := (isClosed_tsupport _).isOpen_compl
  have hmem : x ∈ (tsupport S.toFun)ᶜ := hx
  have hnhd : (tsupport S.toFun)ᶜ ∈ 𝓝 x := hopen.mem_nhds hmem
  have hev : ∀ᶠ y in 𝓝 x, S.toSection y = 0 := by
    filter_upwards [hnhd] with y hy
    have hy_notsupp : y ∉ Function.support S.toFun := fun hyS => hy (subset_tsupport _ hyS)
    have hy_zero : S.toFun y = 0 := by
      simpa [Function.support, Function.mem_support] using hy_notsupp
    have hto : TensorRSSpace.toModel (S.toSection y) = 0 := by
      have : S.toFun y = TensorRSSpace.toModel (S.toSection y) := rfl
      rw [this] at hy_zero
      exact hy_zero
    have htoModel_zero : TensorRSSpace.toModel
        (0 : TensorRSSpace r s I y) = 0 := TensorRSSpace.toModel_zero
    have hcomb : TensorRSSpace.toModel (S.toSection y) =
        TensorRSSpace.toModel (0 : TensorRSSpace r s I y) := by
      rw [hto, htoModel_zero]
    exact (tensorRSSpaceContinuousLinearEquiv (I := I) _ _ _).injective hcomb
  exact tensorCovDerivAt_eq_zero_of_eventuallyEq_zero
    (I := I) (M := M) g r s S x hev v

noncomputable def covGradGradSection
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w : SmoothCcTensor g r s) :
    Π x : M, TangentSpace I x →L[ℝ] TensorRSSpace r s I x :=
  fun x => tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g)
    (fun y : M => w.toSection y) x

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma covGradGradSection_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w : SmoothCcTensor g r s) (x : M) (v : TangentSpace I x) :
    covGradGradSection (I := I) (M := M) g r s w x v =
      tensorCovDerivAt (I := I) (M := M) g r s w x
        (tangentSpaceModelContinuousLinearEquiv (I := I) x v) := by
  unfold covGradGradSection tensorCovDerivAt
  rw [(tangentSpaceModelContinuousLinearEquiv (I := I) x).symm_apply_apply]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma covGradGradSection_contMDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w : SmoothCcTensor g r s) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] TensorRSModel r s ℝ E)) ∞
      (fun x : M =>
        (⟨x, covGradGradSection (I := I) (M := M) g r s w x⟩ :
          TotalSpace (E →L[ℝ] TensorRSModel r s ℝ E)
            fun y : M => TangentSpace I y →L[ℝ] TensorRSSpace r s I y)) := by
  classical
  set covLC := tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g) with hcovLC
  have hcovLC_inst : CovariantDerivative.ContMDiffCovariantDerivative covLC ∞ :=
    inferInstance
  have hop : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] TensorRSModel r s ℝ E)) ∞
      (fun x : M => (⟨x, covLC.toFun (fun y : M => w.toSection y) x⟩ :
        TotalSpace (E →L[ℝ] TensorRSModel r s ℝ E)
          fun y : M => TangentSpace I y →L[ℝ] TensorRSSpace r s I y)) Set.univ :=
    hcovLC_inst.contMDiff.contMDiff (σ := fun y : M => w.toSection y)
      (w.toSection.contMDiff.contMDiffOn)
  rw [← contMDiffOn_univ]
  exact hop

noncomputable def covGradSmoothSection
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w : SmoothCcTensor g r s) :=
  letI : NormedAddCommGroup (TensorRSModel r (s + 1) ℝ E) :=
    tensorRSModelNormedAddCommGroup r (s + 1)
  letI : NormedSpace ℝ (TensorRSModel r (s + 1) ℝ E) :=
    tensorRSModelNormedSpace r (s + 1)
  letI : TopologicalSpace (TotalSpace (TensorRSModel r (s + 1) ℝ E)
      (fun y : M => TensorRSSpace r (s + 1) I y)) :=
    tensorRSBundleTopology r (s + 1)
  letI : FiberBundle (TensorRSModel r (s + 1) ℝ E)
      (fun y : M => TensorRSSpace r (s + 1) I y) :=
    tensorRSBundleFiber r (s + 1)
  have hcomp :
      ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r (s + 1) ℝ E)) ∞
        ((covGradBundleSmoothEquiv (I := I) (M := M) r s).toDiffeomorph ∘
          (fun x : M =>
            (⟨x, covGradGradSection (I := I) (M := M) g r s w x⟩ :
              TotalSpace (E →L[ℝ] TensorRSModel r s ℝ E)
                fun y : M => TangentSpace I y →L[ℝ] TensorRSSpace r s I y))) :=
    (covGradBundleSmoothEquiv (I := I) (M := M) r s).toDiffeomorph.contMDiff.comp
      (covGradGradSection_contMDiff (I := I) (M := M) g r s w)
  have hsmooth :
      ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r (s + 1) ℝ E)) ∞
        (fun x : M =>
          (⟨x, covGradBundleEquiv (I := I) (M := M) r s x
              (covGradGradSection (I := I) (M := M) g r s w x)⟩ :
            TotalSpace (TensorRSModel r (s + 1) ℝ E)
              fun y : M => TensorRSSpace r (s + 1) I y)) := by
    refine hcomp.congr ?_
    intro x
    rw [Function.comp_apply,
      covGradBundleSmoothEquiv_toDiffeomorph_apply (I := I) (M := M) r s x
        (covGradGradSection (I := I) (M := M) g r s w x)]
  (ContMDiffSection.mk
      (fun x : M => covGradBundleEquiv (I := I) (M := M) r s x
        (covGradGradSection (I := I) (M := M) g r s w x))
      hsmooth :
    Cₛ^∞⟮I; TensorRSModel r (s + 1) ℝ E,
      (fun x : M => TensorRSSpace r (s + 1) I x)⟯)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma covGradSmoothSection_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w : SmoothCcTensor g r s) (x : M) :
    covGradSmoothSection (I := I) (M := M) g r s w x =
      covGradBundleEquiv (I := I) (M := M) r s x
        (covGradGradSection (I := I) (M := M) g r s w x) := rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma covGradSmoothSection_toModel_eq_zero_off_tsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w : SmoothCcTensor g r s) {x : M} (hx : x ∉ tsupport w.toFun) :
    TensorRSSpace.toModel
      (covGradSmoothSection (I := I) (M := M) g r s w x) = 0 := by
  have hgrad_zero : covGradGradSection (I := I) (M := M) g r s w x = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [zero_apply, covGradGradSection_apply]
    exact tensorCovDerivAt_eq_zero_off_tsupport (I := I) (M := M) g r s w hx
      (tangentSpaceModelContinuousLinearEquiv (I := I) x v)
  rw [covGradSmoothSection_apply, hgrad_zero, map_zero, TensorRSSpace.toModel_zero]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma covGradSmoothSection_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w : SmoothCcTensor g r s) :
    HasCompactSupport
      (fun x : M => TensorRSSpace.toModel
        (covGradSmoothSection (I := I) (M := M) g r s w x)) := by
  classical
  have hw_supp : Function.support (fun x : M => TensorRSSpace.toModel (w.toSection x)) =
      {x : M | w.toSection x ≠ 0} := by
    ext x
    simp only [Function.mem_support, ne_eq]
    constructor
    · intro hx hzero
      exact hx (by rw [hzero, TensorRSSpace.toModel_zero])
    · intro hx hmodel
      apply hx
      apply (show Function.Injective (fun T : TensorRSSpace _ _ I _ => TensorRSSpace.toModel T) from
    (tensorRSSpaceContinuousLinearEquiv (I := I) _ _ _).injective)
      simpa [TensorRSSpace.toModel_zero] using hmodel
  have hw_compact : IsCompact (closure {x : M | w.toSection x ≠ 0}) := by
    rw [← hw_supp]
    simpa [HasCompactSupport, tsupport, SmoothCcTensor.toFun] using w.hasCompactSupport
  have hsupp : Function.support
      (fun x : M => TensorRSSpace.toModel
        (covGradSmoothSection (I := I) (M := M) g r s w x)) =
      {x : M | covGradGradSection (I := I) (M := M) g r s w x ≠ 0} := by
    ext x
    simp only [Function.mem_support, ne_eq, covGradSmoothSection_apply]
    constructor
    · intro hx hzero
      exact hx (by rw [hzero, map_zero, TensorRSSpace.toModel_zero])
    · intro hx hmodel
      apply hx
      let hinj : Function.Injective
          (fun T : TangentSpace I x →L[ℝ] TensorRSSpace r s I x =>
            TensorRSSpace.toModel
              ((covGradBundleEquiv (I := I) (M := M) r s x) T)) :=
        (tensorRSSpaceContinuousLinearEquiv (I := I) _ _ _).injective.comp
          (covGradBundleEquiv (I := I) (M := M) r s x).injective
      apply hinj
      simpa [TensorRSSpace.toModel_zero] using hmodel
  rw [HasCompactSupport, tsupport, hsupp]
  exact hw_compact.of_isClosed_subset isClosed_closure
    (by
      simpa [covGradGradSection] using
        covariantDerivative_tsupport_subset
          (TensorRSNabla.tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g))
          w.toSection)

noncomputable def covGrad (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    SmoothCcTensor g r s → SmoothCcTensor g r (s + 1) :=
  fun w =>
    { toSection := covGradSmoothSection (I := I) (M := M) g r s w
      hasCompactSupport :=
        covGradSmoothSection_hasCompactSupport (I := I) (M := M) g r s w }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma covGrad_toSection
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w : SmoothCcTensor g r s) :
    (covGrad (I := I) (M := M) g r s w).toSection =
      covGradSmoothSection (I := I) (M := M) g r s w := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
theorem covGrad_toSection_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w : SmoothCcTensor g r s) (x : M) :
    (covGrad (I := I) (M := M) g r s w).toSection x =
      covGradBundleEquiv (I := I) (M := M) r s x
        (tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g)
          (fun y : M => w.toSection y) x) := by
  rw [covGrad_toSection, covGradSmoothSection_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
theorem covGrad_toSection_apply_eval
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w : SmoothCcTensor g r s) (x : M)
    (D : Tensor0SSpace r I x) (v : Fin (s + 1) → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (covGrad (I := I) (M := M) g r s w).toSection x) D) v =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          tensorCovDerivAt (I := I) (M := M) g r s w x (v 0)) D)
        (Matrix.vecTail v) := by
  rw [covGrad_toSection_apply]
  rw [covGradBundleEquiv_apply_toModel]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
theorem covGrad_toSection_apply_natural
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w : SmoothCcTensor g r s) (x : M)
    (D : Tensor0SSpace r I x) (v : Fin (s + 1) → TangentSpace I x) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (covGrad (I := I) (M := M) g r s w).toSection x) D) v =
      Tensor0SSpace.eval
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          tensorCovDerivAt (I := I) (M := M) g r s w x
            (tangentSpaceModelContinuousLinearEquiv (I := I) x (v 0))) D)
        (Matrix.vecTail v) := by
  rw [covGrad_toSection_apply, covGradBundleEquiv_apply_eval, tensorCovDerivAt_def,
    ContinuousLinearEquiv.symm_apply_apply]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma covGradGradSection_add
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w₁ w₂ : SmoothCcTensor g r s) (x : M) :
    covGradGradSection (I := I) (M := M) g r s (w₁ + w₂) x =
      covGradGradSection (I := I) (M := M) g r s w₁ x +
        covGradGradSection (I := I) (M := M) g r s w₂ x := by
  apply ContinuousLinearMap.ext
  intro v
  rw [add_apply, covGradGradSection_apply,
    covGradGradSection_apply, covGradGradSection_apply]
  exact tensorCovDerivAt_add (I := I) (M := M) g r s w₁ w₂ x
    (tangentSpaceModelContinuousLinearEquiv (I := I) x v)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma covGradGradSection_smul
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (c : ℝ) (w : SmoothCcTensor g r s) (x : M) :
    covGradGradSection (I := I) (M := M) g r s (c • w) x =
      c • covGradGradSection (I := I) (M := M) g r s w x := by
  apply ContinuousLinearMap.ext
  intro v
  rw [smul_apply, covGradGradSection_apply,
    covGradGradSection_apply]
  exact tensorCovDerivAt_smul (I := I) (M := M) g r s c w x
    (tangentSpaceModelContinuousLinearEquiv (I := I) x v)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
theorem covGrad_add
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w₁ w₂ : SmoothCcTensor g r s) :
    covGrad (I := I) (M := M) g r s (w₁ + w₂) =
      covGrad (I := I) (M := M) g r s w₁ +
        covGrad (I := I) (M := M) g r s w₂ := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [show ((covGrad (I := I) (M := M) g r s w₁ +
        covGrad (I := I) (M := M) g r s w₂).toSection x) =
      (covGrad (I := I) (M := M) g r s w₁).toSection x +
        (covGrad (I := I) (M := M) g r s w₂).toSection x from rfl]
  rw [covGrad_toSection_apply, covGrad_toSection_apply, covGrad_toSection_apply]
  rw [show (tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g)
        (fun y : M => (w₁ + w₂).toSection y) x) =
      covGradGradSection (I := I) (M := M) g r s (w₁ + w₂) x from rfl,
    show (tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g)
        (fun y : M => w₁.toSection y) x) =
      covGradGradSection (I := I) (M := M) g r s w₁ x from rfl,
    show (tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g)
        (fun y : M => w₂.toSection y) x) =
      covGradGradSection (I := I) (M := M) g r s w₂ x from rfl,
    covGradGradSection_add (I := I) (M := M) g r s w₁ w₂ x, map_add]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
theorem covGrad_smul
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (c : ℝ) (w : SmoothCcTensor g r s) :
    covGrad (I := I) (M := M) g r s (c • w) =
      c • covGrad (I := I) (M := M) g r s w := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [show ((c • covGrad (I := I) (M := M) g r s w).toSection x) =
      c • (covGrad (I := I) (M := M) g r s w).toSection x from rfl]
  rw [covGrad_toSection_apply, covGrad_toSection_apply]
  rw [show (tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g)
        (fun y : M => (c • w).toSection y) x) =
      covGradGradSection (I := I) (M := M) g r s (c • w) x from rfl,
    show (tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g)
        (fun y : M => w.toSection y) x) =
      covGradGradSection (I := I) (M := M) g r s w x from rfl,
    covGradGradSection_smul (I := I) (M := M) g r s c w x, map_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
@[simp] theorem covGrad_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    covGrad (I := I) (M := M) g r s (0 : SmoothCcTensor g r s) = 0 := by
  have h := covGrad_smul (I := I) (M := M) g r s (0 : ℝ) 0
  rwa [zero_smul, zero_smul] at h

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end

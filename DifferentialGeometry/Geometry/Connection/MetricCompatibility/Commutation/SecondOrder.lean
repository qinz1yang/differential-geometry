module

public import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Commutation.FirstOrder
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
    CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Geometry
namespace Connection

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]



def nablaTensorCurvSec
    (g : SmoothRiemannianMetric I M) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {𝒱 : M → Type*} [∀ x, AddCommGroup (𝒱 x)] [∀ x, Module ℝ (𝒱 x)]
    [∀ x, TopologicalSpace (𝒱 x)] [TopologicalSpace (TotalSpace F 𝒱)]
    [∀ x, IsTopologicalAddGroup (𝒱 x)] [∀ x, ContinuousSMul ℝ (𝒱 x)]
    [FiberBundle F 𝒱]
    (cov : CovariantDerivative I F 𝒱)
    (X Y Z : Π b : M, TangentSpace I b) (V : Π b : M, 𝒱 b) (x : M) : 𝒱 x :=
  cov.toFun (fun b => riemannSec cov Y Z V b) x (X x)
    - riemannSec cov (covApply (leviCivitaConnection (I := I) g) X Y) Z V x
    - riemannSec cov Y (covApply (leviCivitaConnection (I := I) g) X Z) V x
    - riemannSec cov Y Z (covApply cov X V) x

def secondOrderChristoffelResidual
    (g : SmoothRiemannianMetric I M) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {𝒱 : M → Type*} [∀ x, AddCommGroup (𝒱 x)] [∀ x, Module ℝ (𝒱 x)]
    [∀ x, TopologicalSpace (𝒱 x)] [TopologicalSpace (TotalSpace F 𝒱)]
    [∀ x, IsTopologicalAddGroup (𝒱 x)] [∀ x, ContinuousSMul ℝ (𝒱 x)]
    [FiberBundle F 𝒱]
    (cov : CovariantDerivative I F 𝒱)
    (B w : Π b : M, TangentSpace I b) (V : Π b : M, 𝒱 b) (x : M) : 𝒱 x :=
  cov.toFun (covApply cov B V) x (VectorField.mlieBracket I B w x)
    + cov.toFun (covApply cov (VectorField.mlieBracket I B w) V) x (B x)
    - (2 : ℝ) • cov.toFun (covApply cov (covApply (leviCivitaConnection (I := I) g) B w) V) x (B x)
    + cov.toFun V x ((covApply (leviCivitaConnection (I := I) g) B
        (covApply (leviCivitaConnection (I := I) g) B w)) x)
    - cov.toFun (covApply cov w V) x ((covApply (leviCivitaConnection (I := I) g) B B) x)
    + cov.toFun V x ((covApply (leviCivitaConnection (I := I) g)
        (covApply (leviCivitaConnection (I := I) g) B B) w) x)
    + cov.toFun (covApply cov (covApply (leviCivitaConnection (I := I) g) B B) V) x (w x)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] in
lemma secondOrderChristoffelResidual_def
    (g : SmoothRiemannianMetric I M) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {𝒱 : M → Type*} [∀ x, AddCommGroup (𝒱 x)] [∀ x, Module ℝ (𝒱 x)]
    [∀ x, TopologicalSpace (𝒱 x)] [TopologicalSpace (TotalSpace F 𝒱)]
    [∀ x, IsTopologicalAddGroup (𝒱 x)] [∀ x, ContinuousSMul ℝ (𝒱 x)]
    [FiberBundle F 𝒱]
    (cov : CovariantDerivative I F 𝒱)
    (B w : Π b : M, TangentSpace I b) (V : Π b : M, 𝒱 b) (x : M) :
    secondOrderChristoffelResidual (I := I) g cov B w V x =
      cov.toFun (covApply cov B V) x (VectorField.mlieBracket I B w x)
        + cov.toFun (covApply cov (VectorField.mlieBracket I B w) V) x (B x)
        - (2 : ℝ) • cov.toFun (covApply cov (covApply (leviCivitaConnection (I := I) g) B w) V) x (B x)
        + cov.toFun V x ((covApply (leviCivitaConnection (I := I) g) B
            (covApply (leviCivitaConnection (I := I) g) B w)) x)
        - cov.toFun (covApply cov w V) x ((covApply (leviCivitaConnection (I := I) g) B B) x)
        + cov.toFun V x ((covApply (leviCivitaConnection (I := I) g)
            (covApply (leviCivitaConnection (I := I) g) B B) w) x)
        + cov.toFun (covApply cov (covApply (leviCivitaConnection (I := I) g) B B) V) x (w x) := rfl

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] in
lemma nablaTensorCurvSec_def
    (g : SmoothRiemannianMetric I M) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {𝒱 : M → Type*} [∀ x, AddCommGroup (𝒱 x)] [∀ x, Module ℝ (𝒱 x)]
    [∀ x, TopologicalSpace (𝒱 x)] [TopologicalSpace (TotalSpace F 𝒱)]
    [∀ x, IsTopologicalAddGroup (𝒱 x)] [∀ x, ContinuousSMul ℝ (𝒱 x)]
    [FiberBundle F 𝒱]
    (cov : CovariantDerivative I F 𝒱)
    (X Y Z : Π b : M, TangentSpace I b) (V : Π b : M, 𝒱 b) (x : M) :
    nablaTensorCurvSec (I := I) g cov X Y Z V x =
      cov.toFun (fun b => riemannSec cov Y Z V b) x (X x)
        - riemannSec cov (covApply (leviCivitaConnection (I := I) g) X Y) Z V x
        - riemannSec cov Y (covApply (leviCivitaConnection (I := I) g) X Z) V x
        - riemannSec cov Y Z (covApply cov X V) x := rfl

section AbstractThirdOrder

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {𝒱 : M → Type*} [∀ x, AddCommGroup (𝒱 x)] [∀ x, Module ℝ (𝒱 x)]
  [∀ x, TopologicalSpace (𝒱 x)] [TopologicalSpace (TotalSpace F 𝒱)]
  [∀ x, IsTopologicalAddGroup (𝒱 x)] [∀ x, ContinuousSMul ℝ (𝒱 x)]
  [FiberBundle F 𝒱] [VectorBundle ℝ F 𝒱] [ContMDiffVectorBundle ∞ F 𝒱 I]

omit [CompactSpace M] [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
    [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F 𝒱 I] in
omit [BoundarylessManifold I M] [T2Space M] in
theorem nablaTensorCurvSec_congr
    (g : SmoothRiemannianMetric I M) (D C : CovariantDerivative I F 𝒱)
    [ContMDiffCovariantDerivative D ∞] [ContMDiffCovariantDerivative C ∞]
    (hDC : ∀ (σ : (y : M) → 𝒱 y) (y : M),
      MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) y → D σ y = C σ y)
    {X Y Z : Π b : M, TangentSpace I b} {V : Π b : M, 𝒱 b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Z))
    (hV : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% V)) (x : M) :
    nablaTensorCurvSec g D X Y Z V x = nablaTensorCurvSec g C X Y Z V x := by
  have hXV : covApply D X V = covApply C X V := by
    funext y
    exact covApply_congr D C (fun σ hσ => hDC σ y hσ) X
      ((hV y).mdifferentiableAt (by simp))
  have hR : riemannSec D Y Z V = riemannSec C Y Z V := by
    funext y
    exact riemannSec_congr D C hDC hY hZ hV y
  have hR_at := (riemannSec_contMDiff (cov := D) hY hZ hV x).mdifferentiableAt
    (by simp)
  unfold nablaTensorCurvSec
  rw [hDC _ x hR_at, hR, hXV,
    riemannSec_congr D C hDC
      (covApply_contMDiff (cov := leviCivitaConnection g) hX hY) hZ hV x,
    riemannSec_congr D C hDC hY
      (covApply_contMDiff (cov := leviCivitaConnection g) hX hZ) hV x,
    riemannSec_congr D C hDC hY hZ (covApply_contMDiff (cov := C) hX hV) x]

omit [CompactSpace M] [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
    [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F 𝒱 I] in
omit [BoundarylessManifold I M] [T2Space M] in
theorem secondOrderChristoffelResidual_congr
    (g : SmoothRiemannianMetric I M) (D C : CovariantDerivative I F 𝒱)
    [ContMDiffCovariantDerivative D ∞]
    (hDC : ∀ (σ : (y : M) → 𝒱 y) (y : M),
      MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) y → D σ y = C σ y)
    {B w : Π b : M, TangentSpace I b} {V : Π b : M, 𝒱 b}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% B))
    (hw : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% w))
    (hV : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% V)) (x : M) :
    secondOrderChristoffelResidual g D B w V x =
      secondOrderChristoffelResidual g C B w V x := by
  have happly (A : Π b : M, TangentSpace I b) : covApply D A V = covApply C A V := by
    funext y
    exact covApply_congr D C (fun σ hσ => hDC σ y hσ) A
      ((hV y).mdifferentiableAt (by simp))
  have hbr := mlieBracket_contMDiff (I := I) hB hw
  have hBw := covApply_contMDiff (cov := leviCivitaConnection g) hB hw
  have hBB := covApply_contMDiff (cov := leviCivitaConnection g) hB hB
  have hVB := (covApply_contMDiff (cov := D) hB hV x).mdifferentiableAt (by simp)
  have hVbr := (covApply_contMDiff (cov := D) hbr hV x).mdifferentiableAt (by simp)
  have hVBw := (covApply_contMDiff (cov := D) hBw hV x).mdifferentiableAt (by simp)
  have hVw := (covApply_contMDiff (cov := D) hw hV x).mdifferentiableAt (by simp)
  have hVBB := (covApply_contMDiff (cov := D) hBB hV x).mdifferentiableAt (by simp)
  unfold secondOrderChristoffelResidual
  rw [hDC _ x hVB, hDC _ x hVbr, hDC _ x hVBw, hDC _ x hVw, hDC _ x hVBB,
    hDC V x ((hV x).mdifferentiableAt (by simp)),
    happly B, happly (VectorField.mlieBracket I B w), happly (covApply (leviCivitaConnection g) B w),
    happly w, happly (covApply (leviCivitaConnection g) B B)]

omit [CompactSpace M] [I.Boundaryless] in
omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F 𝒱 I] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] in
lemma thirdOrder_commutation_abstract
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I F 𝒱)
    [hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {B w : Π b : M, TangentSpace I b} {V : Π b : M, 𝒱 b} {x : M}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% B))
    (hw : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% w))
    (hV : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% V)) :
    (cov.toFun (covApply cov B (covApply cov w V)) x (B x)
        - (2 : ℝ) • cov.toFun (covApply cov (covApply (leviCivitaConnection (I := I) g) B w) V) x (B x)
        + cov.toFun V x ((covApply (leviCivitaConnection (I := I) g) B
            (covApply (leviCivitaConnection (I := I) g) B w)) x)
        - cov.toFun (covApply cov w V) x ((covApply (leviCivitaConnection (I := I) g) B B) x)
        + cov.toFun V x ((covApply (leviCivitaConnection (I := I) g)
            (covApply (leviCivitaConnection (I := I) g) B B) w) x))
      - (cov.toFun (covApply cov B (covApply cov B V)) x (w x)
          - cov.toFun (covApply cov (covApply (leviCivitaConnection (I := I) g) B B) V) x (w x)) =
      nablaTensorCurvSec (I := I) g cov B B w V x
        + (riemannSec cov (covApply (leviCivitaConnection (I := I) g) B B) w V x
            + riemannSec cov B (covApply (leviCivitaConnection (I := I) g) B w) V x
            + (2 : ℝ) • riemannSec cov B w (covApply cov B V) x)
        + secondOrderChristoffelResidual (I := I) g cov B w V x := by
  classical
  have hwBV : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% (covApply cov w (covApply cov B V))) :=
    covApply_covApply_contMDiff (cov := cov) hw hB hV
  have hbr : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (VectorField.mlieBracket I B w)) :=
    mlieBracket_contMDiff (I := I) hB hw
  have hbrV : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (T% (covApply cov (VectorField.mlieBracket I B w) V)) :=
    covApply_contMDiff (cov := cov) hbr hV
  have hRsec : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% (fun b : M => riemannSec cov B w V b)) :=
    riemannSec_contMDiff (cov := cov) hB hw hV
  have hSW : covApply cov B (covApply cov w V) =
      covApply cov w (covApply cov B V)
        + covApply cov (VectorField.mlieBracket I B w) V
        + (fun b : M => riemannSec cov B w V b) := by
    funext y
    have := covApply_outer_swap_eq_riemannSec cov B w V y
    simp only [Pi.add_apply, covApply_apply]
    rw [this]
  have hsplit : cov.toFun (covApply cov B (covApply cov w V)) x (B x) =
      cov.toFun (covApply cov w (covApply cov B V)) x (B x)
        + cov.toFun (covApply cov (VectorField.mlieBracket I B w) V) x (B x)
        + cov.toFun (fun b : M => riemannSec cov B w V b) x (B x) := by
    have h1 : MDiffAt (T% (covApply cov w (covApply cov B V))) x :=
      (hwBV x).mdifferentiableAt (by simp)
    have h2 : MDiffAt (T% (covApply cov (VectorField.mlieBracket I B w) V)) x :=
      (hbrV x).mdifferentiableAt (by simp)
    have h3 : MDiffAt (T% (fun b : M => riemannSec cov B w V b)) x :=
      (hRsec x).mdifferentiableAt (by simp)
    have h12 : MDiffAt (T% (covApply cov w (covApply cov B V)
        + covApply cov (VectorField.mlieBracket I B w) V)) x :=
      mdifferentiableAt_add_section h1 h2
    rw [hSW]
    rw [cov.isCovariantDerivativeOnUniv.add h12 h3,
        cov.isCovariantDerivativeOnUniv.add h1 h2]
    simp only [add_apply]
  have hswap2 := covApply_outer_swap_eq_riemannSec cov B w (covApply cov B V) x
  have hcurv : cov.toFun (fun b : M => riemannSec cov B w V b) x (B x) =
      nablaTensorCurvSec (I := I) g cov B B w V x
        + riemannSec cov (covApply (leviCivitaConnection (I := I) g) B B) w V x
        + riemannSec cov B (covApply (leviCivitaConnection (I := I) g) B w) V x
        + riemannSec cov B w (covApply cov B V) x := by
    rw [nablaTensorCurvSec_def]; abel
  rw [secondOrderChristoffelResidual_def, hsplit, hswap2, hcurv]
  simp only [two_smul]
  abel

end AbstractThirdOrder

section Reductions

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
lemma covGrad_covDeriv_innerSlot_secondOrder_eq_abstract
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    {B w : Π b : M, TangentSpace I b}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% B)) (x : M) :
    tensor0SCurry (I := I) (M := M) s x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          Reindexing.CovariantSlot.covGradBundleEquiv (I := I) (M := M) 0 s x
            ((tensorCov (I := I) g 0 s).toFun
              (fun y : M => tensorSecondCovDeriv (I := I) g 0 s B B
                (fun z : M => S.toSection z) y) x))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) (w x) =
      (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)).toFun
          (covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)) B
            (covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)) B
              (unitEvalSection (I := I) (M := M) g s S))) x (w x) -
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)).toFun
          (covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g))
            (covApply (leviCivitaConnection (I := I) g) B B)
            (unitEvalSection (I := I) (M := M) g s S)) x (w x) := by
  classical
  set nab := TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g) with hnab
  set V := unitEvalSection (I := I) (M := M) g s S with hV
  rw [tensor0S_curry_covGradBundleEquiv_unit (I := I) (M := M) s x
    ((tensorCov (I := I) g 0 s).toFun
      (fun y : M => tensorSecondCovDeriv (I := I) g 0 s B B
        (fun z : M => S.toSection z) y) x) (w x)]
  have hSsec : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 s ℝ E)
        (E := fun z : M => TensorRSSpace 0 s I z) y (S.toSection y)) :=
    S.toSection.contMDiff
  have hBBsm : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 s ℝ E)
        (E := fun z : M => TensorRSSpace 0 s I z) y
        (covApply (tensorCov (I := I) g 0 s) B
          (covApply (tensorCov (I := I) g 0 s) B (fun z : M => S.toSection z)) y)) :=
    covApplyRS_contMDiff (I := I) g 0 s
      (covApplyRS_contMDiff (I := I) g 0 s hSsec hB) hB
  have hDBsm : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 s ℝ E)
        (E := fun z : M => TensorRSSpace 0 s I z) y
        (covApply (tensorCov (I := I) g 0 s) (covApply (leviCivitaConnection (I := I) g) B B)
          (fun z : M => S.toSection z) y)) :=
    covApplyRS_contMDiff (I := I) g 0 s hSsec
      (covApply_contMDiff (cov := leviCivitaConnection (I := I) g) hB hB)
  have hHsmooth : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 s ℝ E)
        (E := fun z : M => TensorRSSpace 0 s I z) y
        (tensorSecondCovDeriv (I := I) g 0 s B B (fun z : M => S.toSection z) y)) := by
    have hsub := hBBsm.sub_section hDBsm
    refine hsub.congr ?_
    intro y
    rw [tensorSecondCovDeriv_def]
    rfl
  set σ : Cₛ^∞⟮I; TensorRSModel 0 s ℝ E, (fun y : M => TensorRSSpace 0 s I y)⟯ :=
    ContMDiffSection.mk
      (fun y : M => tensorSecondCovDeriv (I := I) g 0 s B B (fun z : M => S.toSection z) y)
      hHsmooth with hσ
  have hσapp : ∀ y : M, σ y =
      tensorSecondCovDeriv (I := I) g 0 s B B (fun z : M => S.toSection z) y := fun y => rfl
  rw [show (fun y : M => tensorSecondCovDeriv (I := I) g 0 s B B
        (fun z : M => S.toSection z) y) = (fun y : M => σ y) from
    funext (fun y => (hσapp y).symm)]
  rw [covDeriv_unit_eval_eq (I := I) (M := M) g s σ x (w x)]
  rw [show (fun y : M => (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace s I y from σ y)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) =
      (fun y : M => nab.toFun (covApply nab B V) y (B y) - nab.toFun V y
        ((leviCivitaConnection (I := I) g).toFun B y (B y))) from by
    funext y
    rw [hσapp y]
    exact tensorSecondCovDeriv_unit_eval (I := I) (M := M) g s S hB y]
  have hVsm : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (Tensor0SModel s ℝ E)
        (E := fun z : M => Tensor0SSpace s I z) y (V y)) :=
    contMDiff_unitEvalSection (I := I) (M := M) g s S
  have hDsm : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (covApply (leviCivitaConnection (I := I) g) B B)) :=
    covApply_contMDiff (cov := leviCivitaConnection (I := I) g) hB hB
  have h1 := (covApply_covApply_contMDiff (cov := nab) hB hB hVsm x).mdifferentiableAt (by simp)
  have h2 := (covApply_contMDiff (cov := nab) hDsm hVsm x).mdifferentiableAt (by simp)
  rw [show (fun y : M => nab.toFun (covApply nab B V) y (B y) - nab.toFun V y
        ((leviCivitaConnection (I := I) g).toFun B y (B y))) =
      covApply nab B (covApply nab B V) - covApply nab (covApply (leviCivitaConnection (I := I) g) B B) V
        from by
    funext y
    simp only [Pi.sub_apply, covApply_apply]]
  rw [cov_toFun_sub nab h1 h2]
  simp only [sub_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
lemma curry_covApply_unitGradFieldCovariantTensor_eq_abstractHess
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    {B w : Π b : M, TangentSpace I b}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% B))
    (hw : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% w)) (y : M) :
    Connection.Realization.Tensor0SBridge.curriedSection I M
        (covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g)) B
          (unitGradFieldCovariantTensor (I := I) (M := M) g s S)) y (w y) =
      (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)).toFun
          (covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)) w
            (unitEvalSection (I := I) (M := M) g s S)) y (B y) -
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)).toFun
          (unitEvalSection (I := I) (M := M) g s S) y
          ((covApply (leviCivitaConnection (I := I) g) B w) y) := by
  classical
  set nab1 := TensorNabla.Tensor0S.tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g) with hn1
  set nab := TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g) with hn
  set U := unitGradFieldCovariantTensor (I := I) (M := M) g s S with hU
  set V := unitEvalSection (I := I) (M := M) g s S with hV
  have hcov : Connection.Realization.Tensor0SBridge.curriedSection I M (covApply nab1 B U) y (w y) =
      tensor0SCurry (I := I) (M := M) s y (nab1.toFun U y (B y)) (w y) := by
    rw [Connection.Realization.curriedSection_apply]; rfl
  rw [hcov]
  have hcurl := curry_covDeriv_succ_eq_covDeriv_curriedSection_sub_connCorrection (I := I) (M := M) g s U
    (Vfield := B) (Y := w) (x := y)
    ((contMDiff_curried_unitGradFieldCovariantTensor (I := I) (M := M) g s S y).mdifferentiableAt (by simp))
    ((hB y).mdifferentiableAt (by simp)) ((hw y).mdifferentiableAt (by simp))
  rw [hcurl]
  rw [curriedSection_unitGradFieldCovariantTensor_eq_covApply_abstract (I := I) (M := M) g s S w]
  rw [curriedSection_unitGradFieldCovariantTensor_apply (I := I) (M := M) g s S y
    ((leviCivitaConnection (I := I) g).toFun w y (B y))]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
lemma covGrad_covDeriv_leadingSlot_secondOrder_eq_abstract
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    {B w : Π b : M, TangentSpace I b}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% B))
    (hw : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% w)) (x : M) :
    tensor0SCurry (I := I) (M := M) s x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          tensorSecondCovDeriv (I := I) g 0 (s + 1) B B
            (fun y : M => (covGrad (I := I) (M := M) g 0 s S).toSection y) x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) (w x) =
      (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)).toFun
          (covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)) B
            (covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)) w
              (unitEvalSection (I := I) (M := M) g s S))) x (B x)
        - (2 : ℝ) • (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)).toFun
            (covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g))
              (covApply (leviCivitaConnection (I := I) g) B w)
              (unitEvalSection (I := I) (M := M) g s S)) x (B x)
        + (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)).toFun
            (unitEvalSection (I := I) (M := M) g s S) x
            ((covApply (leviCivitaConnection (I := I) g) B (covApply (leviCivitaConnection (I := I) g) B w)) x)
        - (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)).toFun
            (covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)) w
              (unitEvalSection (I := I) (M := M) g s S)) x
            ((covApply (leviCivitaConnection (I := I) g) B B) x)
        + (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)).toFun
            (unitEvalSection (I := I) (M := M) g s S) x
            ((covApply (leviCivitaConnection (I := I) g) (covApply (leviCivitaConnection (I := I) g) B B) w) x) := by
  classical
  let lc := leviCivitaConnection (I := I) g
  let nab := TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s lc
  let nab1 := TensorNabla.Tensor0S.tensor0SCovariantDerivative I M (s + 1) lc
  let U := unitGradFieldCovariantTensor (I := I) (M := M) g s S
  let V := unitEvalSection (I := I) (M := M) g s S
  let Cw := covApply lc B w
  let BB := covApply lc B B
  change _ =
    nab.toFun (covApply nab B (covApply nab w V)) x (B x)
      - (2 : ℝ) • nab.toFun (covApply nab Cw V) x (B x)
      + nab.toFun V x (covApply lc B Cw x)
      - nab.toFun (covApply nab w V) x (BB x)
      + nab.toFun V x (covApply lc BB w x)
  have hCwsm : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Cw) :=
    covApply_contMDiff (cov := lc) hB hw
  have hBBsm : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% BB) :=
    covApply_contMDiff (cov := lc) hB hB
  have hUsm : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel (s + 1) ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (Tensor0SModel (s + 1) ℝ E)
        (E := fun z : M => Tensor0SSpace (s + 1) I z) y (U y)) :=
    contMDiff_unitGradFieldCovariantTensor (I := I) (M := M) g s S
  have hBUsm : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel (s + 1) ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (Tensor0SModel (s + 1) ℝ E)
        (E := fun z : M => Tensor0SSpace (s + 1) I z) y (covApply nab1 B U y)) :=
    covApply_contMDiff (cov := nab1) hB hUsm
  have hcurBU : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (E →L[ℝ] Tensor0SModel s ℝ E)
        (E := fun z : M => (TangentSpace I z →L[ℝ] Tensor0SSpace s I z)) y
        (Connection.Realization.Tensor0SBridge.curriedSection I M (covApply nab1 B U) y)) :=
    (Connection.Realization.contMDiff_curriedSection_iff_section (I := I) (M := M)
      (covApply nab1 B U)).mp hBUsm
  have hVsm : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (Tensor0SModel s ℝ E)
        (E := fun z : M => Tensor0SSpace s I z) y (V y)) :=
    contMDiff_unitEvalSection (I := I) (M := M) g s S
  have hsection :
      (fun y : M => Connection.Realization.Tensor0SBridge.curriedSection I M (covApply nab1 B U) y (w y)) =
        covApply nab B (covApply nab w V) - covApply nab Cw V := by
    funext y
    exact curry_covApply_unitGradFieldCovariantTensor_eq_abstractHess
      (I := I) (M := M) g s S hB hw y
  have hfirst : nab.toFun
      (fun y : M => Connection.Realization.Tensor0SBridge.curriedSection I M (covApply nab1 B U) y (w y)) x (B x) =
      nab.toFun (covApply nab B (covApply nab w V)) x (B x) -
        nab.toFun (covApply nab Cw V) x (B x) := by
    have h1 := (covApply_covApply_contMDiff (cov := nab) hB hw hVsm x).mdifferentiableAt
      (by simp)
    have h2 := (covApply_contMDiff (cov := nab) hCwsm hVsm x).mdifferentiableAt (by simp)
    rw [hsection]
    exact congrArg (fun D : TangentSpace I x →L[ℝ] Tensor0SSpace s I x => D (B x))
      (cov_toFun_sub nab h1 h2)
  have hcorrection :
      Connection.Realization.Tensor0SBridge.curriedSection I M (covApply nab1 B U) x (Cw x) =
        nab.toFun (covApply nab Cw V) x (B x) - nab.toFun V x (covApply lc B Cw x) :=
    curry_covApply_unitGradFieldCovariantTensor_eq_abstractHess
      (I := I) (M := M) g s S (w := Cw) hB hCwsm x
  have hleading : tensor0SCurry (I := I) (M := M) s x
      (nab1.toFun (covApply nab1 B U) x (B x)) (w x) =
        (nab.toFun (covApply nab B (covApply nab w V)) x (B x) -
          nab.toFun (covApply nab Cw V) x (B x)) -
        (nab.toFun (covApply nab Cw V) x (B x) - nab.toFun V x (covApply lc B Cw x)) := by
    calc
      _ = nab.toFun
          (fun y : M => Connection.Realization.Tensor0SBridge.curriedSection I M (covApply nab1 B U) y (w y)) x (B x) -
          Connection.Realization.Tensor0SBridge.curriedSection I M (covApply nab1 B U) x (Cw x) :=
        curry_covDeriv_succ_eq_covDeriv_curriedSection_sub_connCorrection
          (I := I) (M := M) g s (covApply nab1 B U) (Vfield := B) (Y := w) (x := x)
          ((hcurBU x).mdifferentiableAt (by simp))
          ((hB x).mdifferentiableAt (by simp)) ((hw x).mdifferentiableAt (by simp))
      _ = _ := congrArg₂ (fun a b : Tensor0SSpace s I x => a - b) hfirst hcorrection
  have hBB : tensor0SCurry (I := I) (M := M) s x (nab1.toFun U x (BB x)) (w x) =
      nab.toFun (covApply nab w V) x (BB x) - nab.toFun V x (covApply lc BB w x) :=
    curry_covApply_unitGradFieldCovariantTensor_eq_abstractHess
      (I := I) (M := M) g s S (B := BB) hBBsm hw x
  rw [tensorSecondCovDeriv_covGrad_unit_eval (I := I) (M := M) g s S hB x,
    map_sub, sub_apply]
  change tensor0SCurry (I := I) (M := M) s x
      (nab1.toFun (covApply nab1 B U) x (B x)) (w x) -
      tensor0SCurry (I := I) (M := M) s x (nab1.toFun U x (BB x)) (w x) = _
  rw [hleading, hBB]
  have hcancel (a b c d e : Tensor0SSpace s I x) :
      (a - b - (b - c)) - (d - e) = a - (2 : ℝ) • b + c - d + e := by
    simp only [two_smul]
    abel
  exact hcancel _ _ _ _ _

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem covGrad_covDeriv_leadingSlot_secondOrder_commutation
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    {B w : Π b : M, TangentSpace I b}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% B))
    (hw : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% w)) (x : M) :
    tensor0SCurry (I := I) (M := M) s x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          tensorSecondCovDeriv (I := I) g 0 (s + 1) B B
            (fun y : M => (covGrad (I := I) (M := M) g 0 s S).toSection y) x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) (w x) -
      tensor0SCurry (I := I) (M := M) s x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          Reindexing.CovariantSlot.covGradBundleEquiv (I := I) (M := M) 0 s x
            ((tensorCov (I := I) g 0 s).toFun
              (fun y : M => tensorSecondCovDeriv (I := I) g 0 s B B
                (fun z : M => S.toSection z) y) x))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) (w x) =
      nablaTensorCurvSec (I := I) g
          (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)) B B w
          (unitEvalSection (I := I) (M := M) g s S) x
        + (riemannSec (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g))
              (covApply (leviCivitaConnection (I := I) g) B B) w
              (unitEvalSection (I := I) (M := M) g s S) x
            + riemannSec (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g))
              B (covApply (leviCivitaConnection (I := I) g) B w)
              (unitEvalSection (I := I) (M := M) g s S) x
            + (2 : ℝ) • riemannSec
              (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)) B w
              (covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)) B
                (unitEvalSection (I := I) (M := M) g s S)) x)
        + secondOrderChristoffelResidual (I := I) g
            (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)) B w
            (unitEvalSection (I := I) (M := M) g s S) x := by
  classical
  rw [covGrad_covDeriv_leadingSlot_secondOrder_eq_abstract (I := I) (M := M) g s S hB hw x]
  rw [covGrad_covDeriv_innerSlot_secondOrder_eq_abstract (I := I) (M := M) g s S hB x]
  exact thirdOrder_commutation_abstract (I := I) (M := M) g
    (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)) hB hw
    (contMDiff_unitEvalSection (I := I) (M := M) g s S)

end Reductions

end Connection
end Geometry
end DifferentialGeometry

end

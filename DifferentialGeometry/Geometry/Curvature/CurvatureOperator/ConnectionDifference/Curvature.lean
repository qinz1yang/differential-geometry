module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic

@[expose] public section

attribute [local instance]
  DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivative

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open _root_.VectorField

section GeneralBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x : M, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle 1 F V I]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
theorem diff_eval (cov₀ cov₁ : CovariantDerivative I F V)
    {σ : Π x, V x} {x : M} (hσ : MDiffAt (T% σ) x) (v : TangentSpace I x) :
    CovariantDerivative.difference cov₁ cov₀ x (σ x) v
      = cov₁.toFun σ x v - cov₀.toFun σ x v := by
  have h := cov₁.isCovariantDerivativeOnUniv.difference_apply
    cov₀.isCovariantDerivativeOnUniv (x := x) (mem_univ x) (σ := σ) hσ
  have := congrArg (fun (φ : TangentSpace I x →L[ℝ] V x) => φ v) h
  simp only [sub_apply] at this
  rw [show CovariantDerivative.difference cov₁ cov₀ =
      cov₁.isCovariantDerivativeOnUniv.difference cov₀.isCovariantDerivativeOnUniv from rfl]
  exact this

def diffSec (cov₀ cov₁ : CovariantDerivative I F V)
    (X : Π b : M, TangentSpace I b) (Z : Π b : M, V b) : Π b : M, V b :=
  fun b => CovariantDerivative.difference cov₁ cov₀ b (Z b) (X b)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
theorem covApply_cov1_eq (cov₀ cov₁ : CovariantDerivative I F V)
    {X : Π b : M, TangentSpace I b} {Z : Π b : M, V b} {b : M} (hZ : MDiffAt (T% Z) b) :
    covApply cov₁ X Z b = covApply cov₀ X Z b + diffSec cov₀ cov₁ X Z b := by
  simp only [covApply, diffSec]
  rw [diff_eval cov₀ cov₁ hZ]
  abel

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
theorem diffSec_eq_sub (cov₀ cov₁ : CovariantDerivative I F V)
    {X : Π b : M, TangentSpace I b} {Z : Π b : M, V b} {b : M} (hZ : MDiffAt (T% Z) b) :
    diffSec cov₀ cov₁ X Z b = covApply cov₁ X Z b - covApply cov₀ X Z b := by
  simp only [diffSec, covApply]
  rw [diff_eval cov₀ cov₁ hZ]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
theorem diffSec_congr
    (D₀ C₀ D₁ C₁ : CovariantDerivative I F V) {x : M}
    (hDC₀ : ∀ σ : (y : M) → V y,
      MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) x → D₀ σ x = C₀ σ x)
    (hDC₁ : ∀ σ : (y : M) → V y,
      MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) x → D₁ σ x = C₁ σ x)
    (X : Π b : M, TangentSpace I b) (Z : Π b : M, V b) :
    diffSec D₀ D₁ X Z x = diffSec C₀ C₁ X Z x := by
  have hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (T% (FiberBundle.extend F (Z x))) x := FiberBundle.mdifferentiableAt_extend I F (Z x)
  have hD := diff_eval D₀ D₁ hσ (X x)
  have hC := diff_eval C₀ C₁ hσ (X x)
  simp only [FiberBundle.extend_apply_self] at hD hC
  unfold diffSec
  rw [hD, hC, hDC₀ _ hσ, hDC₁ _ hσ]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
theorem diffSec_contMDiff (cov₀ cov₁ : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov₀ ∞]
    [CovariantDerivative.ContMDiffCovariantDerivative cov₁ ∞]
    {X : Π b : M, TangentSpace I b} {Z : Π b : M, V b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, F)) ((∞ : WithTop ℕ∞) + 1) (T% Z)) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% (diffSec cov₀ cov₁ X Z)) := by
  have hZ' : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% Z) := hZ.of_le le_self_add
  have h1 : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% (covApply cov₁ X Z)) Set.univ :=
    covApply_contMDiffOn (cov := cov₁) hX hZ
  have h0 : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% (covApply cov₀ X Z)) Set.univ :=
    covApply_contMDiffOn (cov := cov₀) hX hZ
  have hsub := h1.sub_section h0
  rw [← contMDiffOn_univ]
  refine hsub.congr (fun b _hb => ?_)
  have hZb : MDiffAt (T% Z) b := (hZ' b).mdifferentiableAt (by simp)
  change (⟨b, diffSec cov₀ cov₁ X Z b⟩ : TotalSpace F V) =
      ⟨b, ((fun y => covApply cov₁ X Z y) - (fun y => covApply cov₀ X Z y)) b⟩
  rw [Pi.sub_apply, diffSec_eq_sub cov₀ cov₁ hZb]

section Smooth

variable (cov₀ cov₁ : CovariantDerivative I F V)
  [CovariantDerivative.ContMDiffCovariantDerivative cov₀ ∞]
  [CovariantDerivative.ContMDiffCovariantDerivative cov₁ ∞]
  {X Y : Π b : M, TangentSpace I b} {Z : Π b : M, V b}
  (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
  (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y))
  (hZ : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% Z))

omit [CompleteSpace E] [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
include hY hZ in
theorem covApply_cov1_outer_expand (x : M) :
    cov₁.toFun (covApply cov₁ Y Z) x (X x) =
      cov₀.toFun (covApply cov₀ Y Z) x (X x)
      + cov₀.toFun (diffSec cov₀ cov₁ Y Z) x (X x)
      + CovariantDerivative.difference cov₁ cov₀ x
          ((covApply cov₀ Y Z + diffSec cov₀ cov₁ Y Z) x) (X x) := by
  classical
  have hZ1 : ContMDiff I (I.prod 𝓘(ℝ, F)) ((∞ : WithTop ℕ∞) + 1) (T% Z) := by simpa using hZ
  have hcov0YZ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% (covApply cov₀ Y Z)) Set.univ :=
    covApply_contMDiffOn (cov := cov₀) hY hZ1
  have hcov1YZ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% (covApply cov₁ Y Z)) Set.univ :=
    covApply_contMDiffOn (cov := cov₁) hY hZ1
  have hdiffYZ : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% (diffSec cov₀ cov₁ Y Z)) :=
    diffSec_contMDiff cov₀ cov₁ hY hZ1
  have hcov0YZ_at : MDiffAt (T% (covApply cov₀ Y Z)) x :=
    (hcov0YZ.contMDiffAt (Filter.univ_mem)).mdifferentiableAt (by simp)
  have hcov1YZ_at : MDiffAt (T% (covApply cov₁ Y Z)) x :=
    (hcov1YZ.contMDiffAt (Filter.univ_mem)).mdifferentiableAt (by simp)
  have hdiffYZ_at : MDiffAt (T% (diffSec cov₀ cov₁ Y Z)) x :=
    (hdiffYZ x).mdifferentiableAt (by simp)
  have hsum_at : MDiffAt (T% (covApply cov₀ Y Z + diffSec cov₀ cov₁ Y Z)) x :=
    mdifferentiableAt_add_section hcov0YZ_at hdiffYZ_at
  have hZ_nhd : ∀ᶠ b in 𝓝 x, MDiffAt (T% Z) b :=
    Filter.Eventually.of_forall (hZ.mdifferentiable (by simp))
  have hev : ∀ᶠ b in 𝓝 x,
      covApply cov₁ Y Z b = (covApply cov₀ Y Z + diffSec cov₀ cov₁ Y Z) b := by
    filter_upwards [hZ_nhd] with b hZb
    rw [Pi.add_apply]
    exact covApply_cov1_eq cov₀ cov₁ hZb
  have hswap : cov₁.toFun (covApply cov₁ Y Z) x =
      cov₁.toFun (covApply cov₀ Y Z + diffSec cov₀ cov₁ Y Z) x :=
    cov₁.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hcov1YZ_at hsum_at
      (Filter.univ_mem) hev
  rw [hswap]
  have hexp : cov₁.toFun (covApply cov₀ Y Z + diffSec cov₀ cov₁ Y Z) x (X x) =
      cov₀.toFun (covApply cov₀ Y Z + diffSec cov₀ cov₁ Y Z) x (X x)
      + CovariantDerivative.difference cov₁ cov₀ x
          ((covApply cov₀ Y Z + diffSec cov₀ cov₁ Y Z) x) (X x) := by
    rw [diff_eval cov₀ cov₁ hsum_at]
    abel
  rw [hexp]
  have hadd0 : cov₀.toFun (covApply cov₀ Y Z + diffSec cov₀ cov₁ Y Z) x =
      cov₀.toFun (covApply cov₀ Y Z) x + cov₀.toFun (diffSec cov₀ cov₁ Y Z) x :=
    cov₀.isCovariantDerivativeOnUniv.add hcov0YZ_at hdiffYZ_at
  rw [hadd0]
  simp only [add_apply]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [CovariantDerivative.ContMDiffCovariantDerivative cov₀ ∞]
  [CovariantDerivative.ContMDiffCovariantDerivative cov₁ ∞] hX hY hZ in
theorem covApply_cov1_bracket_expand {x : M} (hZx : MDiffAt (T% Z) x) (w : TangentSpace I x) :
    cov₁.toFun Z x w = cov₀.toFun Z x w
      + CovariantDerivative.difference cov₁ cov₀ x (Z x) w := by
  rw [diff_eval cov₀ cov₁ hZx]
  abel

omit [CompleteSpace E] [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
include hX hY hZ in
theorem riemannSec_difference_expansion (x : M) :
    riemannSec cov₁ X Y Z x =
      riemannSec cov₀ X Y Z x
      + (cov₀.toFun (diffSec cov₀ cov₁ Y Z) x (X x)
          - cov₀.toFun (diffSec cov₀ cov₁ X Z) x (Y x)
          - CovariantDerivative.difference cov₁ cov₀ x (Z x)
              (VectorField.mlieBracket I X Y x))
      + (CovariantDerivative.difference cov₁ cov₀ x (covApply cov₀ Y Z x) (X x)
          - CovariantDerivative.difference cov₁ cov₀ x (covApply cov₀ X Z x) (Y x))
      + (CovariantDerivative.difference cov₁ cov₀ x (diffSec cov₀ cov₁ Y Z x) (X x)
          - CovariantDerivative.difference cov₁ cov₀ x (diffSec cov₀ cov₁ X Z x) (Y x)) := by
  classical
  have hZx : MDiffAt (T% Z) x := (hZ x).mdifferentiableAt (by simp)
  rw [riemannSec_def cov₁ X Y Z x]
  rw [covApply_cov1_outer_expand (X := X) (Y := Y) cov₀ cov₁ hY hZ x]
  rw [covApply_cov1_outer_expand (X := Y) (Y := X) cov₀ cov₁ hX hZ x]
  rw [covApply_cov1_bracket_expand cov₀ cov₁ hZx (VectorField.mlieBracket I X Y x)]
  rw [riemannSec_def cov₀ X Y Z x]
  have hsplitX : CovariantDerivative.difference cov₁ cov₀ x
        ((covApply cov₀ Y Z + diffSec cov₀ cov₁ Y Z) x) (X x) =
      CovariantDerivative.difference cov₁ cov₀ x (covApply cov₀ Y Z x) (X x)
      + CovariantDerivative.difference cov₁ cov₀ x (diffSec cov₀ cov₁ Y Z x) (X x) := by
    rw [Pi.add_apply, map_add, add_apply]
  have hsplitY : CovariantDerivative.difference cov₁ cov₀ x
        ((covApply cov₀ X Z + diffSec cov₀ cov₁ X Z) x) (Y x) =
      CovariantDerivative.difference cov₁ cov₀ x (covApply cov₀ X Z x) (Y x)
      + CovariantDerivative.difference cov₁ cov₀ x (diffSec cov₀ cov₁ X Z x) (Y x) := by
    rw [Pi.add_apply, map_add, add_apply]
  rw [hsplitX, hsplitY]
  abel

end Smooth

end GeneralBundle

section Tangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

variable (cov₀ cov₁ : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov₀ ∞]
  [CovariantDerivative.ContMDiffCovariantDerivative cov₁ ∞]

def covDerivDiff (X Y Z : Π b : M, TangentSpace I b) (x : M) : TangentSpace I x :=
  cov₀.toFun (diffSec cov₀ cov₁ Y Z) x (X x)
    - CovariantDerivative.difference cov₁ cov₀ x (Z x) (covApply cov₀ X Y x)
    - CovariantDerivative.difference cov₁ cov₀ x (covApply cov₀ X Z x) (Y x)

omit [CompleteSpace E] [BoundarylessManifold I M] in
theorem covDerivDiff_congr
    (D₀ C₀ D₁ C₁ : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative D₀ ∞]
    [CovariantDerivative.ContMDiffCovariantDerivative D₁ ∞]
    (hDC₀ : ∀ (σ : (y : M) → TangentSpace I y) (y : M),
      MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% σ) y → D₀ σ y = C₀ σ y)
    (hDC₁ : ∀ (σ : (y : M) → TangentSpace I y) (y : M),
      MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% σ) y → D₁ σ y = C₁ σ y)
    (X Y Z : Π b : M, TangentSpace I b)
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Z)) (x : M) :
    covDerivDiff D₀ D₁ X Y Z x = covDerivDiff C₀ C₁ X Y Z x := by
  have hdiff : diffSec D₀ D₁ Y Z = diffSec C₀ C₁ Y Z := by
    funext y
    exact diffSec_congr D₀ C₀ D₁ C₁ (fun σ hσ => hDC₀ σ y hσ)
      (fun σ hσ => hDC₁ σ y hσ) Y Z
  have hdiff_at : MDiffAt (T% (diffSec D₀ D₁ Y Z)) x := by
    exact ((diffSec_contMDiff D₀ D₁ hY (by simpa using hZ)) x).mdifferentiableAt
      (by simp)
  have hXY := covApply_congr D₀ C₀ (fun σ hσ => hDC₀ σ x hσ) X
    ((hY x).mdifferentiableAt (by simp))
  have hXZ := covApply_congr D₀ C₀ (fun σ hσ => hDC₀ σ x hσ) X
    ((hZ x).mdifferentiableAt (by simp))
  have hA : CovariantDerivative.difference D₁ D₀ x =
      CovariantDerivative.difference C₁ C₀ x := by
    ext u v
    simpa only [diffSec, FiberBundle.extend_apply_self] using
      diffSec_congr D₀ C₀ D₁ C₁ (fun σ hσ => hDC₀ σ x hσ)
        (fun σ hσ => hDC₁ σ x hσ) (FiberBundle.extend E v) (FiberBundle.extend E u)
  unfold covDerivDiff
  rw [hDC₀ _ x hdiff_at, hdiff, hA, hXY, hXZ]

variable {X Y Z : Π b : M, TangentSpace I b}
  (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
  (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y))
  (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Z))

omit [BoundarylessManifold I M] in
include hX hY hZ in
theorem riemannSec_difference (htor : cov₀.torsion = 0) (x : M) :
    riemannSec cov₁ X Y Z x =
      riemannSec cov₀ X Y Z x
      + (covDerivDiff cov₀ cov₁ X Y Z x - covDerivDiff cov₀ cov₁ Y X Z x)
      + (CovariantDerivative.difference cov₁ cov₀ x (diffSec cov₀ cov₁ Y Z x) (X x)
          - CovariantDerivative.difference cov₁ cov₀ x (diffSec cov₀ cov₁ X Z x) (Y x)) := by
  classical
  have hXx : MDiffAt (T% X) x := (hX x).mdifferentiableAt (by simp)
  have hYx : MDiffAt (T% Y) x := (hY x).mdifferentiableAt (by simp)
  rw [riemannSec_difference_expansion cov₀ cov₁ hX hY hZ x]
  unfold covDerivDiff
  have htf : covApply cov₀ X Y x - covApply cov₀ Y X x = VectorField.mlieBracket I X Y x :=
    covApply_sub_eq_mlieBracket cov₀ htor hXx hYx
  have hbr : CovariantDerivative.difference cov₁ cov₀ x (Z x)
        (VectorField.mlieBracket I X Y x) =
      CovariantDerivative.difference cov₁ cov₀ x (Z x) (covApply cov₀ X Y x)
        - CovariantDerivative.difference cov₁ cov₀ x (Z x) (covApply cov₀ Y X x) := by
    rw [← htf, map_sub]
  rw [hbr]
  abel

end Tangent

section Ricci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

open DifferentialGeometry.Integral.Measure

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ricciTensor_sub_eq_basisSum (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    ricciTensor (I := I) g₁ x v w - ricciTensor (I := I) g₀ x v w =
      ∑ i : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
            (riemannSec (leviCivitaConnection (I := I) g₁)
                (smoothExtensionTangent (I := I) x
                  (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
                (smoothExtensionTangent (I := I) x v)
                (smoothExtensionTangent (I := I) x w) x) i
          - (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
            (riemannSec (leviCivitaConnection (I := I) g₀)
                (smoothExtensionTangent (I := I) x
                  (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
                (smoothExtensionTangent (I := I) x v)
                (smoothExtensionTangent (I := I) x w) x) i) := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set b := DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x with hb
  set V := smoothExtensionTangent (I := I) x v with hV
  set W := smoothExtensionTangent (I := I) x w with hW
  have hV_sm : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% V) := smoothExtensionTangent_contMDiff x v
  have hW_sm : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% W) := smoothExtensionTangent_contMDiff x w
  have hVx : V x = v := smoothExtensionTangent_eq x v
  have hWx : W x = w := smoothExtensionTangent_eq x w
  rw [ricciTensor_apply_basisSum (I := I) g₁ x v w,
      ricciTensor_apply_basisSum (I := I) g₀ x v w,
      ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  set B := smoothExtensionTangent (I := I) x (b i) with hB
  have hB_sm : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% B) := smoothExtensionTangent_contMDiff x (b i)
  have hBx : B x = b i := smoothExtensionTangent_eq x (b i)
  have h1 : riemannOp (leviCivitaConnection (I := I) g₁) x (b i) v w =
      riemannSec (leviCivitaConnection (I := I) g₁) B V W x := by
    rw [show (b i : TangentSpace I x) = B x from hBx.symm, show v = V x from hVx.symm,
        show w = W x from hWx.symm,
        riemannOp_apply_smooth (cov := leviCivitaConnection (I := I) g₁) hB_sm hV_sm hW_sm]
  have h0 : riemannOp (leviCivitaConnection (I := I) g₀) x (b i) v w =
      riemannSec (leviCivitaConnection (I := I) g₀) B V W x := by
    rw [show (b i : TangentSpace I x) = B x from hBx.symm, show v = V x from hVx.symm,
        show w = W x from hWx.symm,
        riemannOp_apply_smooth (cov := leviCivitaConnection (I := I) g₀) hB_sm hV_sm hW_sm]
  rw [h1, h0]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ricciTensor_sub_eq_basisSum_difference (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    ricciTensor (I := I) g₁ x v w - ricciTensor (I := I) g₀ x v w =
      ∑ i : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
          ((covDerivDiff (leviCivitaConnection (I := I) g₀) (leviCivitaConnection (I := I) g₁)
                (smoothExtensionTangent (I := I) x
                  (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
                (smoothExtensionTangent (I := I) x v)
                (smoothExtensionTangent (I := I) x w) x
              - covDerivDiff (leviCivitaConnection (I := I) g₀) (leviCivitaConnection (I := I) g₁)
                (smoothExtensionTangent (I := I) x v)
                (smoothExtensionTangent (I := I) x
                  (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
                (smoothExtensionTangent (I := I) x w) x)
            + (CovariantDerivative.difference (leviCivitaConnection (I := I) g₁) (leviCivitaConnection (I := I) g₀) x
                  (diffSec (leviCivitaConnection (I := I) g₀) (leviCivitaConnection (I := I) g₁)
                    (smoothExtensionTangent (I := I) x v)
                    (smoothExtensionTangent (I := I) x w) x)
                  (smoothExtensionTangent (I := I) x
                    (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) x)
                - CovariantDerivative.difference (leviCivitaConnection (I := I) g₁)
                    (leviCivitaConnection (I := I) g₀) x
                  (diffSec (leviCivitaConnection (I := I) g₀) (leviCivitaConnection (I := I) g₁)
                    (smoothExtensionTangent (I := I) x
                      (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
                    (smoothExtensionTangent (I := I) x w) x)
                  (smoothExtensionTangent (I := I) x v x))) i := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [ricciTensor_sub_eq_basisSum (I := I) g₀ g₁ x v w]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  set B := smoothExtensionTangent (I := I) x
    (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) with hB
  set V := smoothExtensionTangent (I := I) x v with hV
  set W := smoothExtensionTangent (I := I) x w with hW
  have hB_sm : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% B) :=
    smoothExtensionTangent_contMDiff x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)
  have hV_sm : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% V) := smoothExtensionTangent_contMDiff x v
  have hW_sm : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% W) := smoothExtensionTangent_contMDiff x w
  have htor : (leviCivitaConnection (I := I) g₀).torsion = 0 := leviCivitaConnection_torsion_eq_zero (I := I) g₀
  have hdiff := riemannSec_difference (leviCivitaConnection (I := I) g₀) (leviCivitaConnection (I := I) g₁)
    hB_sm hV_sm hW_sm htor x
  have hdiff_sub :
      riemannSec (leviCivitaConnection (I := I) g₁) B V W x
        - riemannSec (leviCivitaConnection (I := I) g₀) B V W x =
      (covDerivDiff (leviCivitaConnection (I := I) g₀) (leviCivitaConnection (I := I) g₁) B V W x
          - covDerivDiff (leviCivitaConnection (I := I) g₀) (leviCivitaConnection (I := I) g₁) V B W x)
        + (CovariantDerivative.difference (leviCivitaConnection (I := I) g₁) (leviCivitaConnection (I := I) g₀) x
              (diffSec (leviCivitaConnection (I := I) g₀) (leviCivitaConnection (I := I) g₁) V W x) (B x)
            - CovariantDerivative.difference (leviCivitaConnection (I := I) g₁) (leviCivitaConnection (I := I) g₀) x
              (diffSec (leviCivitaConnection (I := I) g₀) (leviCivitaConnection (I := I) g₁) B W x) (V x)) := by
    rw [hdiff]; abel
  have hreprsub :
      (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
          (riemannSec (leviCivitaConnection (I := I) g₁) B V W x) i
        - (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
          (riemannSec (leviCivitaConnection (I := I) g₀) B V W x) i =
      (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
        (riemannSec (leviCivitaConnection (I := I) g₁) B V W x
          - riemannSec (leviCivitaConnection (I := I) g₀) B V W x) i := by
    have hms : (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
        (riemannSec (leviCivitaConnection (I := I) g₁) B V W x
          - riemannSec (leviCivitaConnection (I := I) g₀) B V W x) =
        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
            (riemannSec (leviCivitaConnection (I := I) g₁) B V W x)
          - (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
            (riemannSec (leviCivitaConnection (I := I) g₀) B V W x) :=
      map_sub (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr _ _
    rw [hms, Finsupp.sub_apply]
  rw [hreprsub, hdiff_sub]

end Ricci

end Curvature
end Geometry
end DifferentialGeometry

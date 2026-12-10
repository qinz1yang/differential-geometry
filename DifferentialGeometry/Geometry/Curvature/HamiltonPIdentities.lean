module

public import DifferentialGeometry.Geometry.Curvature.PIdentities
public import DifferentialGeometry.Geometry.Curvature.RicciPullbackDerivative
public import DifferentialGeometry.Geometry.Curvature.QuadraticContraction
public import DifferentialGeometry.Geometry.Connection.Laplacian.HeatCommutator

public section

noncomputable section

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators

variable {Idx : Type*} [Fintype Idx]

theorem hamilton_divP_nablaP_reaction_regroup
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric divP : Idx -> Idx -> Real)
    (nablaP : Idx -> Idx -> Idx -> Idx -> Real)
    (hRm : Rm04Symm R)
    (hTrace : forall a d, (∑ e : Idx, R e a d e) = Ric a d)
    (hDivP : forall a b, (∑ c : Idx, nablaP c c a b) = divP a b)
    (a b : Idx) :
    2 * ((∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
        R c d e a * nablaP c d e b) +
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
        R c d e b * nablaP c d a e) +
      ∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
        R a d e b * nablaP c c d e) +
      (∑ c : Idx,
        curvatureSlotActionContraction R
          (fun e (slots : Fin 3 -> Idx) =>
            nablaP e (slots 0) (slots 1) (slots 2)) c
          (fun q : Fin 3 => if q = 0 then c else if q = 1 then a else b)) =
      2 * ∑ c : Idx, ∑ d : Idx, R a c d b * divP c d +
      2 * ∑ c : Idx, ∑ d : Idx, Ric c d * nablaP c d a b := by
  classical
  have hCancelA :
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
          R c d e a * nablaP c d e b) +
        (∑ c : Idx, ∑ e : Idx, ∑ d : Idx,
          R c e d a * nablaP e c d b) = 0 := by
    have hswap :
        (∑ c : Idx, ∑ e : Idx, ∑ d : Idx,
            R c e d a * nablaP e c d b) =
          -(∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
            R c d e a * nablaP c d e b) := by
      calc
        (∑ c : Idx, ∑ e : Idx, ∑ d : Idx,
            R c e d a * nablaP e c d b) =
          ∑ e : Idx, ∑ c : Idx, ∑ d : Idx,
            R c e d a * nablaP e c d b := Finset.sum_comm
        _ = ∑ e : Idx, ∑ c : Idx, ∑ d : Idx,
            -(R e c d a * nablaP e c d b) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          refine Finset.sum_congr rfl fun c _ => ?_
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [hRm.antisymm12 e c d a]
          ring_nf
        _ = -(∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
            R c d e a * nablaP c d e b) := by
          simp only [Finset.sum_neg_distrib]
    rw [hswap]
    ring_nf
  have hCancelB :
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
          R c d e b * nablaP c d a e) +
        (∑ c : Idx, ∑ e : Idx, ∑ d : Idx,
          R c e d b * nablaP e c a d) = 0 := by
    have hswap :
        (∑ c : Idx, ∑ e : Idx, ∑ d : Idx,
            R c e d b * nablaP e c a d) =
          -(∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
            R c d e b * nablaP c d a e) := by
      calc
        (∑ c : Idx, ∑ e : Idx, ∑ d : Idx,
            R c e d b * nablaP e c a d) =
          ∑ e : Idx, ∑ c : Idx, ∑ d : Idx,
            R c e d b * nablaP e c a d := Finset.sum_comm
        _ = ∑ e : Idx, ∑ c : Idx, ∑ d : Idx,
            -(R e c d b * nablaP e c a d) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          refine Finset.sum_congr rfl fun c _ => ?_
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [hRm.antisymm12 e c d b]
          ring_nf
        _ = -(∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
            R c d e b * nablaP c d a e) := by
          simp only [Finset.sum_neg_distrib]
    rw [hswap]
    ring_nf
  have hTraceTerm :
      (∑ c : Idx, ∑ e : Idx, ∑ d : Idx,
          R c e d c * nablaP e d a b) =
        ∑ c : Idx, ∑ d : Idx, Ric c d * nablaP c d a b := by
    calc
      (∑ c : Idx, ∑ e : Idx, ∑ d : Idx,
          R c e d c * nablaP e d a b) =
        ∑ e : Idx, ∑ d : Idx,
          (∑ c : Idx, R c e d c) * nablaP e d a b := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_mul]
      _ = _ := by
        refine Finset.sum_congr rfl fun e _ => ?_
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hTrace e d]
  have hDivTerm :
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
          R a d e b * nablaP c c d e) =
        ∑ c : Idx, ∑ d : Idx, R a c d b * divP c d := by
    calc
      (∑ c : Idx, ∑ d : Idx, ∑ e : Idx,
          R a d e b * nablaP c c d e) =
        ∑ d : Idx, ∑ e : Idx,
          R a d e b * (∑ c : Idx, nablaP c c d e) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.mul_sum]
      _ = _ := by
        refine Finset.sum_congr rfl fun d _ => ?_
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hDivP d e]
  have hSlots :
      (∑ c : Idx,
          curvatureSlotActionContraction R
            (fun e (slots : Fin 3 -> Idx) =>
              nablaP e (slots 0) (slots 1) (slots 2)) c
            (fun q : Fin 3 => if q = 0 then c else if q = 1 then a else b)) =
        2 * ((∑ c : Idx, ∑ e : Idx, ∑ d : Idx,
            R c e d c * nablaP e d a b) +
          (∑ c : Idx, ∑ e : Idx, ∑ d : Idx,
            R c e d a * nablaP e c d b) +
          ∑ c : Idx, ∑ e : Idx, ∑ d : Idx,
            R c e d b * nablaP e c a d) := by
    simp only [curvatureSlotActionContraction, Fin.sum_univ_three,
      Function.update_apply]
    simp
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hSlots, hDivTerm, hTraceTerm]
  linear_combination (norm := ring_nf) 2 * hCancelA + 2 * hCancelB


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M]

theorem hamiltonPAt_tensor0SPullbackCLE_eq_multilinear
    (g : SmoothRiemannianMetric I M)
    (φ : ∀ x : M, TangentSpace I x ≃L[Real] TangentSpace I x)
    (hφ : ContMDiff I (I.prod 𝓘(Real, E →L[Real] E)) 1
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ :
        TotalSpace (E →L[Real] E)
          (fun x => TangentSpace I x →L[Real] TangentSpace I x))))
    (x : M) (X Y Z : TangentSpace I x) :
    let D := CovariantDerivative.pullbackFiberwiseLinearEquiv
      (fun y => (φ y).toLinearEquiv) hφ.clm_bundle_map (metricCov g)
    let fixedRic := fun y => tensor0SPullbackCLE 2 (φ y).toLinearEquiv (metricRicci g y)
    tensor0SPullbackCLE 3 (φ x).toLinearEquiv (hamiltonPAt g x) (vec3 X Y Z) =
      D.multilinear 2 fixedRic x (φ x X) (vec2 Y Z) -
        D.multilinear 2 fixedRic x (φ x Y) (vec2 X Z) := by
  dsimp only
  rw [multilinear_pullback_metricRicci_eq_metricNablaRic g φ hφ,
    multilinear_pullback_metricRicci_eq_metricNablaRic g φ hφ]
  change tensor0SPullbackCLE 3 (φ x).toLinearEquiv
      (hamiltonP (metricNablaRic g x)) (vec3 X Y Z) = _
  simp only [tensor0SPullbackCLE_apply, tensor0SPullbackCLM_apply]
  rw [show (fun i => (φ x).toLinearEquiv (vec3 X Y Z i)) =
      vec3 (φ x X) (φ x Y) (φ x Z) by
        funext i
        fin_cases i <;> rfl]
  rw [hamiltonP_apply]
  congr 1 <;> apply congrArg (metricNablaRic g x) <;>
    funext i <;> fin_cases i <;> rfl

theorem hamiltonPAt_tensor0SPullbackCLE_skew
    (g : SmoothRiemannianMetric I M) {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y)
    (X Y Z : TangentSpace I x) :
    tensor0SPullbackCLE 3 e (hamiltonPAt g y) (vec3 X Y Z) =
      -tensor0SPullbackCLE 3 e (hamiltonPAt g y) (vec3 Y X Z) := by
  change tensor0SPullbackCLE 3 e (hamiltonP (metricNablaRic g y)) (vec3 X Y Z) = _
  simp only [tensor0SPullbackCLE_apply, tensor0SPullbackCLM_apply]
  rw [show (fun i => e (vec3 X Y Z i)) = vec3 (e X) (e Y) (e Z) by
        funext i
        fin_cases i <;> rfl,
    show (fun i => e (vec3 Y X Z i)) = vec3 (e Y) (e X) (e Z) by
        funext i
        fin_cases i <;> rfl]
  exact hamiltonP_skew _ (e X) (e Y) (e Z)

theorem hamiltonPAt_tensor0SPullbackCLE_cyclic
    (g : SmoothRiemannianMetric I M) {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y)
    (X Y Z : TangentSpace I x) :
    tensor0SPullbackCLE 3 e (hamiltonPAt g y) (vec3 X Y Z) +
        tensor0SPullbackCLE 3 e (hamiltonPAt g y) (vec3 Y Z X) +
      tensor0SPullbackCLE 3 e (hamiltonPAt g y) (vec3 Z X Y) = 0 := by
  have he (A B C : TangentSpace I x) :
      (fun i => e (vec3 A B C i)) = vec3 (e A) (e B) (e C) := by
    funext i
    fin_cases i <;> rfl
  simp only [tensor0SPullbackCLE_apply, tensor0SPullbackCLM_apply, he]
  exact hamiltonPAt_cyclic g y (e X) (e Y) (e Z)

theorem hamiltonPAt_tensor0SPullbackCLE_traces
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (gSource gTarget : SmoothRiemannianMetric I M) {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y)
    (hiso : ∀ u v, gTarget.inner y (e u) (e v) = gSource.inner x u v)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx → Idx → Real)
    (hinv : MetricInverseInBasis (I := I) gSource x basis gInv)
    (X : TangentSpace I x) :
    let fixedP := tensor0SPullbackCLE 3 e (hamiltonPAt gTarget y)
    (∑ i : Idx, ∑ j : Idx, gInv i j * fixedP (vec3 (basis i) X (basis j))) =
        -(1 / 2 : Real) *
          differential1FormFun (I := I) (fun z => metricScalarAt gTarget z) y
            (fun _ : Fin 1 => e X) ∧
      (∑ i : Idx, ∑ j : Idx, gInv i j * fixedP (vec3 X (basis i) (basis j))) =
        (1 / 2 : Real) *
          differential1FormFun (I := I) (fun z => metricScalarAt gTarget z) y
            (fun _ : Fin 1 => e X) := by
  have hinv' : MetricInverseInBasis (I := I) gTarget y (basis.map e) gInv := by
    intro i j
    simpa only [Module.Basis.map_apply, hiso] using hinv i j
  have he (A B C : TangentSpace I x) :
      (fun i => e (vec3 A B C i)) = vec3 (e A) (e B) (e C) := by
    funext i
    fin_cases i <;> rfl
  constructor
  · simpa only [tensor0SPullbackCLE_apply, tensor0SPullbackCLM_apply, he,
      Module.Basis.map_apply] using
      hamiltonPAt_first_trace gTarget (basis.map e) gInv hinv' (e X)
  · simpa only [tensor0SPullbackCLE_apply, tensor0SPullbackCLM_apply, he,
      Module.Basis.map_apply] using
      hamiltonPAt_second_trace gTarget (basis.map e) gInv hinv' (e X)

theorem multilinear_pullback_metricRm04_divergence_eq_hamiltonPAt
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (gSource gTarget : SmoothRiemannianMetric I M)
    (φ : ∀ x : M, TangentSpace I x ≃L[Real] TangentSpace I x)
    (hφ : ContMDiff I (I.prod 𝓘(Real, E →L[Real] E)) 1
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ :
        TotalSpace (E →L[Real] E)
          (fun x => TangentSpace I x →L[Real] TangentSpace I x))))
    (x : M)
    (hiso : ∀ u v, gTarget.inner x (φ x u) (φ x v) = gSource.inner x u v)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx → Idx → Real)
    (hinv : MetricInverseInBasis (I := I) gSource x basis gInv)
    (A B Z : TangentSpace I x) :
    let D := CovariantDerivative.pullbackFiberwiseLinearEquiv
      (fun y => (φ y).toLinearEquiv) hφ.clm_bundle_map (metricCov gTarget)
    let fixedRm := fun y => tensor0SPullbackCLE 4 (φ y).toLinearEquiv (metricRm04 gTarget y)
    (∑ i : Idx, ∑ j : Idx,
      gInv i j * D.multilinear 4 fixedRm x (φ x (basis i)) (vec4 (basis j) Z A B)) =
      tensor0SPullbackCLE 3 (φ x).toLinearEquiv
        (hamiltonPAt gTarget x) (vec3 B A Z) := by
  have hinv' : MetricInverseInBasis (I := I) gTarget x
      (basis.map (φ x).toLinearEquiv) gInv := by
    intro i j
    change (∑ k, gInv i k * gTarget.inner x (φ x (basis k)) (φ x (basis j)) = _) ∧
      (∑ k, gTarget.inner x (φ x (basis i)) (φ x (basis k)) * gInv k j = _)
    simpa only [hiso] using hinv i j
  have he (A B C : TangentSpace I x) :
      (fun i => (φ x).toLinearEquiv (vec3 A B C i)) =
        vec3 (φ x A) (φ x B) (φ x C) := by
    funext i
    fin_cases i <;> rfl
  have hv (A B C D F : TangentSpace I x) :
      (fun i : Fin 5 => (φ x).toLinearEquiv ((Fin.cons A (vec4 (I := I) B C D F) : Fin 5 → TangentSpace I x) i)) =
        vec5 (φ x A) (φ x B) (φ x C) (φ x D) (φ x F) := by
    funext i
    fin_cases i <;> rfl
  dsimp only
  simp_rw [TensorNabla.multilinear_pullback_eq_totalNabla0SFun φ hφ]
  simp only [tensor0SPullbackCLE_apply, tensor0SPullbackCLM_apply, he, hv]
  exact metric_curvature_divergence_eq_hamiltonPAt gTarget
    (basis.map (φ x).toLinearEquiv) gInv hinv' (φ x A) (φ x B) (φ x Z)

variable [CompleteSpace E]

theorem hamiltonP_coordinates_skew
    (g : SmoothRiemannianMetric I M) (x : M)
    {A : Type*}
    (basis : Module.Basis A Real (TangentSpace I x)) :
    forall a b c,
      hamiltonPAt (I := I) g x ![basis a, basis b, basis c] =
        -hamiltonPAt (I := I) g x ![basis b, basis a, basis c] := by
  intro a b c
  have habc : ![basis a, basis b, basis c] =
      vec3 (I := I) (basis a) (basis b) (basis c) := by
    funext i
    fin_cases i <;> rfl
  have hbac : ![basis b, basis a, basis c] =
      vec3 (I := I) (basis b) (basis a) (basis c) := by
    funext i
    fin_cases i <;> rfl
  rw [habc, hbac]
  exact hamiltonPAt_skew (I := I) g x (basis a) (basis b) (basis c)
end Curvature
end Geometry
end DifferentialGeometry

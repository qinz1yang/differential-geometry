module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Koszul.Difference
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Regularity.TotalNabla0S
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.ConnectionDifference.RicciPalatini

public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Connection

open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
theorem connectionDifference_koszul_nabla
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
    (g₁ g₂ : SmoothRiemannianMetric I M)
    (X Y Z : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    {x : M} :
    g₁.inner x
        ((CovariantDerivative.difference (leviCivitaConnection (I := I) g₁) (leviCivitaConnection (I := I) g₂) x)
          (Y x) (X x)) (Z x) =
      (1 / 2) * TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
          (leviCivitaConnection (I := I) g₂) X (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) x
          (fun q : Fin 2 => if q = 0 then Y x else Z x) +
        (1 / 2) * TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
          (leviCivitaConnection (I := I) g₂) Y (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) x
          (fun q : Fin 2 => if q = 0 then X x else Z x) -
        (1 / 2) * TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
          (leviCivitaConnection (I := I) g₂) Z (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) x
          (fun q : Fin 2 => if q = 0 then X x else Y x) := by
  let _ : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let _ : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by change IsManifold I ∞ M; infer_instance
  have hmc : IsMetricCompatible (I := I) (leviCivitaConnection (I := I) g₁) g₁ := by
    exact leviCivitaConnection_isMetricCompatible (I := I) g₁
  have htf : IsTorsionFreeAt (I := I) (leviCivitaConnection (I := I) g₁) x :=
    (leviCivitaConnection_isTorsionFree (I := I) g₁) x
  have htf' : IsTorsionFreeAt (I := I) (leviCivitaConnection (I := I) g₂) x :=
    (leviCivitaConnection_isTorsionFree (I := I) g₂) x
  exact LeviCivita.Koszul.koszul_difference (I := I)
    (leviCivitaConnection (I := I) g₁) (leviCivitaConnection (I := I) g₂) g₁ hmc htf htf' X Y Z

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
theorem metricField_totalRegularized
    (g₁ g₂ : SmoothRiemannianMetric I M) :
    TensorNabla.Iterated.TotalNabla0SRegular (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
      (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) :=
  TensorNabla.Regularity.totalNabla0S_regularity (I := I) 2 (leviCivitaConnection (I := I) g₂)
    (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) g₂)
    (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
  [SigmaCompactSpace M] in
theorem nablaMetric_combo_extDeriv
    (g₁ g₂ : SmoothRiemannianMetric I M)
    (V : Fin 3 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (W : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (x : M) :
    mvfderiv (I := I)
        (fun p : M => TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
          (leviCivitaConnection (I := I) g₂) (V 0) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) p
          (fun q : Fin 2 => V q.succ p)) x (W x) =
      TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
          (leviCivitaConnection (I := I) g₂) W
          (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
            (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
            (metricField_totalRegularized (I := I) g₁ g₂)) x
          (fun a : Fin 3 => V a x) +
        ∑ a : Fin 3,
          (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
            (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
            (metricField_totalRegularized (I := I) g₁ g₂)) x
            (Function.update (fun b : Fin 3 => V b x) a
              (((leviCivitaConnection (I := I) g₂) (fun p : M => V a p) x) (W x))) := by
  classical
  set α := TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
    (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
    (metricField_totalRegularized (I := I) g₁ g₂) with hαdef
  have hbridge : (fun p : M => α p (fun a : Fin 3 => V a p)) =
      (fun p : M => TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
        (leviCivitaConnection (I := I) g₂) (V 0) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) p
        (fun q : Fin 2 => V q.succ p)) := by
    funext p
    rw [hαdef, TensorNabla.Iterated.totalNabla0S_apply,
      show (fun a : Fin 3 => V a p) =
          Fin.cons ((V 0) p) (fun q : Fin 2 => (V q.succ) p) from
        (Fin.cons_self_tail (fun a : Fin 3 => V a p)).symm,
      TensorNabla.Iterated.totalNabla0SFun_apply_section]
  rw [TensorNabla.Regularity.nabla0SFun_eval_smooth_slots (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
    (leviCivitaConnection (I := I) g₂) W V α x, hbridge]
  abel

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M]
  [T2Space M] in
theorem metric_leibniz_extDeriv
    (g₁ g₂ : SmoothRiemannianMetric I M)
    (V : Fin 2 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (W : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (x : M) :
    mvfderiv (I := I)
        (fun p : M => MetricCompatibility.Tensor.metricTensorField (I := I) g₁ p
          (fun c : Fin 2 => V c p)) x (W x) =
      TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
          (leviCivitaConnection (I := I) g₂) W (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) x
          (fun c : Fin 2 => V c x) +
        ∑ c : Fin 2,
          MetricCompatibility.Tensor.metricTensorField (I := I) g₁ x
            (Function.update (fun d : Fin 2 => V d x) c
              (((leviCivitaConnection (I := I) g₂) (fun p : M => V c p) x) (W x))) := by
  rw [TensorNabla.Regularity.nabla0SFun_eval_smooth_slots (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
    (leviCivitaConnection (I := I) g₂) W V (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) x]
  abel

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem koszul_field
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
    (g₁ g₂ : SmoothRiemannianMetric I M)
    (P Q R : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (x : M) :
    g₁.inner x
        ((CovariantDerivative.difference (leviCivitaConnection (I := I) g₁) (leviCivitaConnection (I := I) g₂) x)
          (P x) (Q x)) (R x) =
      (1 / 2) * TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
          (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
          (metricField_totalRegularized (I := I) g₁ g₂) x ![Q x, P x, R x] +
        (1 / 2) * TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
          (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
          (metricField_totalRegularized (I := I) g₁ g₂) x ![P x, Q x, R x] -
        (1 / 2) * TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
          (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
          (metricField_totalRegularized (I := I) g₁ g₂) x ![R x, Q x, P x] := by
  have hslot : ∀ a b : TangentSpace I x,
      (fun q : Fin 2 => if q = 0 then a else b) = ![a, b] := by
    intro a b; funext q; fin_cases q <;> simp
  have hbr : ∀ (S : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
      (a b : TangentSpace I x),
      TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
          (leviCivitaConnection (I := I) g₂) S (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) x
          (fun q : Fin 2 => if q = 0 then a else b) =
        TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
          (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
          (metricField_totalRegularized (I := I) g₁ g₂) x ![S x, a, b] := by
    intro S a b
    rw [hslot a b, TensorNabla.Iterated.totalNabla0S_apply]
    exact (TensorNabla.Iterated.totalNabla0SFun_apply_section (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      2 (leviCivitaConnection (I := I) g₂) S (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) x ![a, b]).symm
  rw [connectionDifference_koszul_nabla (I := I) g₁ g₂ Q P R,
    hbr Q (P x) (R x), hbr P (Q x) (R x), hbr R (Q x) (P x)]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
theorem connectionDifference_koszul_deriv
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
    (g₁ g₂ : SmoothRiemannianMetric I M)
    (W X Y Z : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (x : M) :
    2 * g₁.inner x (covDerivConnectionDifference (I := I) g₂ g₁ W X Y x) (Z x) =
      TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
          (leviCivitaConnection (I := I) g₂) W
          (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
            (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
            (metricField_totalRegularized (I := I) g₁ g₂)) x ![X x, Y x, Z x] +
        TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
          (leviCivitaConnection (I := I) g₂) W
          (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
            (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
            (metricField_totalRegularized (I := I) g₁ g₂)) x ![Y x, X x, Z x] -
        TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
          (leviCivitaConnection (I := I) g₂) W
          (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
            (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
            (metricField_totalRegularized (I := I) g₁ g₂)) x ![Z x, X x, Y x] -
        2 * TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
          (leviCivitaConnection (I := I) g₂) W (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) x
          ![(CovariantDerivative.difference (leviCivitaConnection (I := I) g₁) (leviCivitaConnection (I := I) g₂) x)
              (Y x) (X x), Z x] := by
  classical
  let : CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection (I := I) g₁) ∞ :=
    leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₁
  let : CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection (I := I) g₂) ∞ :=
    leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₂
  let _ : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let _ : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by change IsManifold I ∞ M; infer_instance
  set field := TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
    (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
    (metricField_totalRegularized (I := I) g₁ g₂) with hfield
  have hAsm : ContMDiff I (I.prod 𝓘(ℝ, E)) (∞ : WithTop ℕ∞)
      (T% (diffSec (leviCivitaConnection (I := I) g₂) (leviCivitaConnection (I := I) g₁)
        (fun b => X b) (fun b => Y b))) :=
    diffSec_contMDiff (leviCivitaConnection (I := I) g₂) (leviCivitaConnection (I := I) g₁) X.contMDiff
      (by rw [show ((∞ : WithTop ℕ∞) + 1) = (∞ : WithTop ℕ∞) from by rw [ENat.coe_top_add_one]]
          exact Y.contMDiff)
  set Adiff : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    ContMDiffSection.mk (diffSec (leviCivitaConnection (I := I) g₂) (leviCivitaConnection (I := I) g₁)
      (fun b => X b) (fun b => Y b)) hAsm with hAdiff
  have hZcast : ∀ (S : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)),
      ContMDiff I (I.prod 𝓘(ℝ, E)) ((∞ : WithTop ℕ∞) + 1) (T% (fun b => S b)) := by
    intro S
    rw [show ((∞ : WithTop ℕ∞) + 1) = (∞ : WithTop ℕ∞) from by rw [ENat.coe_top_add_one]]
    exact S.contMDiff
  have hDWXsm : ContMDiff I (I.prod 𝓘(ℝ, E)) (∞ : WithTop ℕ∞)
      (T% (covApply (leviCivitaConnection (I := I) g₂) (fun b => W b) (fun b => X b))) := by
    rw [← contMDiffOn_univ]
    exact covApply_contMDiffOn (cov := leviCivitaConnection (I := I) g₂) W.contMDiff (hZcast X)
  have hDWYsm : ContMDiff I (I.prod 𝓘(ℝ, E)) (∞ : WithTop ℕ∞)
      (T% (covApply (leviCivitaConnection (I := I) g₂) (fun b => W b) (fun b => Y b))) := by
    rw [← contMDiffOn_univ]
    exact covApply_contMDiffOn (cov := leviCivitaConnection (I := I) g₂) W.contMDiff (hZcast Y)
  have hDWZsm : ContMDiff I (I.prod 𝓘(ℝ, E)) (∞ : WithTop ℕ∞)
      (T% (covApply (leviCivitaConnection (I := I) g₂) (fun b => W b) (fun b => Z b))) := by
    rw [← contMDiffOn_univ]
    exact covApply_contMDiffOn (cov := leviCivitaConnection (I := I) g₂) W.contMDiff (hZcast Z)
  set DWX : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    ContMDiffSection.mk (covApply (leviCivitaConnection (I := I) g₂) (fun b => W b) (fun b => X b))
      hDWXsm with hDWX
  set DWY : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    ContMDiffSection.mk (covApply (leviCivitaConnection (I := I) g₂) (fun b => W b) (fun b => Y b))
      hDWYsm with hDWY
  set DWZ : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    ContMDiffSection.mk (covApply (leviCivitaConnection (I := I) g₂) (fun b => W b) (fun b => Z b))
      hDWZsm with hDWZ
  have hLHSfun : (fun p : M => g₁.inner p (Adiff p) (Z p))
      = (fun p : M => MetricCompatibility.Tensor.metricTensorField (I := I) g₁ p
          (fun c : Fin 2 =>
            (![Adiff, Z] : Fin 2 → ContMDiffSection I E (∞ : WithTop ℕ∞)
              (TangentSpace I : M → Type _)) c p)) := by
    funext p
    rw [metricTensorField_apply]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hLHS := metric_leibniz_extDeriv (I := I) g₁ g₂ ![Adiff, Z] W x
  rw [← hLHSfun] at hLHS
  have hfun : (fun p : M => g₁.inner p (Adiff p) (Z p))
      = (fun p : M =>
          (1 / 2) * TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
              (leviCivitaConnection (I := I) g₂) X (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) p
              (fun q : Fin 2 => if q = 0 then Y p else Z p) +
            (1 / 2) * TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
              (leviCivitaConnection (I := I) g₂) Y (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) p
              (fun q : Fin 2 => if q = 0 then X p else Z p) -
            (1 / 2) * TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
              (leviCivitaConnection (I := I) g₂) Z (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) p
              (fun q : Fin 2 => if q = 0 then X p else Y p)) := by
    funext p
    rw [hAdiff]
    change g₁.inner p
        ((CovariantDerivative.difference (leviCivitaConnection (I := I) g₁) (leviCivitaConnection (I := I) g₂) p)
          (Y p) (X p)) (Z p) = _
    rw [connectionDifference_koszul_nabla (I := I) g₁ g₂ X Y Z]
  have hmaster := congrArg (fun f : M → ℝ => mvfderiv (I := I) f x (W x)) hfun
  rw [hLHS] at hmaster
  have hMDcombo : ∀ (V : Fin 3 → ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _)),
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun p : M => field p (fun a : Fin 3 => V a p)) x := by
    intro V
    exact (TensorNabla.Regularity.tensor0SField_eval_smooth_slots_contMDiffAt (𝕜 := ℝ) (E := E) (H := H)
      (I := I) (M := M) field V x).mdifferentiableAt (by simp)
  have hbrgen : ∀ (V : Fin 3 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)),
      (fun p : M => field p (fun a : Fin 3 => V a p))
        = (fun p : M => TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
            (leviCivitaConnection (I := I) g₂) (V 0) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) p
            (fun q : Fin 2 => V q.succ p)) := by
    intro V
    funext p
    rw [hfield, TensorNabla.Iterated.totalNabla0S_apply,
      show (fun a : Fin 3 => V a p) = Fin.cons ((V 0) p) (fun q : Fin 2 => (V q.succ) p) from
        (Fin.cons_self_tail (fun a : Fin 3 => V a p)).symm,
      TensorNabla.Iterated.totalNabla0SFun_apply_section]
  have hVgen : ∀ (a bb cc : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)),
      (fun p : M => TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
          (leviCivitaConnection (I := I) g₂)
          ((![a, bb, cc] : Fin 3 → ContMDiffSection I E (∞ : WithTop ℕ∞)
            (TangentSpace I : M → Type _)) 0)
          (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) p
          (fun q : Fin 2 =>
            (![a, bb, cc] : Fin 3 → ContMDiffSection I E (∞ : WithTop ℕ∞)
              (TangentSpace I : M → Type _)) q.succ p))
        = (fun p : M => TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
            (leviCivitaConnection (I := I) g₂) a (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) p
            (fun q : Fin 2 => if q = 0 then bb p else cc p)) := by
    intro a bb cc
    funext p
    have hs : (fun q : Fin 2 =>
        (![a, bb, cc] : Fin 3 → ContMDiffSection I E (∞ : WithTop ℕ∞)
          (TangentSpace I : M → Type _)) q.succ p) =
            (fun q : Fin 2 => if q = 0 then bb p else cc p) := by
      funext q; fin_cases q <;> simp
    rw [hs, Matrix.cons_val_zero]
  have hbrX := (hbrgen ![X, Y, Z]).trans (hVgen X Y Z)
  have hbrY := (hbrgen ![Y, X, Z]).trans (hVgen Y X Z)
  have hbrZ := (hbrgen ![Z, X, Y]).trans (hVgen Z X Y)
  have hMDcX := hbrX ▸ hMDcombo ![X, Y, Z]
  have hMDcY := hbrY ▸ hMDcombo ![Y, X, Z]
  have hMDcZ := hbrZ ▸ hMDcombo ![Z, X, Y]
  have hRX := nablaMetric_combo_extDeriv (I := I) g₁ g₂ ![X, Y, Z] W x
  have hRY := nablaMetric_combo_extDeriv (I := I) g₁ g₂ ![Y, X, Z] W x
  have hRZ := nablaMetric_combo_extDeriv (I := I) g₁ g₂ ![Z, X, Y] W x
  rw [hVgen X Y Z] at hRX
  rw [hVgen Y X Z] at hRY
  rw [hVgen Z X Y] at hRZ
  have hdc : ∀ (c : M → ℝ), MDifferentiableAt I 𝓘(ℝ, ℝ) c x →
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun p : M => (1 / 2 : ℝ) * c p) x := by
    intro c hc
    exact (mdifferentiableAt_const (I := I) (I' := 𝓘(ℝ, ℝ)) (c := (1 / 2 : ℝ))).mul hc
  set cX : M → ℝ := fun p : M => TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I)
    (M := M) 2 (leviCivitaConnection (I := I) g₂) X (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) p
    (fun q : Fin 2 => if q = 0 then Y p else Z p) with hcXdef
  set cY : M → ℝ := fun p : M => TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I)
    (M := M) 2 (leviCivitaConnection (I := I) g₂) Y (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) p
    (fun q : Fin 2 => if q = 0 then X p else Z p) with hcYdef
  set cZ : M → ℝ := fun p : M => TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I)
    (M := M) 2 (leviCivitaConnection (I := I) g₂) Z (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) p
    (fun q : Fin 2 => if q = 0 then X p else Y p) with hcZdef
  have hcX_app : ∀ p : M, cX p = TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I)
      (M := M) 2 (leviCivitaConnection (I := I) g₂) X (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) p
      (fun q : Fin 2 => if q = 0 then Y p else Z p) := fun p => rfl
  have hcY_app : ∀ p : M, cY p = TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I)
      (M := M) 2 (leviCivitaConnection (I := I) g₂) Y (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) p
      (fun q : Fin 2 => if q = 0 then X p else Z p) := fun p => rfl
  have hcZ_app : ∀ p : M, cZ p = TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I)
      (M := M) 2 (leviCivitaConnection (I := I) g₂) Z (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) p
      (fun q : Fin 2 => if q = 0 then X p else Y p) := fun p => rfl
  simp only [← hcX_app, ← hcY_app, ← hcZ_app] at hmaster
  have hsub' : ∀ {f g : M → ℝ}, MDifferentiableAt I 𝓘(ℝ, ℝ) f x →
      MDifferentiableAt I 𝓘(ℝ, ℝ) g x →
      mvfderiv (I := I) (f - g) x = mvfderiv (I := I) f x - mvfderiv (I := I) g x := by
    intro f g hf hg
    have h := mvfderiv_add (I := I) (g := f - g) (g' := g) (hf.sub hg) hg
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  rw [show (fun p : M => (1 / 2) * cX p + (1 / 2) * cY p - (1 / 2) * cZ p)
        = ((fun p : M => (1 / 2) * cX p) + (fun p : M => (1 / 2) * cY p))
          - (fun p : M => (1 / 2) * cZ p) from rfl,
    hsub' ((hdc _ hMDcX).add (hdc _ hMDcY)) (hdc _ hMDcZ),
    mvfderiv_add (hdc _ hMDcX) (hdc _ hMDcY),
    mvfderiv_const_mul I (1 / 2 : ℝ) hMDcX, mvfderiv_const_mul I (1 / 2 : ℝ) hMDcY,
    mvfderiv_const_mul I (1 / 2 : ℝ) hMDcZ] at hmaster
  simp only [sub_apply, add_apply,
    smul_apply, smul_eq_mul] at hmaster
  rw [hRX, hRY, hRZ] at hmaster
  rw [← hfield] at hmaster
  have e3 : ∀ (a b c : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)),
      (fun i : Fin 3 => (![a, b, c] i) x) = ![a x, b x, c x] := by
    intro a b c; funext i; fin_cases i <;> rfl
  have e2 : ∀ (a b : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)),
      (fun i : Fin 2 => (![a, b] i) x) = ![a x, b x] := by
    intro a b; funext i; fin_cases i <;> rfl
  have hup30 : ∀ (v a b c : TangentSpace I x),
      Function.update (![a, b, c] : Fin 3 → TangentSpace I x) 0 v = ![v, b, c] := by
    intro v a b c; funext i; fin_cases i <;> simp
  have hup31 : ∀ (v a b c : TangentSpace I x),
      Function.update (![a, b, c] : Fin 3 → TangentSpace I x) 1 v = ![a, v, c] := by
    intro v a b c; funext i; fin_cases i <;> simp
  have hup32 : ∀ (v a b c : TangentSpace I x),
      Function.update (![a, b, c] : Fin 3 → TangentSpace I x) 2 v = ![a, b, v] := by
    intro v a b c; funext i; fin_cases i <;> simp
  have hup20 : ∀ (v a b : TangentSpace I x),
      Function.update (![a, b] : Fin 2 → TangentSpace I x) 0 v = ![v, b] := by
    intro v a b; funext i; fin_cases i <;> simp
  have hup21 : ∀ (v a b : TangentSpace I x),
      Function.update (![a, b] : Fin 2 → TangentSpace I x) 1 v = ![a, v] := by
    intro v a b; funext i; fin_cases i <;> simp
  have hc2 : ∀ (a b c : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)),
      (![a, b, c] : Fin 3 → ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _)) 2 = c := fun _ _ _ => rfl
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, e3, e2, hup30, hup31, hup32, hup20, hup21,
    hc2, metricTensorField_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hmaster
  have hDWXval : DWX x = ((leviCivitaConnection (I := I) g₂) (fun p : M => X p) x) (W x) := rfl
  have hDWYval : DWY x = ((leviCivitaConnection (I := I) g₂) (fun p : M => Y p) x) (W x) := rfl
  have hDWZval : DWZ x = ((leviCivitaConnection (I := I) g₂) (fun p : M => Z p) x) (W x) := rfl
  have hAx : Adiff x = (CovariantDerivative.difference (leviCivitaConnection (I := I) g₁)
      (leviCivitaConnection (I := I) g₂) x) (Y x) (X x) := rfl
  have hB : ((leviCivitaConnection (I := I) g₂) (fun p : M => Adiff p) x) (W x)
      = covDerivConnectionDifference (I := I) g₂ g₁ W X Y x
        + (CovariantDerivative.difference (leviCivitaConnection (I := I) g₁) (leviCivitaConnection (I := I) g₂) x)
            (Y x) (DWX x)
        + (CovariantDerivative.difference (leviCivitaConnection (I := I) g₁) (leviCivitaConnection (I := I) g₂) x)
            (DWY x) (X x) := by
    have hcd : covDerivConnectionDifference (I := I) g₂ g₁ W X Y x
        = ((leviCivitaConnection (I := I) g₂) (fun p : M => Adiff p) x) (W x)
          - (CovariantDerivative.difference (leviCivitaConnection (I := I) g₁) (leviCivitaConnection (I := I) g₂) x)
              (Y x) (DWX x)
          - (CovariantDerivative.difference (leviCivitaConnection (I := I) g₁) (leviCivitaConnection (I := I) g₂) x)
              (DWY x) (X x) := rfl
    rw [hcd]; abel
  have hk1 := koszul_field (I := I) g₁ g₂ Y DWX Z x
  have hk2 := koszul_field (I := I) g₁ g₂ DWY X Z x
  have hk3 := koszul_field (I := I) g₁ g₂ Y X DWZ x
  simp only [hDWXval, hDWYval, hDWZval] at hB hk1 hk2 hk3
  rw [← hfield] at hk1 hk2 hk3
  have g_add_left : ∀ (v w y : TangentSpace I x),
      g₁.inner x (v + w) y = g₁.inner x v y + g₁.inner x w y := by
    intro v w y; rw [map_add (g₁.inner x), add_apply]
  rw [hB] at hmaster
  simp only [g_add_left, hAx] at hmaster hk3 ⊢
  linarith only [hmaster, hk1, hk2, hk3]

end Connection
end Geometry
end DifferentialGeometry

end

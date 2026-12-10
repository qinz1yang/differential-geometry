module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.DifferenceKoszulDerivative

public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel



open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
theorem metricField_totalRegularized2
    (g₁ g₂ : SmoothRiemannianMetric I M) :
    TensorNabla.Iterated.TotalNabla0SRegular (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
      (leviCivitaConnection (I := I) g₂)
      (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
        (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
        (metricField_totalRegularized (I := I) g₁ g₂)) :=
  TensorNabla.Regularity.totalNabla0S_regularity (I := I) 3 (leviCivitaConnection (I := I) g₂)
    (leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) g₂)
    (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
      (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
      (metricField_totalRegularized (I := I) g₁ g₂))

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
theorem nablaMetric_combo_extDeriv2
    (g₁ g₂ : SmoothRiemannianMetric I M)
    (V : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (W : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (x : M) :
    mvfderiv (I := I)
        (fun p : M => TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
          (leviCivitaConnection (I := I) g₂) (V 0)
          (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
            (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
            (metricField_totalRegularized (I := I) g₁ g₂)) p
          (fun q : Fin 3 => V q.succ p)) x (W x) =
      TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 4
          (leviCivitaConnection (I := I) g₂) W
          (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
            (leviCivitaConnection (I := I) g₂)
            (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
              (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
              (metricField_totalRegularized (I := I) g₁ g₂))
            (metricField_totalRegularized2 (I := I) g₁ g₂)) x
          (fun a : Fin 4 => V a x) +
        ∑ a : Fin 4,
          (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
            (leviCivitaConnection (I := I) g₂)
            (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
              (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
              (metricField_totalRegularized (I := I) g₁ g₂))
            (metricField_totalRegularized2 (I := I) g₁ g₂)) x
            (Function.update (fun b : Fin 4 => V b x) a
              (((leviCivitaConnection (I := I) g₂) (fun p : M => V a p) x) (W x))) := by
  classical
  set α := TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
    (leviCivitaConnection (I := I) g₂)
    (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
      (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
      (metricField_totalRegularized (I := I) g₁ g₂))
    (metricField_totalRegularized2 (I := I) g₁ g₂) with hαdef
  have hbridge : (fun p : M => α p (fun a : Fin 4 => V a p)) =
      (fun p : M => TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
        (leviCivitaConnection (I := I) g₂) (V 0)
        (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
          (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
          (metricField_totalRegularized (I := I) g₁ g₂)) p
        (fun q : Fin 3 => V q.succ p)) := by
    funext p
    rw [hαdef, TensorNabla.Iterated.totalNabla0S_apply,
      show (fun a : Fin 4 => V a p) =
          Fin.cons ((V 0) p) (fun q : Fin 3 => (V q.succ) p) from
        (Fin.cons_self_tail (fun a : Fin 4 => V a p)).symm,
      TensorNabla.Iterated.totalNabla0SFun_apply_section]
  rw [TensorNabla.Regularity.nabla0SFun_eval_smooth_slots (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
    (leviCivitaConnection (I := I) g₂) W V α x, hbridge]
  abel

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
theorem connectionDifference_koszul_deriv2
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
    (g₁ g₂ : SmoothRiemannianMetric I M)
    (V W X Y Z : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (x : M) :
    mvfderiv (I := I)
        (fun p : M => 2 * g₁.inner p (covDerivConnectionDifference (I := I) g₂ g₁ W X Y p) (Z p)) x (V x) =
      (TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 4
          (leviCivitaConnection (I := I) g₂) V
          (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
            (leviCivitaConnection (I := I) g₂)
            (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
              (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
              (metricField_totalRegularized (I := I) g₁ g₂))
            (metricField_totalRegularized2 (I := I) g₁ g₂)) x ![W x, X x, Y x, Z x] +
        ∑ a : Fin 4,
          (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
            (leviCivitaConnection (I := I) g₂)
            (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
              (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
              (metricField_totalRegularized (I := I) g₁ g₂))
            (metricField_totalRegularized2 (I := I) g₁ g₂)) x
            (Function.update
              (fun b : Fin 4 =>
                ((![W, X, Y, Z] : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
                    (TangentSpace I : M → Type _)) b) x) a
              (((leviCivitaConnection (I := I) g₂)
                  (fun p : M =>
                    ((![W, X, Y, Z] : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
                      (TangentSpace I : M → Type _)) a) p) x) (V x)))) +
      (TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 4
          (leviCivitaConnection (I := I) g₂) V
          (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
            (leviCivitaConnection (I := I) g₂)
            (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
              (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
              (metricField_totalRegularized (I := I) g₁ g₂))
            (metricField_totalRegularized2 (I := I) g₁ g₂)) x ![W x, Y x, X x, Z x] +
        ∑ a : Fin 4,
          (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
            (leviCivitaConnection (I := I) g₂)
            (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
              (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
              (metricField_totalRegularized (I := I) g₁ g₂))
            (metricField_totalRegularized2 (I := I) g₁ g₂)) x
            (Function.update
              (fun b : Fin 4 =>
                ((![W, Y, X, Z] : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
                    (TangentSpace I : M → Type _)) b) x) a
              (((leviCivitaConnection (I := I) g₂)
                  (fun p : M =>
                    ((![W, Y, X, Z] : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
                      (TangentSpace I : M → Type _)) a) p) x) (V x)))) -
      (TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 4
          (leviCivitaConnection (I := I) g₂) V
          (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
            (leviCivitaConnection (I := I) g₂)
            (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
              (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
              (metricField_totalRegularized (I := I) g₁ g₂))
            (metricField_totalRegularized2 (I := I) g₁ g₂)) x ![W x, Z x, X x, Y x] +
        ∑ a : Fin 4,
          (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
            (leviCivitaConnection (I := I) g₂)
            (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
              (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
              (metricField_totalRegularized (I := I) g₁ g₂))
            (metricField_totalRegularized2 (I := I) g₁ g₂)) x
            (Function.update
              (fun b : Fin 4 =>
                ((![W, Z, X, Y] : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
                    (TangentSpace I : M → Type _)) b) x) a
              (((leviCivitaConnection (I := I) g₂)
                  (fun p : M =>
                    ((![W, Z, X, Y] : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
                      (TangentSpace I : M → Type _)) a) p) x) (V x)))) -
      2 * (TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
            (leviCivitaConnection (I := I) g₂) V
            (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
              (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
              (metricField_totalRegularized (I := I) g₁ g₂)) x
            ![W x,
              (CovariantDerivative.difference (leviCivitaConnection (I := I) g₁) (leviCivitaConnection (I := I) g₂) x)
                (Y x) (X x), Z x] +
          (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
            (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
            (metricField_totalRegularized (I := I) g₁ g₂)) x
            ![((leviCivitaConnection (I := I) g₂) (fun p : M => W p) x) (V x),
              (CovariantDerivative.difference (leviCivitaConnection (I := I) g₁) (leviCivitaConnection (I := I) g₂) x)
                (Y x) (X x), Z x] +
          (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
            (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
            (metricField_totalRegularized (I := I) g₁ g₂)) x
            ![W x,
              ((leviCivitaConnection (I := I) g₂)
                (fun p : M =>
                  (CovariantDerivative.difference (leviCivitaConnection (I := I) g₁)
                    (leviCivitaConnection (I := I) g₂) p) (Y p) (X p)) x) (V x), Z x] +
          (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
            (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
            (metricField_totalRegularized (I := I) g₁ g₂)) x
            ![W x,
              (CovariantDerivative.difference (leviCivitaConnection (I := I) g₁) (leviCivitaConnection (I := I) g₂) x)
                (Y x) (X x), ((leviCivitaConnection (I := I) g₂) (fun p : M => Z p) x) (V x)]) := by
  classical
  let : CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection (I := I) g₁) ∞ :=
    leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₁
  let : CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection (I := I) g₂) ∞ :=
    leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₂
  have hAsm : ContMDiff I (I.prod 𝓘(ℝ, E)) (∞ : WithTop ℕ∞)
      (T% (diffSec (leviCivitaConnection (I := I) g₂) (leviCivitaConnection (I := I) g₁)
        (fun b => X b) (fun b => Y b))) :=
    diffSec_contMDiff (leviCivitaConnection (I := I) g₂) (leviCivitaConnection (I := I) g₁) X.contMDiff
      (by rw [show ((∞ : WithTop ℕ∞) + 1) = (∞ : WithTop ℕ∞) from by rw [ENat.coe_top_add_one]]
          exact Y.contMDiff)
  set Adiff : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    ContMDiffSection.mk (diffSec (leviCivitaConnection (I := I) g₂) (leviCivitaConnection (I := I) g₁)
      (fun b => X b) (fun b => Y b)) hAsm with hAdiff
  have hDA : ∀ p : M, (CovariantDerivative.difference (leviCivitaConnection (I := I) g₁)
      (leviCivitaConnection (I := I) g₂) p) (Y p) (X p) = Adiff p := fun _ => rfl
  have e4x : ∀ (a b c d : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)),
      (fun i : Fin 4 => ((![a, b, c, d] : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _)) i) x) = ![a x, b x, c x, d x] := by
    intro a b c d; funext i; fin_cases i <;> rfl
  have e3x : ∀ (a b c : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)),
      (fun i : Fin 3 => ((![a, b, c] : Fin 3 → ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _)) i) x) = ![a x, b x, c x] := by
    intro a b c; funext i; fin_cases i <;> rfl
  have hup0 : ∀ (v a b c : TangentSpace I x),
      Function.update (![a, b, c] : Fin 3 → TangentSpace I x) 0 v = ![v, b, c] := by
    intro v a b c; funext i; fin_cases i <;> simp
  have hup1 : ∀ (v a b c : TangentSpace I x),
      Function.update (![a, b, c] : Fin 3 → TangentSpace I x) 1 v = ![a, v, c] := by
    intro v a b c; funext i; fin_cases i <;> simp
  have hup2 : ∀ (v a b c : TangentSpace I x),
      Function.update (![a, b, c] : Fin 3 → TangentSpace I x) 2 v = ![a, b, v] := by
    intro v a b c; funext i; fin_cases i <;> simp
  have hmaster := congrArg (fun f : M → ℝ => mvfderiv (I := I) f x (V x))
    (funext (fun p => connectionDifference_koszul_deriv (I := I) g₁ g₂ W X Y Z p))
  simp only [hDA] at hmaster
  have hMDgen4 : ∀ (Vt : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _)),
      MDifferentiableAt I 𝓘(ℝ, ℝ)
        (fun p : M => TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
          (leviCivitaConnection (I := I) g₂) (Vt 0)
          (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
            (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
            (metricField_totalRegularized (I := I) g₁ g₂)) p (fun q : Fin 3 => Vt q.succ p)) x := by
    intro Vt
    have hbr : (fun p : M =>
          TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
            (leviCivitaConnection (I := I) g₂)
            (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
              (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
              (metricField_totalRegularized (I := I) g₁ g₂)) (metricField_totalRegularized2 (I := I) g₁ g₂) p
            (fun a : Fin 4 => Vt a p))
        = (fun p : M => TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
            (leviCivitaConnection (I := I) g₂) (Vt 0)
            (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
              (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
              (metricField_totalRegularized (I := I) g₁ g₂)) p (fun q : Fin 3 => Vt q.succ p)) := by
      funext p
      rw [TensorNabla.Iterated.totalNabla0S_apply,
        show (fun a : Fin 4 => Vt a p) = Fin.cons ((Vt 0) p) (fun q : Fin 3 => (Vt q.succ) p) from
          (Fin.cons_self_tail (fun a : Fin 4 => Vt a p)).symm,
        TensorNabla.Iterated.totalNabla0SFun_apply_section]
    rw [← hbr]
    exact (TensorNabla.Regularity.tensor0SField_eval_smooth_slots_contMDiffAt (𝕜 := ℝ) (E := E) (H := H)
      (I := I) (M := M) _ Vt x).mdifferentiableAt (by simp)
  have hMDgen3 : ∀ (Vt : Fin 3 → ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _)),
      MDifferentiableAt I 𝓘(ℝ, ℝ)
        (fun p : M => TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
          (leviCivitaConnection (I := I) g₂) (Vt 0) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) p
          (fun q : Fin 2 => Vt q.succ p)) x := by
    intro Vt
    have hbr : (fun p : M =>
          TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
            (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
            (metricField_totalRegularized (I := I) g₁ g₂) p (fun a : Fin 3 => Vt a p))
        = (fun p : M => TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
            (leviCivitaConnection (I := I) g₂) (Vt 0) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) p
            (fun q : Fin 2 => Vt q.succ p)) := by
      funext p
      rw [TensorNabla.Iterated.totalNabla0S_apply,
        show (fun a : Fin 3 => Vt a p) = Fin.cons ((Vt 0) p) (fun q : Fin 2 => (Vt q.succ) p) from
          (Fin.cons_self_tail (fun a : Fin 3 => Vt a p)).symm,
        TensorNabla.Iterated.totalNabla0SFun_apply_section]
    rw [← hbr]
    exact (TensorNabla.Regularity.tensor0SField_eval_smooth_slots_contMDiffAt (𝕜 := ℝ) (E := E) (H := H)
      (I := I) (M := M) _ Vt x).mdifferentiableAt (by simp)
  have hV4 : ∀ (a b c d : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)),
      (fun p : M => TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
          (leviCivitaConnection (I := I) g₂)
          ((![a, b, c, d] : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
            (TangentSpace I : M → Type _)) 0)
          (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
            (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
            (metricField_totalRegularized (I := I) g₁ g₂)) p
          (fun q : Fin 3 =>
            (![a, b, c, d] : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
              (TangentSpace I : M → Type _)) q.succ p))
        = (fun p : M => TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
            (leviCivitaConnection (I := I) g₂) a
            (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
              (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
              (metricField_totalRegularized (I := I) g₁ g₂)) p ![b p, c p, d p]) := by
    intro a b c d; funext p
    have hs : (fun q : Fin 3 =>
        (![a, b, c, d] : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
          (TangentSpace I : M → Type _)) q.succ p) = ![b p, c p, d p] := by
      funext q; fin_cases q <;> rfl
    rw [hs, Matrix.cons_val_zero]
  have hV3 : ∀ (a b c : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)),
      (fun p : M => TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
          (leviCivitaConnection (I := I) g₂)
          ((![a, b, c] : Fin 3 → ContMDiffSection I E (∞ : WithTop ℕ∞)
            (TangentSpace I : M → Type _)) 0) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) p
          (fun q : Fin 2 =>
            (![a, b, c] : Fin 3 → ContMDiffSection I E (∞ : WithTop ℕ∞)
              (TangentSpace I : M → Type _)) q.succ p))
        = (fun p : M => TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
            (leviCivitaConnection (I := I) g₂) a (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) p
            ![b p, c p]) := by
    intro a b c; funext p
    have hs : (fun q : Fin 2 =>
        (![a, b, c] : Fin 3 → ContMDiffSection I E (∞ : WithTop ℕ∞)
          (TangentSpace I : M → Type _)) q.succ p) = ![b p, c p] := by
      funext q; fin_cases q <;> rfl
    rw [hs, Matrix.cons_val_zero]
  have hMD1 := hV4 W X Y Z ▸ hMDgen4 ![W, X, Y, Z]
  have hMD2 := hV4 W Y X Z ▸ hMDgen4 ![W, Y, X, Z]
  have hMD3 := hV4 W Z X Y ▸ hMDgen4 ![W, Z, X, Y]
  have hMD4 := hV3 W Adiff Z ▸ hMDgen3 ![W, Adiff, Z]
  have hR1 := nablaMetric_combo_extDeriv2 (I := I) g₁ g₂ ![W, X, Y, Z] V x
  have hR2 := nablaMetric_combo_extDeriv2 (I := I) g₁ g₂ ![W, Y, X, Z] V x
  have hR3 := nablaMetric_combo_extDeriv2 (I := I) g₁ g₂ ![W, Z, X, Y] V x
  have hR4 := nablaMetric_combo_extDeriv (I := I) g₁ g₂ ![W, Adiff, Z] V x
  rw [hV4 W X Y Z, e4x W X Y Z] at hR1
  rw [hV4 W Y X Z, e4x W Y X Z] at hR2
  rw [hV4 W Z X Y, e4x W Z X Y] at hR3
  rw [hV3 W Adiff Z, e3x W Adiff Z] at hR4
  have hsub' : ∀ {f g : M → ℝ}, MDifferentiableAt I 𝓘(ℝ, ℝ) f x →
      MDifferentiableAt I 𝓘(ℝ, ℝ) g x →
      mvfderiv (I := I) (f - g) x = mvfderiv (I := I) f x - mvfderiv (I := I) g x := by
    intro f g hf hg
    have h := mvfderiv_add (I := I) (g := f - g) (g' := g) (hf.sub hg) hg
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  have hMD4' : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun p : M => (2 : ℝ) * TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
        (leviCivitaConnection (I := I) g₂) W (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) p
        ![Adiff p, Z p]) x :=
    (mdifferentiableAt_const (I := I) (I' := 𝓘(ℝ, ℝ)) (c := (2 : ℝ))).mul hMD4
  rw [show (fun p : M =>
        TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
            (leviCivitaConnection (I := I) g₂) W
            (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
              (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
              (metricField_totalRegularized (I := I) g₁ g₂)) p ![X p, Y p, Z p]
          + TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
            (leviCivitaConnection (I := I) g₂) W
            (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
              (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
              (metricField_totalRegularized (I := I) g₁ g₂)) p ![Y p, X p, Z p]
          - TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
            (leviCivitaConnection (I := I) g₂) W
            (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
              (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
              (metricField_totalRegularized (I := I) g₁ g₂)) p ![Z p, X p, Y p]
          - 2 * TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
            (leviCivitaConnection (I := I) g₂) W (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) p
            ![Adiff p, Z p])
        = (((fun p : M => TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
              (leviCivitaConnection (I := I) g₂) W
              (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
                (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
                (metricField_totalRegularized (I := I) g₁ g₂)) p ![X p, Y p, Z p])
            + (fun p : M => TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
              (leviCivitaConnection (I := I) g₂) W
              (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
                (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
                (metricField_totalRegularized (I := I) g₁ g₂)) p ![Y p, X p, Z p]))
            - (fun p : M => TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
              (leviCivitaConnection (I := I) g₂) W
              (TensorNabla.Iterated.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
                (leviCivitaConnection (I := I) g₂) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁)
                (metricField_totalRegularized (I := I) g₁ g₂)) p ![Z p, X p, Y p]))
          - (fun p : M => 2 * TensorNabla.nabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
              (leviCivitaConnection (I := I) g₂) W (MetricCompatibility.Tensor.metricTensorField (I := I) g₁) p
              ![Adiff p, Z p]) from rfl,
    hsub' ((hMD1.add hMD2).sub hMD3) hMD4',
    hsub' (hMD1.add hMD2) hMD3, mvfderiv_add hMD1 hMD2,
    mvfderiv_const_mul I (2 : ℝ) hMD4] at hmaster
  simp only [sub_apply, add_apply,
    smul_apply, smul_eq_mul] at hmaster
  rw [hR1, hR2, hR3, hR4] at hmaster
  rw [hmaster]
  simp only [e4x, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, hup0, hup1, hup2, hDA]
  ring



end DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel

end

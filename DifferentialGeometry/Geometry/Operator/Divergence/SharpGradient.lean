module

public import DifferentialGeometry.Geometry.Curvature.Bochner.OrthonormalFrameTrace
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetricField
public import DifferentialGeometry.Geometry.Operator.Gradient.CotangentSharpSmoothness
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.Reconstruction.RiemannFromRicci
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.RicciIdentity.OneForm

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Operator

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I (∞ : WithTop ℕ∞) M]
variable [T2Space M]

omit [I.Boundaryless] in
private theorem nabla0SFun_last_two_symm
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (T : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (hT : ∀ (x : M) (v w : TangentSpace I x),
      T x (vec2 (I := I) v w) = T x (vec2 (I := I) w v))
    (nablaT : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 3)
    (hTreal : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 cov T nablaT)
    (x : M) (X Y Z : TangentSpace I x) :
    nablaT x (vec3 (I := I) X Y Z) = nablaT x (vec3 (I := I) X Z Y) := by
  classical
  rw [← Connection.MetricTrace.metricTrace_finCons_vec2_eq_vec3 (I := I) X Y Z, ← Connection.MetricTrace.metricTrace_finCons_vec2_eq_vec3 (I := I) X Z Y]
  obtain ⟨Xs, hXs⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x X
  obtain ⟨Ys, hYs⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x Y
  obtain ⟨Zs, hZs⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x Z
  let V1 : Fin 2 -> ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
    fun a => if a = 0 then Ys else Zs
  let V2 : Fin 2 -> ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
    fun a => if a = 0 then Zs else Ys
  have hV1 : (fun a : Fin 2 => V1 a x) = vec2 (I := I) Y Z := by
    funext a
    fin_cases a
    · simp only [Fin.isValue, Fin.zero_eta, reduceIte, hYs, vec2, V1]
    · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, reduceIte, hZs, vec2, V1]
  have hV2 : (fun a : Fin 2 => V2 a x) = vec2 (I := I) Z Y := by
    funext a
    fin_cases a
    · simp only [Fin.isValue, Fin.zero_eta, reduceIte, hZs, vec2, V2]
    · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, reduceIte, hYs, vec2, V2]
  have h1 := TensorNabla.Regularity.nabla0SFun_eval_smooth_slots (I := I) cov Xs V1 T x
  have h2 := TensorNabla.Regularity.nabla0SFun_eval_smooth_slots (I := I) cov Xs V2 T x
  rw [hV1] at h1
  rw [hV2] at h2
  have h1' : TensorNabla.nabla0SFun (I := I) 2 cov Xs T x (vec2 (I := I) Y Z) =
      nablaT x (Fin.cons X (vec2 (I := I) Y Z)) := by
    rw [← hTreal Xs x (vec2 (I := I) Y Z)]
    congr 1
    funext a
    rw [hXs]
  have h2' : TensorNabla.nabla0SFun (I := I) 2 cov Xs T x (vec2 (I := I) Z Y) =
      nablaT x (Fin.cons X (vec2 (I := I) Z Y)) := by
    rw [← hTreal Xs x (vec2 (I := I) Z Y)]
    congr 1
    funext a
    rw [hXs]
  rw [h1'] at h1
  rw [h2'] at h2
  rw [h1, h2]
  have hderiv : (fun p : M => T p (fun a : Fin 2 => V1 a p)) =
      (fun p : M => T p (fun a : Fin 2 => V2 a p)) := by
    funext p
    have h1p : (fun a : Fin 2 => V1 a p) = vec2 (I := I) (Ys p) (Zs p) := by
      funext a
      fin_cases a
      · simp only [Fin.isValue, Fin.zero_eta, reduceIte, vec2, V1]
      · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, reduceIte, vec2, V1]
    have h2p : (fun a : Fin 2 => V2 a p) = vec2 (I := I) (Zs p) (Ys p) := by
      funext a
      fin_cases a
      · simp only [Fin.isValue, Fin.zero_eta, reduceIte, vec2, V2]
      · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, reduceIte, vec2, V2]
    rw [h1p, h2p]
    exact hT p (Ys p) (Zs p)
  rw [hderiv]
  congr 1
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.isValue, reduceIte, one_ne_zero, V1, V2]
  rw [vec2_update_zero (I := I) Y Z ((cov (fun p : M => Ys p) x) (Xs x))]
  rw [vec2_update_one (I := I) Y Z ((cov (fun p : M => Zs p) x) (Xs x))]
  rw [vec2_update_zero (I := I) Z Y ((cov (fun p : M => Zs p) x) (Xs x))]
  rw [vec2_update_one (I := I) Z Y ((cov (fun p : M => Ys p) x) (Xs x))]
  rw [hT x ((cov (fun p : M => Zs p) x) (Xs x)) Y]
  rw [hT x Z ((cov (fun p : M => Ys p) x) (Xs x))]
  abel

noncomputable def nablaTensor
    (g : SmoothRiemannianMetric I M)
    (T : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2) :
    TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 3 :=
  TensorNabla.Iterated.totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    2 (metricCov (I := I) (M := M) g) T
    (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
      2 (metricCov (I := I) (M := M) g) (metricCov_smooth (I := I) (M := M) g) T)

theorem divergence_metricSharp_gradient_eq_inner_divergence_add_hessian
    (g : SmoothRiemannianMetric I M)
    (T : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (hT : ∀ (x : M) (v w : TangentSpace I x),
      T x (vec2 (I := I) v w) = T x (vec2 (I := I) w v))
    (f : M -> Real) (hf : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) f)
    (x : M) :
    divergence (I := I) (metricCov (I := I) (M := M) g)
        (fun y : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentSharp (I := I) g y
          (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 y (T y)
            (gradientFun (I := I) g f y))) x =
      metricTraceFirstTwo0SAt (I := I) g (nablaTensor (I := I) (M := M) g T x)
          (fun _ : Fin 1 => gradientFun (I := I) g f x) +
        inner02 (I := I) g x (T x)
          (hessianSec (I := I) (metricCov (I := I) (M := M) g)
            (metricCov_smooth (I := I) (M := M) g) f hf x) := by
  classical
  let cov := metricCov (I := I) (M := M) g
  let hcov := metricCov_smooth (I := I) (M := M) g
  let G : (y : M) -> TangentSpace I y := fun y => gradientFun (I := I) g f y
  let Gsec := gradG (I := I) g ⟨f, hf⟩
  let nablaT := nablaTensor (I := I) (M := M) g T
  let hTreal := TensorNabla.Iterated.totalNabla0S_realizes (I := I) (𝕜 := Real) 2 cov T
    (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M) 2 cov hcov T)
  let alpha := Bochner.Tensor.Norm.partialEval0SField (I := I) (s := 1) T Gsec
  let nablaAlpha := TensorNabla.Iterated.totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    1 cov alpha (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
      1 cov hcov alpha)
  let hAlphaReal := TensorNabla.Iterated.totalNabla0S_realizes (I := I) (𝕜 := Real) 1 cov alpha
    (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M) 1 cov hcov alpha)
  let Ysec : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
    ContMDiffSection.mk (fun y => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentSharp (I := I) g y (alpha y))
      (cotangentSharp_gen_contMDiff_total (I := I) g
        (fun a j => cotangentSection_chartComponent_contMDiffOn (I := I) alpha a j))
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (I := I) g x
  let delta : Fin (Module.finrank Real (TangentSpace I x)) ->
      Fin (Module.finrank Real (TangentSpace I x)) -> Real :=
    fun i j => if i = j then 1 else 0
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis delta :=
    metricInverseInBasis_of_orthonormal (I := I) g basis hON
  have hmc : IsMetricCompatible (I := I) cov g := by
    rw [show cov = metricCov (I := I) (M := M) g by rfl]
    exact leviCivitaConnection_isMetricCompatible (I := I) g
  let X : Fin (Module.finrank Real (TangentSpace I x)) ->
      ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
    fun i => (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (basis i)).choose
  have hX (i : Fin (Module.finrank Real (TangentSpace I x))) : X i x = basis i :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (basis i)).choose_spec
  have hsharp (i : Fin (Module.finrank Real (TangentSpace I x))) :
      cov Ysec.toFun x (basis i) =
        DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentSharp (I := I) g x
          (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x
            (nablaAlpha x) (basis i)) := by
    have h0 := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Calculus.cotangentSharp_cov_eq_sharp_curry_of_mdiffAt
      (I := I) cov g hmc alpha nablaAlpha hAlphaReal (X i) x
      (Ysec.contMDiff.contMDiffAt.mdifferentiableAt (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]))
    simpa only [Ysec, hX i] using h0
  have hcomp (i : Fin (Module.finrank Real (TangentSpace I x))) :
      g.inner x (cov Ysec.toFun x (basis i)) (basis i) =
        nablaT x (vec3 (I := I) (basis i) (G x) (basis i)) +
          T x (vec2 (I := I) (cov G x (basis i)) (basis i)) := by
    rw [hsharp i, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentSharp_inner_eval, tensor0S_curry_apply_cons]
    calc
      nablaAlpha x (Fin.cons (basis i) (fun _ : Fin 1 => basis i)) =
          TensorNabla.nabla0SFun (I := I) 1 cov (X i) alpha x (fun _ : Fin 1 => basis i) := by
        simpa only [hX i] using (hAlphaReal (X i) x (fun _ : Fin 1 => basis i))
      _ = (freezeFirstTwoArgs0S (I := I) (nablaT x) (basis i) (G x) +
            TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x (T x)
              (cov G x (basis i)))
            (fun _ : Fin 1 => basis i) := by
        rw [show alpha = Bochner.Tensor.Norm.partialEval0SField (I := I) (s := 1) T Gsec by rfl]
        rw [Bochner.Tensor.Norm.nabla_partialEval0S (I := I) cov T nablaT hTreal (X i) Gsec x]
        rw [hX i]
        rfl
      _ = nablaT x (vec3 (I := I) (basis i) (G x) (basis i)) +
            T x (vec2 (I := I) (cov G x (basis i)) (basis i)) := by
        rw [add_apply, freezeFirstTwoArgs0S_apply,
          tensor0S_curry_one_apply]
        rw [metricTraceInput_one_eq_vec3]
        rfl
  let D : TangentSpace I x →L[Real] TangentSpace I x := cov G x
  let Hess := hessianSec (I := I) cov hcov f hf x
  have hrepr (i j : Fin (Module.finrank Real (TangentSpace I x))) :
      basis.repr (D (basis i)) j = g.inner x (D (basis i)) (basis j) := by
    rw [basis_repr_eq_sum_inv_inner (I := I) g x basis delta hinv]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, reduceIte, delta]
  have hD (i : Fin (Module.finrank Real (TangentSpace I x))) :
      D (basis i) =
        ∑ j, g.inner x (D (basis i)) (basis j) • basis j := by
    calc
      D (basis i) = ∑ j, basis.repr (D (basis i)) j • basis j :=
        (basis.sum_repr (D (basis i))).symm
      _ = ∑ j, g.inner x (D (basis i)) (basis j) • basis j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hrepr i j]
  have hinner :
      inner02 (I := I) g x (T x) Hess =
        ∑ i, ∑ j,
          T x (vec2 (I := I) (basis i) (basis j)) *
            g.inner x (D (basis i)) (basis j) := by
    rw [inner02_eq_coord_direct (I := I) g x basis delta hinv]
    simp only [Hess]
    simp_rw [hessSec_inner_cov (I := I) cov hcov g hmc f hf x]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, gradientFun_eq,
      DifferentialGeometry.Geometry.Metric.metricSharp_def, Finset.sum_ite_eq, Finset.mem_univ, reduceIte, delta, D, G]
  have hsum (i : Fin (Module.finrank Real (TangentSpace I x))) :
      T x (vec2 (I := I) (D (basis i)) (basis i)) =
        ∑ j, g.inner x (D (basis i)) (basis j) *
          T x (vec2 (I := I) (basis j) (basis i)) := by
    unfold vec2
    rw [← tensor0S_curry_one_apply (I := I) (T x) (D (basis i)) (basis i)]
    conv_lhs => rw [hD i]
    rw [map_sum, sum_apply]
    simp only [map_smul]
    apply Finset.sum_congr rfl
    intro j _
    rw [TensorField.Tensor0SSpace.smul_apply, smul_eq_mul]
    rw [tensor0S_curry_one_apply]
  have hinner_final :
      inner02 (I := I) g x (T x) Hess =
        ∑ i, T x (vec2 (I := I) (basis i) (D (basis i))) := by
    rw [hinner]
    calc
      ∑ i, ∑ j, T x (vec2 (I := I) (basis i) (basis j)) *
            g.inner x (D (basis i)) (basis j) =
          ∑ i, ∑ j, g.inner x (D (basis i)) (basis j) *
            T x (vec2 (I := I) (basis j) (basis i)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hT x (basis i) (basis j)]
        ring
      _ = ∑ i, T x (vec2 (I := I) (D (basis i)) (basis i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hsum i]
      _ = ∑ i, T x (vec2 (I := I) (basis i) (D (basis i))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hT x (D (basis i)) (basis i)]
  have htrace :
      metricTraceFirstTwo0SAt (I := I) g (nablaT x) (fun _ : Fin 1 => G x) =
        ∑ i, nablaT x (vec3 (I := I) (basis i) (basis i) (G x)) := by
    rw [metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis delta hinv]
    simp only [metricTrace0S2InBasis, Nat.reduceAdd, metricTraceInput_one_eq_vec3,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, reduceIte, delta]
  change divergence (I := I) cov Ysec.toFun x =
      metricTraceFirstTwo0SAt (I := I) g (nablaT x) (fun _ : Fin 1 => G x) +
        inner02 (I := I) g x (T x) Hess
  rw [divergence_eq]
  rw [trace_eq_ortho_sum (I := I) g x _ basis hON]
  calc
    ∑ i : Fin (Module.finrank Real (TangentSpace I x)),
        g.inner x (cov Ysec.toFun x (basis i)) (basis i) =
        ∑ i, (nablaT x (vec3 (I := I) (basis i) (G x) (basis i)) +
          T x (vec2 (I := I) (cov G x (basis i)) (basis i))) := by
      apply Finset.sum_congr rfl
      intro i _
      exact hcomp i
    _ = (∑ i, nablaT x (vec3 (I := I) (basis i) (G x) (basis i))) +
        ∑ i, T x (vec2 (I := I) (cov G x (basis i)) (basis i)) := by
      rw [Finset.sum_add_distrib]
    _ = (∑ i, nablaT x (vec3 (I := I) (basis i) (basis i) (G x))) +
        ∑ i, T x (vec2 (I := I) (cov G x (basis i)) (basis i)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact nabla0SFun_last_two_symm (I := I) cov T hT nablaT hTreal x
        (basis i) (G x) (basis i)
    _ = metricTraceFirstTwo0SAt (I := I) g (nablaT x) (fun _ : Fin 1 => G x) +
        ∑ i, T x (vec2 (I := I) (cov G x (basis i)) (basis i)) := by
      rw [htrace]
    _ = metricTraceFirstTwo0SAt (I := I) g (nablaT x) (fun _ : Fin 1 => G x) +
        ∑ i, T x (vec2 (I := I) (basis i) (D (basis i))) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [hT x ((cov G x) (basis i)) (basis i)]
    _ = metricTraceFirstTwo0SAt (I := I) g (nablaT x) (fun _ : Fin 1 => G x) +
        inner02 (I := I) g x (T x) Hess := by
      rw [hinner_final]

end DifferentialGeometry.Geometry.Operator

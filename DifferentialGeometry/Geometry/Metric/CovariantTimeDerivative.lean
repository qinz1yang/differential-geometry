module

public import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
public import DifferentialGeometry.Geometry.TensorField.Coordinates.Expansion
public import DifferentialGeometry.Analysis.Calculus.Multilinear
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.TensorProduct
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.ProductDerivative

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Metric
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem hasDerivWithinAt_tensor0S_of_eval {s : ℕ} {x : M}
    (T : ℝ → Tensor0SSpace s I x) (Tdot : Tensor0SSpace s I x) (J : Set ℝ) (t : ℝ)
    (h : ∀ v : Fin s → TangentSpace I x,
      HasDerivWithinAt (fun r => T r v) (Tdot v) J t) :
    HasDerivWithinAt T Tdot J t := by
  let e := tensor0SSpaceFiberContinuousLinearEquiv (I := I) s x
  have he : HasDerivWithinAt (fun r => e (T r)) (e Tdot) J t :=
    ContinuousMultilinearMap.hasDerivWithinAt_of_basis_eval
      (Module.finBasis ℝ (TangentSpace I x))
      (fun m => h (fun q => Module.finBasis ℝ (TangentSpace I x) (m q)))
  have hh := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t he
  convert hh using 1
  · rfl
  · funext r
    rfl
  · rfl

def insertEndomorphism {s : ℕ} {x : M}
    (T : Tensor0SSpace s I x) (L : TangentSpace I x →L[ℝ] TangentSpace I x) (q : Fin s) :
    Tensor0SSpace s I x :=
  Tensor0SSpace.ofModel (I := I) (x := x)
    ((Tensor0SSpace.toModel T).compContinuousLinearMap
      (Function.update (fun _ : Fin s => ContinuousLinearMap.id ℝ (TangentSpace I x)) q L))

omit [FiniteDimensional ℝ E] in
private theorem insertEndomorphism_apply {s : ℕ} {x : M}
    (T : Tensor0SSpace s I x) (L : TangentSpace I x →L[ℝ] TangentSpace I x)
    (q : Fin s) (v : Fin s → TangentSpace I x) :
    insertEndomorphism T L q v = T (Function.update v q (L (v q))) := by
  change T (fun i => Function.update (fun _ : Fin s => ContinuousLinearMap.id ℝ (TangentSpace I x)) q L i (v i)) = _
  congr 1
  funext i
  by_cases hi : i = q
  · subst i
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hi]
    rfl

variable [T2Space M] [BoundarylessManifold I M]

def ricciTimeCorrection {s : ℕ} {x : M} (g : SmoothRiemannianMetric I M)
    (T : Tensor0SSpace s I x) : Tensor0SSpace s I x :=
  ∑ q : Fin s, insertEndomorphism T (ricciSharp g x) q

theorem ricciTimeCorrection_apply {s : ℕ} {x : M} (g : SmoothRiemannianMetric I M)
    (T : Tensor0SSpace s I x) (v : Fin s → TangentSpace I x) :
    ricciTimeCorrection g T v = ∑ q : Fin s, T (Function.update v q (ricciSharp g x (v q))) := by
  rw [ricciTimeCorrection, sum_apply Finset.univ]
  exact Finset.sum_congr rfl fun q _ => insertEndomorphism_apply T (ricciSharp g x) q v

theorem ricciTimeCorrection_smul {s : ℕ} {x : M} (g : SmoothRiemannianMetric I M)
    (c : ℝ) (T : Tensor0SSpace s I x) :
    ricciTimeCorrection g (c • T) = c • ricciTimeCorrection g T := by
  apply tensor0SSpace_ext s x
  intro v
  simp only [ricciTimeCorrection_apply, Tensor0SSpace.smul_apply, smul_eq_mul, Finset.mul_sum]

def covariantTimeDerivWithin {s : ℕ} {x : M}
    (g : ℝ → SmoothRiemannianMetric I M) (T : ℝ → Tensor0SSpace s I x)
    (J : Set ℝ) (t : ℝ) : Tensor0SSpace s I x :=
  derivWithin T J t + ricciTimeCorrection (g t) (T t)

theorem covariantTimeDerivWithin_apply {s : ℕ} {x : M}
    (g : ℝ → SmoothRiemannianMetric I M) (T : ℝ → Tensor0SSpace s I x)
    (Tdot : Tensor0SSpace s I x) (J : Set ℝ) (t : ℝ) (hJ : UniqueDiffWithinAt ℝ J t)
    (h : ∀ v : Fin s → TangentSpace I x, HasDerivWithinAt (fun r => T r v) (Tdot v) J t)
    (v : Fin s → TangentSpace I x) :
    covariantTimeDerivWithin g T J t v = Tdot v +
      ∑ q : Fin s, T t (Function.update v q (ricciSharp (g t) x (v q))) := by
  have he : derivWithin T J t = Tdot :=
    (hasDerivWithinAt_tensor0S_of_eval T Tdot J t h).derivWithin hJ
  change (derivWithin T J t + ricciTimeCorrection (g t) (T t)) v = _
  calc (derivWithin T J t + ricciTimeCorrection (g t) (T t)) v
      = (Tdot + ricciTimeCorrection (g t) (T t)) v := congrArg (fun U : Tensor0SSpace s I x => (U + ricciTimeCorrection (g t) (T t)) v) he
    _ = _ := congrArg (fun z => Tdot v + z) (ricciTimeCorrection_apply (g t) (T t) v)

theorem covariantTimeDerivWithin_smul {s : ℕ} {x : M}
    (g : ℝ → SmoothRiemannianMetric I M) (T : ℝ → Tensor0SSpace s I x)
    (Tdot : Tensor0SSpace s I x) (f : ℝ → ℝ) (f' : ℝ)
    (J : Set ℝ) (t : ℝ) (hJ : UniqueDiffWithinAt ℝ J t)
    (hT : HasDerivWithinAt T Tdot J t) (hf : HasDerivWithinAt f f' J t) :
    covariantTimeDerivWithin g (fun r => f r • T r) J t =
      f' • T t + f t • covariantTimeDerivWithin g T J t := by
  have hd : derivWithin (fun r => f r • T r) J t = f' • T t + f t • Tdot :=
    ((hf.smul hT).derivWithin hJ).trans (add_comm _ _)
  have he : derivWithin T J t = Tdot := hT.derivWithin hJ
  change derivWithin (fun r => f r • T r) J t + ricciTimeCorrection (g t) (f t • T t) = _
  calc derivWithin (fun r => f r • T r) J t + ricciTimeCorrection (g t) (f t • T t)
      = (f' • T t + f t • Tdot) + ricciTimeCorrection (g t) (f t • T t) :=
        congrArg (fun U : Tensor0SSpace s I x => U + ricciTimeCorrection (g t) (f t • T t)) hd
    _ = f' • T t + f t • (Tdot + ricciTimeCorrection (g t) (T t)) := by
      rw [ricciTimeCorrection_smul]
      module
    _ = _ := congrArg (fun U : Tensor0SSpace s I x => f' • T t + f t • (U + ricciTimeCorrection (g t) (T t))) he.symm

theorem ricciTimeCorrection_metric (g : SmoothRiemannianMetric I M) (x : M) :
    ricciTimeCorrection g (Connection.MetricCompatibility.Tensor.metricTensorField g x) = (2 : ℝ) • metricRicciAt g x := by
  apply tensor0SSpace_ext 2 x
  intro v
  rw [ricciTimeCorrection_apply]
  simp only [Fin.sum_univ_two, Connection.MetricCompatibility.Tensor.metricTensorField_apply, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Tensor0SSpace.smul_apply, smul_eq_mul]
  rw [inner_ricciSharp, inner_ricciSharp_right, ricciTensor_symm g x (v 1) (v 0)]
  have hv : v = vec2 (v 0) (v 1) := by ext i; fin_cases i <;> rfl
  have he : metricRicciAt g x v = ricciTensor g x (v 0) (v 1) :=
    (congrArg (metricRicciAt g x) hv).trans (metricRicciAt_apply_eq_ricciTensor g x (v 0) (v 1))
  rw [he]
  ring

theorem hasDerivWithinAt_metric_of_ricciFlow (g : ℝ → SmoothRiemannianMetric I M)
    (J : Set ℝ) (t : ℝ) (x : M)
    (hflow : ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun r => (g r).inner x v w)
        (-2 * ricciTensor (g t) x v w) J t) :
    HasDerivWithinAt (fun r => Connection.MetricCompatibility.Tensor.metricTensorField (g r) x)
      ((-2 : ℝ) • metricRicciAt (g t) x) J t := by
  apply hasDerivWithinAt_tensor0S_of_eval
  intro v
  have hv : v = vec2 (v 0) (v 1) := by ext i; fin_cases i <;> rfl
  have he : metricRicciAt (g t) x v = ricciTensor (g t) x (v 0) (v 1) :=
    (congrArg (metricRicciAt (g t) x) hv).trans (metricRicciAt_apply_eq_ricciTensor (g t) x (v 0) (v 1))
  simpa only [Connection.MetricCompatibility.Tensor.metricTensorField_apply, Tensor0SSpace.smul_apply, smul_eq_mul, he] using hflow (v 0) (v 1)

theorem covariantTimeDerivWithin_metric (g : ℝ → SmoothRiemannianMetric I M)
    (J : Set ℝ) (t : ℝ) (hJ : UniqueDiffWithinAt ℝ J t) (x : M)
    (hflow : ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun r => (g r).inner x v w)
        (-2 * ricciTensor (g t) x v w) J t) :
    covariantTimeDerivWithin g (fun r => Connection.MetricCompatibility.Tensor.metricTensorField (g r) x) J t = 0 := by
  have hd := hasDerivWithinAt_metric_of_ricciFlow g J t x hflow
  have he : derivWithin (fun r => Connection.MetricCompatibility.Tensor.metricTensorField (g r) x) J t = (-2 : ℝ) • metricRicciAt (g t) x :=
    hd.derivWithin hJ
  change derivWithin (fun r => Connection.MetricCompatibility.Tensor.metricTensorField (g r) x) J t + ricciTimeCorrection (g t) (Connection.MetricCompatibility.Tensor.metricTensorField (g t) x) = 0
  exact (congrArg (fun U : Tensor0SSpace 2 I x => U + ricciTimeCorrection (g t) (Connection.MetricCompatibility.Tensor.metricTensorField (g t) x)) he).trans (by
    rw [ricciTimeCorrection_metric]
    module)

theorem ricciTimeCorrection_add {s : ℕ} {x : M} (g : SmoothRiemannianMetric I M)
    (A B : Tensor0SSpace s I x) :
    ricciTimeCorrection g (A + B) = ricciTimeCorrection g A + ricciTimeCorrection g B := by
  apply tensor0SSpace_ext s x
  intro v
  simp only [ricciTimeCorrection_apply, add_apply, Finset.sum_add_distrib]

theorem covariantTimeDerivWithin_zero {s : ℕ} {x : M}
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (t : ℝ) :
    covariantTimeDerivWithin g (fun _ => (0 : Tensor0SSpace s I x)) J t = 0 := by
  have hc : ricciTimeCorrection (g t) (0 : Tensor0SSpace s I x) = 0 := by
    simpa only [zero_smul] using ricciTimeCorrection_smul (g t) (0 : ℝ) (0 : Tensor0SSpace s I x)
  have hd : derivWithin (fun _ => (0 : Tensor0SSpace s I x)) J t = 0 :=
    congrFun (derivWithin_fun_const J (0 : Tensor0SSpace s I x)) t
  exact (congrArg₂ (fun U V : Tensor0SSpace s I x => U + V) hd hc).trans (zero_add _)

theorem covariantTimeDerivWithin_add {s : ℕ} {x : M}
    (g : ℝ → SmoothRiemannianMetric I M) (A B : ℝ → Tensor0SSpace s I x)
    (J : Set ℝ) (t : ℝ) (hJ : UniqueDiffWithinAt ℝ J t)
    (hA : DifferentiableWithinAt ℝ A J t) (hB : DifferentiableWithinAt ℝ B J t) :
    covariantTimeDerivWithin g (fun r => A r + B r) J t =
      covariantTimeDerivWithin g A J t + covariantTimeDerivWithin g B J t := by
  have hd : derivWithin (fun r => A r + B r) J t = derivWithin A J t + derivWithin B J t :=
    (hA.hasDerivWithinAt.add hB.hasDerivWithinAt).derivWithin hJ
  simp only [covariantTimeDerivWithin, hd, ricciTimeCorrection_add]
  abel

theorem covariantTimeDerivWithin_const_smul {s : ℕ} {x : M}
    (g : ℝ → SmoothRiemannianMetric I M) (T : ℝ → Tensor0SSpace s I x) (c : ℝ)
    (J : Set ℝ) (t : ℝ) (hJ : UniqueDiffWithinAt ℝ J t)
    (hT : DifferentiableWithinAt ℝ T J t) :
    covariantTimeDerivWithin g (fun r => c • T r) J t =
      c • covariantTimeDerivWithin g T J t := by
  simpa only [zero_smul, zero_add] using
    covariantTimeDerivWithin_smul g T (derivWithin T J t) (fun _ => c) 0 J t hJ
      hT.hasDerivWithinAt (hasDerivWithinAt_const t J c)

omit [T2Space M] [BoundarylessManifold I M] in
theorem hasDerivWithinAt_tensor0S_domDomCongr {s s' : ℕ} {x : M}
    (T : ℝ → Tensor0SSpace s I x) (Tdot : Tensor0SSpace s I x)
    (e : Fin s ≃ Fin s') (J : Set ℝ) (t : ℝ)
    (hT : ∀ v : Fin s → TangentSpace I x,
      HasDerivWithinAt (fun r => T r v) (Tdot v) J t) :
    HasDerivWithinAt (fun r => (T r).domDomCongr e) (Tdot.domDomCongr e) J t := by
  let c := tensor0SSpaceFiberContinuousLinearEquiv (I := I) s' x
  have hc : HasDerivWithinAt (fun r => c ((T r).domDomCongr e))
      (c (Tdot.domDomCongr e)) J t :=
    ContinuousMultilinearMap.hasDerivWithinAt_of_basis_eval
      (Module.finBasis ℝ (TangentSpace I x))
      (fun m => by
        convert hT (fun i => Module.finBasis ℝ (TangentSpace I x) (m (e i))) using 1
        · funext r
          simp only [c, tensor0SSpaceFiberContinuousLinearEquiv_apply_apply,
            Tensor0SSpace.domDomCongr_apply]
        · simp only [c, tensor0SSpaceFiberContinuousLinearEquiv_apply_apply,
            Tensor0SSpace.domDomCongr_apply])
  have hh := c.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hc
  convert hh using 1
  · rfl
  · funext r
    rfl
  · rfl

theorem ricciTimeCorrection_domDomCongr {s s' : ℕ} {x : M}
    (g : SmoothRiemannianMetric I M) (T : Tensor0SSpace s I x) (e : Fin s ≃ Fin s') :
    ricciTimeCorrection g (T.domDomCongr e) = (ricciTimeCorrection g T).domDomCongr e := by
  classical
  apply tensor0SSpace_ext s' x
  intro v
  simp only [ricciTimeCorrection_apply, Tensor0SSpace.domDomCongr_apply]
  calc (∑ b : Fin s', T (fun i => Function.update v b (ricciSharp g x (v b)) (e i)))
      = ∑ a : Fin s, T (fun i => Function.update v (e a) (ricciSharp g x (v (e a))) (e i)) :=
        (e.sum_comp (fun b => T (fun i => Function.update v b (ricciSharp g x (v b)) (e i)))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      exact congrArg T (Function.update_comp_eq_of_injective v e.injective a (ricciSharp g x (v (e a))))

theorem covariantTimeDerivWithin_domDomCongr {s s' : ℕ} {x : M}
    (g : ℝ → SmoothRiemannianMetric I M) (T : ℝ → Tensor0SSpace s I x)
    (Tdot : Tensor0SSpace s I x) (e : Fin s ≃ Fin s')
    (J : Set ℝ) (t : ℝ) (hJ : UniqueDiffWithinAt ℝ J t)
    (hT : ∀ v : Fin s → TangentSpace I x,
      HasDerivWithinAt (fun r => T r v) (Tdot v) J t) :
    covariantTimeDerivWithin g (fun r => (T r).domDomCongr e) J t =
      (covariantTimeDerivWithin g T J t).domDomCongr e := by
  have hd := (hasDerivWithinAt_tensor0S_domDomCongr T Tdot e J t hT).derivWithin hJ
  have he := (hasDerivWithinAt_tensor0S_of_eval T Tdot J t hT).derivWithin hJ
  calc covariantTimeDerivWithin g (fun r => (T r).domDomCongr e) J t
      = Tdot.domDomCongr e + (ricciTimeCorrection (g t) (T t)).domDomCongr e :=
        congrArg₂ (fun U V : Tensor0SSpace s' I x => U + V) hd
          (ricciTimeCorrection_domDomCongr (g t) (T t) e)
    _ = (Tdot + ricciTimeCorrection (g t) (T t)).domDomCongr e := by
      apply tensor0SSpace_ext s' x
      intro v
      simp only [add_apply, Tensor0SSpace.domDomCongr_apply]
    _ = _ := congrArg (fun U : Tensor0SSpace s I x =>
      (U + ricciTimeCorrection (g t) (T t)).domDomCongr e) he.symm

section Product

open Bundle.continuousMultilinearMap

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private theorem product_eval {s q : ℕ} {x : M}
    (A : Tensor0SSpace s I x) (B : Tensor0SSpace q I x)
    (v : Fin (s + q) → TangentSpace I x) :
    (productFun (F := E) (E := TangentSpace I) A B : Tensor0SSpace (s + q) I x) v =
      A (v ∘ Fin.castAdd q) * B (v ∘ Fin.natAdd s) := by
  exact product_fun_apply A B v

theorem ricciTimeCorrection_product {s q : ℕ} {x : M}
    (g : SmoothRiemannianMetric I M) (A : Tensor0SSpace s I x) (B : Tensor0SSpace q I x) :
    ricciTimeCorrection g (productFun (F := E) (E := TangentSpace I) A B) =
      productFun (F := E) (E := TangentSpace I) (ricciTimeCorrection g A) B +
        productFun (F := E) (E := TangentSpace I) A (ricciTimeCorrection g B) := by
  apply tensor0SSpace_ext (I := I) (s + q) x
  intro v
  have hsplit : (∑ k : Fin (s + q),
      A (Function.update v k (ricciSharp g x (v k)) ∘ Fin.castAdd q) *
        B (Function.update v k (ricciSharp g x (v k)) ∘ Fin.natAdd s)) =
          (∑ a : Fin s, A (Function.update (v ∘ Fin.castAdd q) a (ricciSharp g x (v (Fin.castAdd q a))))) *
              B (v ∘ Fin.natAdd s) + A (v ∘ Fin.castAdd q) *
          (∑ b : Fin q, B (Function.update (v ∘ Fin.natAdd s) b (ricciSharp g x (v (Fin.natAdd s b))))) := by
    rw [Fin.sum_univ_add, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro a _
      rw [Function.update_comp_eq_of_injective v (Fin.castAdd_injective s q),
        Function.update_comp_eq_of_forall_ne v _
          (fun b => Ne.symm (Fin.ext_iff.ne.mpr (by simp; omega)))]
    · apply Finset.sum_congr rfl
      intro b _
      rw [Function.update_comp_eq_of_forall_ne v _
          (fun a => Fin.ext_iff.ne.mpr (by simp; omega)),
        Function.update_comp_eq_of_injective v (Fin.natAdd_injective q s)]
  have he := ricciTimeCorrection_apply g (productFun (F := E) (E := TangentSpace I) A B) v
  have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun k _ => product_eval A B (Function.update v k (ricciSharp g x (v k))))
  have hr : (productFun (F := E) (E := TangentSpace I) (ricciTimeCorrection g A) B +
      productFun (F := E) (E := TangentSpace I) A (ricciTimeCorrection g B) : Tensor0SSpace (s + q) I x) v =
        (ricciTimeCorrection g A (v ∘ Fin.castAdd q)) * B (v ∘ Fin.natAdd s) +
          A (v ∘ Fin.castAdd q) * (ricciTimeCorrection g B (v ∘ Fin.natAdd s)) :=
    (add_apply _ _ v).trans
      (congrArg₂ (fun z w : ℝ => z + w) (product_eval (ricciTimeCorrection g A) B v)
        (product_eval A (ricciTimeCorrection g B) v))
  exact (he.trans (hs.trans hsplit)).trans ((hr.trans
    (congrArg₂ (fun z w : ℝ => z * B (v ∘ Fin.natAdd s) + A (v ∘ Fin.castAdd q) * w)
      (ricciTimeCorrection_apply g A (v ∘ Fin.castAdd q))
      (ricciTimeCorrection_apply g B (v ∘ Fin.natAdd s)))).symm)

theorem covariantTimeDerivWithin_product {s q : ℕ} {x : M}
    (g : ℝ → SmoothRiemannianMetric I M)
    (A : ℝ → Tensor0SSpace s I x) (B : ℝ → Tensor0SSpace q I x)
    (Adot : Tensor0SSpace s I x) (Bdot : Tensor0SSpace q I x)
    (J : Set ℝ) (t : ℝ) (hJ : UniqueDiffWithinAt ℝ J t)
    (hA : ∀ v : Fin s → TangentSpace I x, HasDerivWithinAt (fun r => A r v) (Adot v) J t)
    (hB : ∀ v : Fin q → TangentSpace I x, HasDerivWithinAt (fun r => B r v) (Bdot v) J t) :
    covariantTimeDerivWithin g
      (fun r => productFun (F := E) (E := TangentSpace I) (A r) (B r)) J t =
        productFun (F := E) (E := TangentSpace I) (covariantTimeDerivWithin g A J t) (B t) +
          productFun (F := E) (E := TangentSpace I) (A t) (covariantTimeDerivWithin g B J t) := by
  have ha : derivWithin A J t = Adot := (hasDerivWithinAt_tensor0S_of_eval A Adot J t hA).derivWithin hJ
  have hb : derivWithin B J t = Bdot := (hasDerivWithinAt_tensor0S_of_eval B Bdot J t hB).derivWithin hJ
  let P : ℝ → Tensor0SSpace (s + q) I x := fun r => productFun (F := E) (E := TangentSpace I) (A r) (B r)
  let Pdot : Tensor0SSpace (s + q) I x := productFun (F := E) (E := TangentSpace I) Adot (B t) +
    productFun (F := E) (E := TangentSpace I) (A t) Bdot
  have hprod : HasDerivWithinAt P Pdot J t := HasDerivWithinAt.productFun hA hB
  have hp : derivWithin P J t = Pdot := hprod.derivWithin hJ
  have hca : covariantTimeDerivWithin g A J t = Adot + ricciTimeCorrection (g t) (A t) :=
    congrArg (fun V : Tensor0SSpace s I x => V + ricciTimeCorrection (g t) (A t)) ha
  have hcb : covariantTimeDerivWithin g B J t = Bdot + ricciTimeCorrection (g t) (B t) :=
    congrArg (fun V : Tensor0SSpace q I x => V + ricciTimeCorrection (g t) (B t)) hb
  have hcp : covariantTimeDerivWithin g P J t = Pdot + ricciTimeCorrection (g t) (P t) :=
    congrArg (fun V : Tensor0SSpace (s + q) I x => V + ricciTimeCorrection (g t) (P t)) hp
  change covariantTimeDerivWithin g P J t = _
  rw [hcp, hca, hcb, ricciTimeCorrection_product]
  apply tensor0SSpace_ext (s + q) x
  intro v
  let C := ricciTimeCorrection (g t) (A t)
  let D := ricciTimeCorrection (g t) (B t)
  let va := v ∘ Fin.castAdd q
  let vb := v ∘ Fin.natAdd s
  have hv (U V : Tensor0SSpace (s + q) I x) : (U + V) v = U v + V v :=
    add_apply U V v
  let C₁ : Tensor0SSpace (s + q) I x := productFun (F := E) (E := TangentSpace I) C (B t)
  let C₂ : Tensor0SSpace (s + q) I x := productFun (F := E) (E := TangentSpace I) (A t) D
  let Q₁ : Tensor0SSpace (s + q) I x := productFun (F := E) (E := TangentSpace I) (Adot + C) (B t)
  let Q₂ : Tensor0SSpace (s + q) I x := productFun (F := E) (E := TangentSpace I) (A t) (Bdot + D)
  have hL : (Pdot + (C₁ + C₂)) v =
        (Adot va * B t vb + A t va * Bdot vb) + (C va * B t vb + A t va * D vb) :=
    (hv _ _).trans (congrArg₂ (fun z w : ℝ => z + w)
      ((hv _ _).trans (congrArg₂ (fun z w : ℝ => z + w)
        (product_eval Adot (B t) v) (product_eval (A t) Bdot v)))
      ((hv _ _).trans (congrArg₂ (fun z w : ℝ => z + w)
        (product_eval C (B t) v) (product_eval (A t) D v))))
  have hR : (Q₁ + Q₂) v =
        (Adot va + C va) * B t vb + A t va * (Bdot vb + D vb) :=
    (hv _ _).trans (congrArg₂ (fun z w : ℝ => z + w)
      ((product_eval (Adot + C) (B t) v).trans
        (congrArg (fun z : ℝ => z * B t vb) (add_apply Adot C va)))
      ((product_eval (A t) (Bdot + D) v).trans
        (congrArg (fun z : ℝ => A t va * z) (add_apply Bdot D vb))))
  exact hL.trans ((by ring :
    (Adot va * B t vb + A t va * Bdot vb) + (C va * B t vb + A t va * D vb) =
      (Adot va + C va) * B t vb + A t va * (Bdot vb + D vb)).trans hR.symm)

end Product

end DifferentialGeometry.Geometry.Metric

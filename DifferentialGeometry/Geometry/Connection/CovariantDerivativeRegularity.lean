import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import DifferentialGeometry.Geometry.Connection.ConnectionForm
import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Basic
import DifferentialGeometry.Geometry.Connection.TensorNabla.FixedChart.Models
import DifferentialGeometry.Geometry.Coordinates.Calculus.FixedBaseDerivative
import DifferentialGeometry.Geometry.Connection.TensorNabla.InducedConnection
import DifferentialGeometry.Topology.Manifold.OpenSubtype

set_option autoImplicit false

noncomputable section

open Bundle TopologicalSpace
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorLieDeriv
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]

theorem contMDiffAt_covariantDerivative [T2Space M]
    {cov : CovariantDerivative I F V} (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {n : ℕ} {sigma : Π y, V y} {x : M}
    (hsigma : ContMDiffAt I (I.prod 𝓘(ℝ, F)) (n + 1)
      (fun y => TotalSpace.mk' F y (sigma y)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] F)) n
      (fun y => TotalSpace.mk' (E →L[ℝ] F) y (cov sigma y)) x :=
  CovariantDerivative.ContMDiffCovariantDerivative.contMDiffAt hcov hsigma (by simp)


section TensorRegularity

local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

variable {U : TopologicalSpace.Opens M}

noncomputable def _root_.DifferentialGeometry.Tensor0SBundle.totalCovDerivTensor0S (s : ℕ)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (T : (x : M) → Tensor0SSpace s I x) (x : M) : Tensor0SSpace (s + 1) I x := by
  letI := tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (s + 1)
  exact (trivializationAt (Tensor0SModel (s + 1) ℝ E)
    (fun x => Tensor0SSpace (s + 1) I x) x).symm x
    (totalCovDerivTensor0SModelAt s
      (fderivWithin ℝ
        (tensor0SModelInChart (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s x T)
        (Set.range I) (extChartAt I x x))
      (connectionEndomorphismInChartL (𝕜 := ℝ) (I := I) cov x
        (extChartAt I x x))
      (tensor0SModelAt (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s x x (T x)))

theorem _root_.DifferentialGeometry.Tensor0SBundle.totalNabla0SFun_eq_totalCovDerivTensor0S (s : ℕ)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (T : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) (x : M) :
    totalNabla0SFun s cov T x = totalCovDerivTensor0S s cov (fun y => T y) x := rfl

private theorem tensor0SModelAt_apply_center_coordinates (s : ℕ) (x : M)
    (T : Tensor0SSpace s I x) (slots : Fin s → TangentSpace I x) :
    tensor0SModelAt s x x T
        (fun a => (trivializationAt E (TangentSpace I : M → Type _) x).continuousLinearMapAt
          ℝ x (slots a)) = T slots := by
  rw [tensor0SModelAt_apply]
  congr 1
  funext a
  exact (trivializationAt E (TangentSpace I : M → Type _) x).symmL_continuousLinearMapAt
    (R := ℝ)
      (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x) (slots a)

omit [FiniteDimensional ℝ E] in
private theorem mvfderiv_tangentConstInChart_eq_fderivWithin
    {f : M → ℝ} {x₀ p : M} (hp : p ∈ (chartAt H x₀).source)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p) (v : E) :
    mvfderiv (I := I) f p (tangentConstInChart (I := I) x₀ v p) =
      fderivWithin ℝ (f ∘ (extChartAt I x₀).symm)
        (Set.range I) (extChartAt I x₀ p) v := by
  let z := extChartAt I x₀ p
  have hsource : p ∈ (extChartAt I x₀).source := by
    simpa only [extChartAt_source] using hp
  have hz : z ∈ (extChartAt I x₀).target := (extChartAt I x₀).map_source hsource
  have hsymm : (extChartAt I x₀).symm z = p := (extChartAt I x₀).left_inv hsource
  have hf' : MDifferentiableWithinAt I 𝓘(ℝ, ℝ) f Set.univ
      ((extChartAt I x₀).symm z) := by
    rw [hsymm]
    exact hf.mdifferentiableWithinAt
  have huniq : UniqueMDiffWithinAt 𝓘(ℝ, E) (Set.range I) z :=
    (I.uniqueDiffOn z (extChartAt_target_subset_range x₀ hz)).uniqueMDiffWithinAt
  have hchain := mfderivWithin_comp
    (I := 𝓘(ℝ, E)) (I' := I) (I'' := 𝓘(ℝ, ℝ))
    (x := z) (g := f) (f := (extChartAt I x₀).symm)
    hf' (mdifferentiableWithinAt_extChartAt_symm (I := I) hz)
    (by intro y hy; exact Set.mem_univ _) huniq
  have hchain_apply :
      fderivWithin ℝ (f ∘ (extChartAt I x₀).symm) (Set.range I) z v =
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (f p)
          (mfderiv I 𝓘(ℝ, ℝ) f p
            (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (Set.range I) z v)) := by
    have happ := congrArg (fun L => L v) hchain
    rw [mfderivWithin_univ, hsymm] at happ
    have happ' := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f p)) happ
    calc
      fderivWithin ℝ (f ∘ (extChartAt I x₀).symm) (Set.range I) z v =
          NormedSpace.fromTangentSpace (𝕜 := ℝ) (f p)
            (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
              (f ∘ (extChartAt I x₀).symm) (Set.range I) z v) := by
                rw [mfderivWithin_eq_fderivWithin]
                rfl
      _ = _ := happ'
  have hfield : tangentConstInChart (I := I) x₀ v p =
      mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (Set.range I) z v := by
    exact congrArg (fun L => L v)
      (TangentBundle.symmL_trivializationAt (𝕜 := ℝ) (I := I) (x₀ := x₀) (x := p) hp)
  rw [DifferentialGeometry.mvfderiv_real_eq_mfderiv, hfield]
  exact hchain_apply.symm

private theorem tensor0SModelInChart_differentiableWithinAt_of_contMDiffAt_one
    (s : ℕ) (A : (y : M) → Tensor0SSpace s I y) (x : M)
    (hA : ContMDiffAt I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) 1
      (fun y => (⟨y, A y⟩ : TotalSpace (Tensor0SModel s ℝ E)
        (fun z => Tensor0SSpace s I z))) x) :
    DifferentiableWithinAt ℝ (tensor0SModelInChart s x A)
      (Set.range I) (extChartAt I x x) := by
  let := tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s
  let e := trivializationAt (Tensor0SModel s ℝ E) (fun y => Tensor0SSpace s I y) x
  have hx : x ∈ e.baseSet :=
    mem_baseSet_trivializationAt (Tensor0SModel s ℝ E) (fun y => Tensor0SSpace s I y) x
  have hcoord : ContMDiffAt I 𝓘(ℝ, Tensor0SModel s ℝ E) 1
      (fun y => (e ⟨y, A y⟩).2) x := (e.contMDiffAt_section_iff hx).mp hA
  have hsymm : ContMDiffWithinAt 𝓘(ℝ, E) I 1 (extChartAt I x).symm
      (Set.range I) (extChartAt I x x) :=
    contMDiffWithinAt_extChartAt_symm_range_self (I := I) (n := 1) x
  have hcoord' : ContMDiffAt I 𝓘(ℝ, Tensor0SModel s ℝ E) 1
      (fun y => (e ⟨y, A y⟩).2) ((extChartAt I x).symm (extChartAt I x x)) := by
    simpa only [extChartAt_to_inv] using hcoord
  have hcomp := hcoord'.comp_contMDiffWithinAt (x := extChartAt I x x) hsymm
  have hmodel : ContDiffWithinAt ℝ 1 (tensor0SModelInChart s x A)
      (Set.range I) (extChartAt I x x) := by
    change ContDiffWithinAt ℝ 1
      ((fun p : M => (e ⟨p, A p⟩).2) ∘ (extChartAt I x).symm)
      (Set.range I) (extChartAt I x x)
    exact hcomp.contDiffWithinAt
  exact hmodel.differentiableWithinAt (by norm_num)

private theorem tensor0SModelInChart_contDiffWithinAt_of_contMDiffAt
    (n s : ℕ) (A : (p : M) → Tensor0SSpace s I p) (x₀ : M)
    {y : E} (hy : y ∈ (extChartAt I x₀).target)
    (hA : ContMDiffAt I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) n
      (fun p => (⟨p, A p⟩ : TotalSpace (Tensor0SModel s ℝ E)
        (fun q => Tensor0SSpace s I q))) ((extChartAt I x₀).symm y)) :
    ContDiffWithinAt ℝ n (tensor0SModelInChart s x₀ A) (Set.range I) y := by
  let := tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s
  let e := trivializationAt (Tensor0SModel s ℝ E) (fun p => Tensor0SSpace s I p) x₀
  have hp : (extChartAt I x₀).symm y ∈ e.baseSet := by
    change (extChartAt I x₀).symm y ∈
      (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt I x₀).map_target hy
  have hcoord : ContMDiffAt I 𝓘(ℝ, Tensor0SModel s ℝ E) n
      (fun p => (e ⟨p, A p⟩).2) ((extChartAt I x₀).symm y) :=
    (e.contMDiffAt_section_iff hp).mp hA
  have hcomp := hcoord.comp_contMDiffWithinAt (x := y)
    (contMDiffWithinAt_extChartAt_symm_range (I := I) (n := n) x₀ hy)
  change ContDiffWithinAt ℝ n
    ((fun p : M => (e ⟨p, A p⟩).2) ∘ (extChartAt I x₀).symm) (Set.range I) y
  exact hcomp.contDiffWithinAt

private theorem totalCovDerivTensor0S_apply_eq_local (s : ℕ)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : (y : M) → Tensor0SSpace s I y)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (x : M) (slots : Fin s → TangentSpace I x) :
    Tensor0SBundle.totalCovDerivTensor0S s cov A x (Fin.cons (X x) slots) =
      localCovariantDerivTensor0SAt s cov X A x slots := by
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let z := extChartAt I x x
  let Xm : E := e.continuousLinearMapAt ℝ x (X x)
  let vm : Fin s → E := fun a => e.continuousLinearMapAt ℝ x (slots a)
  have hcons :
      (fun a : Fin (s + 1) => e.continuousLinearMapAt ℝ x
        ((Fin.cons (X x) slots : Fin (s + 1) → TangentSpace I x) a)) =
          Fin.cons Xm vm := by
    funext a
    cases a using Fin.cases <;> rfl
  have htotal :
      Tensor0SBundle.totalCovDerivTensor0S s cov A x (Fin.cons (X x) slots) =
        covariantDerivTensor0SModelAt s
          (fderivWithin ℝ (tensor0SModelInChart s x A) (Set.range I) z Xm)
          (connectionEndomorphismInChartL cov x z Xm)
          (tensor0SModelAt s x x (A x)) vm := by
    rw [← tensor0SModelAt_apply_center_coordinates (s + 1) x
      (Tensor0SBundle.totalCovDerivTensor0S s cov A x) (Fin.cons (X x) slots)]
    change tensor0SModelAt (s + 1) x x (Tensor0SBundle.totalCovDerivTensor0S s cov A x)
      (fun a => e.continuousLinearMapAt ℝ x
        ((Fin.cons (X x) slots : Fin (s + 1) → TangentSpace I x) a)) = _
    rw [hcons]
    unfold Tensor0SBundle.totalCovDerivTensor0S
    rw [tensor0SModelAt_trivializationAt_symm, totalCovDeriv_tensor0SModelAt_apply_cons]
  have hlocal :
      localCovariantDerivTensor0SAt s cov X A x slots =
        covariantDerivTensor0SModelAt s
          (fderivWithin ℝ (tensor0SModelInChart s x A) (Set.range I) z Xm)
          (connectionEndomorphismInChart cov
            (fun y => X y) x z)
          (tensor0SModelInChart s x A z) vm := by
    rw [← tensor0SModelAt_apply_center_coordinates s x
      (localCovariantDerivTensor0SAt s cov X A x) slots]
    unfold localCovariantDerivTensor0SAt
    rw [tensor0SModelAt_trivializationAt_symm]
    unfold covariantDerivTensor0SModelWithin
    rw [vector_field_model_pullback_within_eq_mpullback_within]
    have hX : VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm
        (fun y : M => X y) (Set.range I) z = Xm := by
      simp only [z, Xm, e, VectorField.mpullbackWithin_apply]
      rw [extChartAt_to_inv]
      rw [TangentBundle.continuousLinearMapAt_trivializationAt
        (I := I) (x₀ := x) (x := x) (mem_chart_source H x)]
      rw [mfderiv_extChartAt_self]
      exact mfderivWithin_extChartAt_symm_inverse_apply (I := I) (x := x) (X x)
    rw [hX]
  have hΓ :
      connectionEndomorphismInChartL cov x z Xm =
        connectionEndomorphismInChart cov
          (fun y => X y) x z := by
    apply ContinuousLinearMap.ext
    intro v
    exact connectionEndomorphismInChartL_apply_center_modelVector
      cov (fun y => X y) x v
  rw [htotal, hlocal, hΓ]
  rw [show z = extChartAt I x x from rfl,
    tensor0SModelInChart_center_eq_tensor0SModelAt]

theorem totalCovDerivTensor0S_apply_of_contMDiffAt (s : ℕ)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : (y : M) → Tensor0SSpace s I y)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (V : Fin s → (y : M) → TangentSpace I y) (x : M)
    (hA : ContMDiffAt I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) 1
      (fun y => (⟨y, A y⟩ : TotalSpace (Tensor0SModel s ℝ E)
        (fun z => Tensor0SSpace s I z))) x)
    (hV : ∀ a, ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1
      (fun y => (⟨y, V a y⟩ : TotalSpace E (TangentSpace I : M → Type _))) x) :
    Tensor0SBundle.totalCovDerivTensor0S s cov A x (Fin.cons (X x) (fun a => V a x)) =
      mvfderiv (I := I) (fun y => A y (fun a => V a y)) x (X x) -
        ∑ a, A x (Function.update (fun b => V b x) a
          ((cov (V a) x) (X x))) := by
  have hpair : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun y => A y (fun a => V a y)) x :=
    (TensorMultilinear.contMDiffAt_section_apply_one A hA V hV).mdifferentiableAt
      (by norm_num)
  have hmodel : DifferentiableWithinAt ℝ (tensor0SModelInChart s x A)
      (Set.range I) (extChartAt I x x) :=
    tensor0SModelInChart_differentiableWithinAt_of_contMDiffAt_one s A x hA
  rw [totalCovDerivTensor0S_apply_eq_local s cov A X x (fun a => V a x)]
  exact localCovariantDerivTensor0SAt_eval_moving cov X A V x hpair hmodel
    (fun a => (hV a).mdifferentiableAt (by norm_num))
    (fun a => tangentFieldModelInChart_differentiableWithinAt_center_of_contMDiffAt_one
      (V a) x (hV a))
    (fun a i => tangentFieldModelInChart_coord_mdiffAt_center_of_contMDiffAt_one
      (V a) x (hV a) i)


theorem tensor0SModelInChart_totalCovDerivTensor0S [T2Space M]
    (s : ℕ) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : (p : M) → Tensor0SSpace s I p) (x₀ : M)
    {y : E} (hy : y ∈ (extChartAt I x₀).target)
    (hA : ContMDiffAt I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) 1
      (fun p => (⟨p, A p⟩ : TotalSpace (Tensor0SModel s ℝ E)
        (fun q => Tensor0SSpace s I q))) ((extChartAt I x₀).symm y)) :
    tensor0SModelInChart (s + 1) x₀ (totalCovDerivTensor0S s cov A) y =
      totalCovDerivTensor0SModelAt s
        (fderivWithin ℝ (tensor0SModelInChart s x₀ A) (Set.range I) y)
        (connectionEndomorphismInChartL cov x₀ y)
        (tensor0SModelInChart s x₀ A y) := by
  classical
  let p := (extChartAt I x₀).symm y
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  have hpsource : p ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hy
  have hpchart : p ∈ (chartAt H x₀).source := by
    simpa only [extChartAt_source] using hpsource
  have hpbase : p ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using hpchart
  have hpy : extChartAt I x₀ p = y := (extChartAt I x₀).right_inv hy
  have hmodel : DifferentiableWithinAt ℝ (tensor0SModelInChart s x₀ A)
      (Set.range I) y :=
    (tensor0SModelInChart_contDiffWithinAt_of_contMDiffAt 1 s A x₀ hy hA).differentiableWithinAt
      (by norm_num)
  apply ContinuousMultilinearMap.ext
  intro slots
  let v := slots 0
  let w : Fin s → E := Fin.tail slots
  have hslots : slots = Fin.cons v w := (Fin.cons_self_tail slots).symm
  rw [hslots, totalCovDeriv_tensor0SModelAt_apply_cons,
    covariantDeriv_tensor0SModelAt_apply_slots]
  let V : Fin s → (q : M) → TangentSpace I q :=
    fun a => tangentConstInChart (I := I) x₀ (w a)
  have hV : ∀ a, ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1
      (fun q => (⟨q, V a q⟩ : TotalSpace E (TangentSpace I : M → Type _))) p := by
    intro a
    let : IsManifold I ((1 : WithTop ℕ∞) + 1) M :=
      IsManifold.of_le (n := ∞) (by simp)
    have h := tangentConstInChart_contMDiffOn_baseSet
      (𝕜 := ℝ) (I := I) (n := (1 : WithTop ℕ∞)) x₀ (w a)
    exact (h p hpbase).contMDiffAt (e.open_baseSet.mem_nhds hpbase)
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := (TangentSpace I : M → Type _))
    (n := (⊤ : ℕ∞)) p (tangentConstInChart (I := I) x₀ v p)
  have hleibniz := totalCovDerivTensor0S_apply_of_contMDiffAt s cov A X V p hA hV
  rw [hX] at hleibniz
  have hleft :
      tensor0SModelInChart (s + 1) x₀ (totalCovDerivTensor0S s cov A) y
          (Fin.cons v w) =
        totalCovDerivTensor0S s cov A p
          (Fin.cons (tangentConstInChart (I := I) x₀ v p) (fun a => V a p)) := by
    rw [tensor0SModelInChart_apply]
    congr 1
    funext a
    cases a using Fin.cases <;> rfl
  rw [hleft, hleibniz]
  have hpair : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun q => A q (fun a => V a q)) p :=
    (TensorMultilinear.contMDiffAt_section_apply_one A hA V hV).mdifferentiableAt
      (by norm_num)
  have hprincipal :
      mvfderiv (I := I) (fun q => A q (fun a => V a q)) p
          (tangentConstInChart (I := I) x₀ v p) =
        fderivWithin ℝ (tensor0SModelInChart s x₀ A) (Set.range I) y v w := by
    rw [mvfderiv_tangentConstInChart_eq_fderivWithin hpchart hpair, hpy]
    have hfun : (fun q => A q (fun a => V a q)) ∘ (extChartAt I x₀).symm =
        fun z => tensor0SModelInChart s x₀ A z w := by
      funext z
      rw [tensor0SModelInChart_apply]
      rfl
    rw [hfun]
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin s => E) ℝ w
    have hchain := L.hasFDerivAt.comp_hasFDerivWithinAt y hmodel.hasFDerivWithinAt
    have hfd := hchain.fderivWithin
      (I.uniqueDiffOn y (extChartAt_target_subset_range x₀ hy))
    exact congrArg (fun D : E →L[ℝ] ℝ => D v) hfd
  rw [hprincipal]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  rw [tensor0SModelInChart_apply]
  congr 1
  funext b
  by_cases hb : b = a
  · subst b
    simp only [Function.update_self]
    rw [connectionEndomorphismInChartL_apply_of_mem
      cov x₀ hy]
    exact (e.symmL_continuousLinearMapAt (R := ℝ) hpbase
      ((cov (V a) p)
        (tangentConstInChart (I := I) x₀ v p))).symm
  · simp only [Function.update_of_ne hb]
    rfl


private theorem tensor0S_contMDiffAt_iff_contDiffWithinAt_model_general
    (n s : ℕ) (A : (p : M) → Tensor0SSpace s I p) (x : M) :
    ContMDiffAt I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) n
        (fun p => (⟨p, A p⟩ : TotalSpace (Tensor0SModel s ℝ E)
          (fun q => Tensor0SSpace s I q))) x ↔
      ContDiffWithinAt ℝ n (tensor0SModelInChart s x A)
        (Set.range I) (extChartAt I x x) := by
  let := tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s
  let e := trivializationAt (Tensor0SModel s ℝ E) (fun p => Tensor0SSpace s I p) x
  have hx : x ∈ e.baseSet :=
    mem_baseSet_trivializationAt (Tensor0SModel s ℝ E) (fun p => Tensor0SSpace s I p) x
  rw [e.contMDiffAt_section_iff hx, contMDiffAt_iff_source,
    contMDiffWithinAt_iff_contDiffWithinAt]
  rfl

private theorem connectionEndomorphismInChartL_contDiffWithinAt_general
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞)
    (x₀ : M) {y : E} (hy : y ∈ (extChartAt I x₀).target) :
    ContDiffWithinAt ℝ ∞ (connectionEndomorphismInChartL cov x₀)
      (Set.range I) y := by
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) M :=
    IsManifold.of_le (n := ∞) (by simp)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1 + 1) M :=
    IsManifold.of_le (n := ∞) (by simp)
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  have hp : (extChartAt I x₀).symm y ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt I x₀).map_target hy
  refine contDiffWithinAt_clm_apply.mpr fun u => ?_
  refine contDiffWithinAt_clm_apply.mpr fun v => ?_
  let σ : (p : M) → TangentSpace I p := tangentConstInChart (I := I) x₀ v
  let X : (p : M) → TangentSpace I p := tangentConstInChart (I := I) x₀ u
  let W : (p : M) → TangentSpace I p := fun p => (cov σ p) (X p)
  have hσ : ContMDiffOn I (I.prod 𝓘(ℝ, E)) (∞ + 1)
      (fun p => (⟨p, σ p⟩ : TotalSpace E (TangentSpace I : M → Type _)))
      e.baseSet := by
    simpa only [e, σ] using
      (tangentConstInChart_contMDiffOn_baseSet (I := I) (n := ∞ + 1) x₀ v)
  have hX : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun p => (⟨p, X p⟩ : TotalSpace E (TangentSpace I : M → Type _)))
      e.baseSet := by
    simpa only [e, X] using
      (tangentConstInChart_contMDiffOn_baseSet (I := I) (n := ∞) x₀ u)
  have hcovσ : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p => (⟨p, cov σ p⟩ : TotalSpace (E →L[ℝ] E)
        (fun q => TangentSpace I q →L[ℝ] TangentSpace I q))) e.baseSet :=
    (hcov e.open_baseSet).contMDiff hσ
  have hW : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun p => (⟨p, W p⟩ : TotalSpace E (TangentSpace I : M → Type _)))
      ((extChartAt I x₀).symm y) :=
    (hcovσ.clm_bundle_apply hX).contMDiffAt (e.open_baseSet.mem_nhds hp)
  have hcoord : ContMDiffAt I 𝓘(ℝ, E) ∞
      (fun p => (e ⟨p, W p⟩).2) ((extChartAt I x₀).symm y) :=
    (e.contMDiffAt_section_iff hp).mp hW
  have hcomp := hcoord.comp_contMDiffWithinAt (x := y)
    (contMDiffWithinAt_extChartAt_symm_range (I := I) (n := ∞) x₀ hy)
  have heq : ∀ z ∈ (extChartAt I x₀).target,
      connectionEndomorphismInChartL cov x₀ z u v =
        (e ⟨(extChartAt I x₀).symm z, W ((extChartAt I x₀).symm z)⟩).2 := by
    intro z hz
    have hpz : (extChartAt I x₀).symm z ∈ e.baseSet := by
      simpa only [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        (extChartAt I x₀).map_target hz
    rw [connectionEndomorphismInChartL_apply_of_mem cov x₀ hz]
    exact e.continuousLinearMapAt_apply_of_mem ℝ hpz _
  apply hcomp.contDiffWithinAt.congr_of_eventuallyEq ?_ (heq y hy)
  filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem hy] with z hz
  exact heq z hz

private theorem contDiffWithinAt_totalCovDerivTensor0SModelAt_general
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : ℕ) {n : WithTop ℕ∞} {S : Set F} {x : F}
    {D : F → E →L[ℝ] Tensor0SModel s ℝ E}
    {Γ : F → E →L[ℝ] E →L[ℝ] E} {A : F → Tensor0SModel s ℝ E}
    (hD : ContDiffWithinAt ℝ n D S x)
    (hΓ : ContDiffWithinAt ℝ n Γ S x)
    (hA : ContDiffWithinAt ℝ n A S x) :
    ContDiffWithinAt ℝ n (fun y => totalCovDerivTensor0SModelAt s (D y) (Γ y) (A y))
      S x := by
  let c : Tensor0SModel (s + 1) ℝ E ≃L[ℝ] (E →L[ℝ] Tensor0SModel s ℝ E) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (s + 1) => E) ℝ).toContinuousLinearEquiv
  have hcurried : ContDiffWithinAt ℝ n
      (fun y => c (totalCovDerivTensor0SModelAt s (D y) (Γ y) (A y))) S x := by
    refine contDiffWithinAt_clm_apply.mpr fun v => ?_
    change ContDiffWithinAt ℝ n
      (fun y => covariantDerivTensor0SModelAt s (D y v) (Γ y v) (A y)) S x
    have hcorrection := (hΓ.clm_apply (contDiffWithinAt_const (c := v))).continuousLinearMap_comp
      (lieDerivCorrectionOpL (𝕜 := ℝ) (E := E) s)
    simpa only [Function.comp_apply, covariantDerivTensor0SModelAt, lieDeriv_correctionOpL_apply,
      lieDeriv_correctionL_apply] using
      (hD.clm_apply (contDiffWithinAt_const (c := v))).sub (hcorrection.clm_apply hA)
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
    c.symm.contDiff.comp_contDiffWithinAt hcurried

theorem contMDiffAt_totalCovDerivTensor0S [T2Space M]
    (s : ℕ) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞)
    (n : ℕ) (A : (p : M) → Tensor0SSpace s I p) (x : M)
    (hA : ContMDiffAt I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) (n + 1)
      (fun p => (⟨p, A p⟩ : TotalSpace (Tensor0SModel s ℝ E)
        (fun q => Tensor0SSpace s I q))) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, Tensor0SModel (s + 1) ℝ E)) n
      (fun p => (⟨p, totalCovDerivTensor0S s cov A p⟩ :
        TotalSpace (Tensor0SModel (s + 1) ℝ E)
          (fun q => Tensor0SSpace (s + 1) I q))) x := by
  have hmodel := (tensor0S_contMDiffAt_iff_contDiffWithinAt_model_general (n + 1) s A x).mp hA
  have hΓ : ContDiffWithinAt ℝ n
      (connectionEndomorphismInChartL cov x)
      (Set.range I) (extChartAt I x x) :=
    (connectionEndomorphismInChartL_contDiffWithinAt_general cov hcov x
      (mem_extChartAt_target (I := I) x)).of_le (by simp)
  have hD : ContDiffWithinAt ℝ n
      (fderivWithin ℝ (tensor0SModelInChart s x A) (Set.range I))
      (Set.range I) (extChartAt I x x) :=
    hmodel.fderivWithin_right I.uniqueDiffOn (by simp)
      (extChartAt_target_subset_range x (mem_extChartAt_target (I := I) x))
  have hformula := contDiffWithinAt_totalCovDerivTensor0SModelAt_general s hD hΓ
    (hmodel.of_le (by exact_mod_cast Nat.le_succ n))
  have hAone : ContMDiffAt I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) 1
      (fun p => (⟨p, A p⟩ : TotalSpace (Tensor0SModel s ℝ E)
        (fun q => Tensor0SSpace s I q))) x :=
    hA.of_le (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n)))
  have hnear := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by norm_num)).mp hAone
  have hnear' : ∀ᶠ y in 𝓝[Set.range I] (extChartAt I x x),
      ContMDiffAt I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) 1
        (fun p => (⟨p, A p⟩ : TotalSpace (Tensor0SModel s ℝ E)
          (fun q => Tensor0SSpace s I q))) ((extChartAt I x).symm y) := by
    have h := ((continuousAt_extChartAt_symm (I := I) x).continuousWithinAt
      (s := Set.range I)).tendsto
    apply h.eventually
    simpa only [extChartAt_to_inv] using hnear
  apply (tensor0S_contMDiffAt_iff_contDiffWithinAt_model_general n (s + 1)
    (totalCovDerivTensor0S s cov A) x).mpr
  apply hformula.congr_of_eventuallyEq
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x, hnear'] with y hy hAy
    exact tensor0SModelInChart_totalCovDerivTensor0S s cov A x hy hAy
  · apply tensor0SModelInChart_totalCovDerivTensor0S s cov A x
      (mem_extChartAt_target (I := I) x)
    simpa only [extChartAt_to_inv] using hAone


end TensorRegularity

end DifferentialGeometry.Geometry.Connection

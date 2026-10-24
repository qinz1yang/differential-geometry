import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.Basic
import DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.Realization
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Realization
import DifferentialGeometry.Geometry.TensorField.PositiveSemidefinite
import DifferentialGeometry.Analysis.LinearAlgebra.BilinearForm.PositiveSemidefinite
import DifferentialGeometry.Geometry.Connection.TensorNabla.QuadraticForm

open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.RicciFlow

noncomputable section

open Bundle DifferentialGeometry.Tensor0SBundle Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]

structure TensorFirstNullData
    (G : Real -> SmoothRiemannianMetric I M)
    (S : TwoTensorFamily (I := I) (M := M))
    (epsilon delta t0 : Real) : Type _ where
  t1 : Real
  x1 : M
  v : TangentSpace I x1
  t1_mem : t1 ∈ Set.Ioc t0 (t0 + delta)
  v_ne_zero : v ≠ 0
  unit : (G t1).inner x1 v v = 1
  nonnegative_until :
    ∀ t, t ∈ Set.Icc t0 t1 ->
      ∀ x, TwoTensorNonnegativeAt (I := I) (M := M)
        (tensorBarrierFamily (I := I) (M := M) G S epsilon delta t0 t) x
  null :
    tensorBarrierFamily (I := I) (M := M) G S epsilon delta t0 t1 x1 v v = 0


omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] in
private theorem fin2_update_zero {x : M} (u w : TangentSpace I x) :
    Function.update (fun _ : Fin 2 => w) (0 : Fin 2) u = vec2 u w := by
  funext i
  fin_cases i <;> simp [Function.update, vec2]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] in
private theorem fin2_update_one {x : M} (u w : TangentSpace I x) :
    Function.update (vec2 u (0 : TangentSpace I x)) (1 : Fin 2) w = vec2 u w := by
  funext i
  fin_cases i <;> simp [Function.update, vec2]

private def tensor02BilinForm {x : M}
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ (fun u w => A (vec2 u w))
    (fun u v w => by
      have h := A.map_update_add (fun _ : Fin 2 => w) 0 u v
      simpa [fin2_update_zero] using h)
    (fun c u w => by
      have h := A.map_update_smul (fun _ : Fin 2 => w) 0 c u
      simpa [fin2_update_zero, smul_eq_mul] using h)
    (fun u v w => by
      have h := A.map_update_add (vec2 u (0 : TangentSpace I x)) 1 v w
      simpa [fin2_update_one] using h)
    (fun c u w => by
      have h := A.map_update_smul (vec2 u (0 : TangentSpace I x)) 1 c w
      simpa [fin2_update_one, smul_eq_mul] using h)

omit [IsManifold I 2 M] in
theorem firstNullKernel_left
    {G : Real -> SmoothRiemannianMetric I M}
    {S : TwoTensorSecFamily (I := I) (M := M)}
    {epsilon delta t0 : Real}
    (hsym :
      TwoTensorFamilySymmetricOn (I := I) (M := M)
        (twoTensorSecToFamily (I := I) (M := M) S)
        (Set.Icc t0 (t0 + delta)))
    (d : TensorFirstNullData (I := I) (M := M) G
      (twoTensorSecToFamily (I := I) (M := M) S) epsilon delta t0) :
    ∀ w : TangentSpace I d.x1,
      tensorBarrierFamily (I := I) (M := M) G
        (twoTensorSecToFamily (I := I) (M := M) S)
        epsilon delta t0 d.t1 d.x1 d.v w = 0 := by
  let Bsec : TwoTensorSecFamily (I := I) (M := M) :=
    tensorBarrierSecFamily (I := I) (M := M) G S epsilon delta t0
  let A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 d.x1 :=
    Bsec d.t1 d.x1
  have ht1_slab : d.t1 ∈ Set.Icc t0 (t0 + delta) :=
    ⟨le_of_lt d.t1_mem.1, d.t1_mem.2⟩
  have hBsym :
      TwoTensorSymmetricAt (I := I) (M := M)
        (tensorBarrierFamily (I := I) (M := M) G
          (twoTensorSecToFamily (I := I) (M := M) S)
          epsilon delta t0 d.t1) d.x1 :=
    barrierSymmAt (I := I) (M := M)
      (G := G) (S := twoTensorSecToFamily (I := I) (M := M) S)
      (epsilon := epsilon) (delta := delta) (t0 := t0)
      (t := d.t1) (x := d.x1)
      (hsym d.t1 ht1_slab d.x1)
  have hAsym :
      ∀ u w : TangentSpace I d.x1,
        eval02 (I := I) (M := M) A u w =
          eval02 (I := I) (M := M) A w u := by
    intro u w
    calc
      eval02 (I := I) (M := M) A u w =
          twoTensorSecToFamily (I := I) (M := M) Bsec d.t1 d.x1 u w := by
            exact sec_eq (I := I) (M := M) Bsec d.t1 d.x1 u w
      _ =
          tensorBarrierFamily (I := I) (M := M) G
            (twoTensorSecToFamily (I := I) (M := M) S)
            epsilon delta t0 d.t1 d.x1 u w := by
            exact tensorBarrierSec_apply (I := I) (M := M) G S epsilon delta t0
              d.t1 d.x1 u w
      _ =
          tensorBarrierFamily (I := I) (M := M) G
            (twoTensorSecToFamily (I := I) (M := M) S)
            epsilon delta t0 d.t1 d.x1 w u := hBsym u w
      _ =
          twoTensorSecToFamily (I := I) (M := M) Bsec d.t1 d.x1 w u := by
            exact (tensorBarrierSec_apply (I := I) (M := M) G S epsilon delta t0
              d.t1 d.x1 w u).symm
      _ = eval02 (I := I) (M := M) A w u := by
            exact (sec_eq (I := I) (M := M) Bsec d.t1 d.x1 w u).symm
  have hApsd : ∀ u : TangentSpace I d.x1,
      0 ≤ quad02 (I := I) (M := M) A u := by
    intro u
    have hraw := d.nonnegative_until d.t1
      ⟨le_of_lt d.t1_mem.1, le_rfl⟩ d.x1 u
    calc
      0 ≤
          tensorBarrierFamily (I := I) (M := M) G
            (twoTensorSecToFamily (I := I) (M := M) S)
            epsilon delta t0 d.t1 d.x1 u u := hraw
      _ = quad02 (I := I) (M := M) A u := by
          rw [← tensorBarrierSec_apply (I := I) (M := M) G S epsilon delta t0
            d.t1 d.x1 u u]
          exact (quad02_sec_eq (I := I) (M := M) Bsec d.t1 d.x1 u).symm
  have hAnull : quad02 (I := I) (M := M) A d.v = 0 := by
    calc
      quad02 (I := I) (M := M) A d.v =
          twoTensorSecToFamily (I := I) (M := M) Bsec d.t1 d.x1 d.v d.v :=
            quad02_sec_eq (I := I) (M := M) Bsec d.t1 d.x1 d.v
      _ =
          tensorBarrierFamily (I := I) (M := M) G
            (twoTensorSecToFamily (I := I) (M := M) S)
            epsilon delta t0 d.t1 d.x1 d.v d.v :=
            tensorBarrierSec_apply (I := I) (M := M) G S epsilon delta t0
              d.t1 d.x1 d.v d.v
      _ = 0 := d.null
  let B : LinearMap.BilinForm ℝ (TangentSpace I d.x1) := tensor02BilinForm A
  have hsymB : B.IsSymm := ⟨fun u w => hAsym u w⟩
  have hpsdB : ∀ u, 0 ≤ B u u := by
    intro u
    simpa [B, tensor02BilinForm, vec2_self_eq_const, quad02] using hApsd u
  have hkernel :=
    LinearMap.BilinForm.apply_eq_zero_of_nonneg_of_self_eq_zero
      hsymB hpsdB (by simpa [B, tensor02BilinForm, vec2_self_eq_const, quad02] using hAnull)
  intro w
  calc
    tensorBarrierFamily (I := I) (M := M) G
        (twoTensorSecToFamily (I := I) (M := M) S)
        epsilon delta t0 d.t1 d.x1 d.v w =
        twoTensorSecToFamily (I := I) (M := M) Bsec d.t1 d.x1 d.v w := by
          exact (tensorBarrierSec_apply (I := I) (M := M) G S epsilon delta t0
            d.t1 d.x1 d.v w).symm
    _ = eval02 (I := I) (M := M) A d.v w := by
          exact (sec_eq (I := I) (M := M) Bsec d.t1 d.x1 d.v w).symm
    _ = 0 := by
          change A (vec2 (I := I) d.v w) = 0
          simpa [B, tensor02BilinForm] using hkernel w

omit [IsManifold I 2 M] in
theorem firstNullKernel_right
    {G : Real -> SmoothRiemannianMetric I M}
    {S : TwoTensorSecFamily (I := I) (M := M)}
    {epsilon delta t0 : Real}
    (hsym :
      TwoTensorFamilySymmetricOn (I := I) (M := M)
        (twoTensorSecToFamily (I := I) (M := M) S)
        (Set.Icc t0 (t0 + delta)))
    (d : TensorFirstNullData (I := I) (M := M) G
      (twoTensorSecToFamily (I := I) (M := M) S) epsilon delta t0) :
    ∀ w : TangentSpace I d.x1,
      tensorBarrierFamily (I := I) (M := M) G
        (twoTensorSecToFamily (I := I) (M := M) S)
        epsilon delta t0 d.t1 d.x1 w d.v = 0 := by
  have ht1_slab : d.t1 ∈ Set.Icc t0 (t0 + delta) :=
    ⟨le_of_lt d.t1_mem.1, d.t1_mem.2⟩
  have hBsym :
      TwoTensorSymmetricAt (I := I) (M := M)
        (tensorBarrierFamily (I := I) (M := M) G
          (twoTensorSecToFamily (I := I) (M := M) S)
          epsilon delta t0 d.t1) d.x1 :=
    barrierSymmAt (I := I) (M := M)
      (G := G) (S := twoTensorSecToFamily (I := I) (M := M) S)
      (epsilon := epsilon) (delta := delta) (t0 := t0)
      (t := d.t1) (x := d.x1)
      (hsym d.t1 ht1_slab d.x1)
  intro w
  rw [hBsym w d.v]
  exact firstNullKernel_left (I := I) (M := M) hsym d w

omit [IsManifold I 2 M] in
theorem firstNullFieldKerL
    {G : Real -> SmoothRiemannianMetric I M}
    {S : TwoTensorSecFamily (I := I) (M := M)}
    {epsilon delta t0 : Real}
    (hsym :
      TwoTensorFamilySymmetricOn (I := I) (M := M)
        (twoTensorSecToFamily (I := I) (M := M) S)
        (Set.Icc t0 (t0 + delta)))
    (d : TensorFirstNullData (I := I) (M := M) G
      (twoTensorSecToFamily (I := I) (M := M) S) epsilon delta t0)
    {B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2}
    (hB :
      ∀ w : TangentSpace I d.x1,
        B d.x1 (vec2 (I := I) d.v w) =
          tensorBarrierFamily (I := I) (M := M) G
            (twoTensorSecToFamily (I := I) (M := M) S)
            epsilon delta t0 d.t1 d.x1 d.v w) :
    ∀ w : TangentSpace I d.x1,
      B d.x1 (vec2 (I := I) d.v w) = 0 := by
  intro w
  rw [hB w]
  exact firstNullKernel_left (I := I) (M := M) hsym d w

omit [IsManifold I 2 M] in
theorem firstNullFieldKerR
    {G : Real -> SmoothRiemannianMetric I M}
    {S : TwoTensorSecFamily (I := I) (M := M)}
    {epsilon delta t0 : Real}
    (hsym :
      TwoTensorFamilySymmetricOn (I := I) (M := M)
        (twoTensorSecToFamily (I := I) (M := M) S)
        (Set.Icc t0 (t0 + delta)))
    (d : TensorFirstNullData (I := I) (M := M) G
      (twoTensorSecToFamily (I := I) (M := M) S) epsilon delta t0)
    {B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2}
    (hB :
      ∀ w : TangentSpace I d.x1,
        B d.x1 (vec2 (I := I) w d.v) =
          tensorBarrierFamily (I := I) (M := M) G
            (twoTensorSecToFamily (I := I) (M := M) S)
            epsilon delta t0 d.t1 d.x1 w d.v) :
    ∀ w : TangentSpace I d.x1,
      B d.x1 (vec2 (I := I) w d.v) = 0 := by
  intro w
  rw [hB w]
  exact firstNullKernel_right (I := I) (M := M) hsym d w

private theorem deriv_nonpos_of_nonneg_left
    {phi : Real -> Real} {a b t d : Real}
    (hat : a < t) (htb : t ≤ b)
    (hnonneg : ∀ s : Real, s ∈ Set.Icc a t -> 0 ≤ phi s)
    (hzero : phi t = 0)
    (hderiv : HasDerivWithinAt phi d (Set.Ioc a b) t) :
    d ≤ 0 := by
  let m : Real := (a + t) / 2
  have ham : a < m := by
    dsimp [m]
    linarith
  have hmt : m < t := by
    dsimp [m]
    linarith
  have hsubset : Set.Icc m t ⊆ Set.Ioc a b := by
    intro y hy
    exact ⟨lt_of_lt_of_le ham hy.1, hy.2.trans htb⟩
  have hderiv_m : HasDerivWithinAt phi d (Set.Icc m t) t :=
    hderiv.mono hsubset
  have hmin : IsMinOn phi (Set.Icc m t) t := by
    intro y hy
    rw [hzero]
    exact hnonneg y ⟨(le_of_lt ham).trans hy.1, hy.2⟩
  have hlocal : IsLocalMinOn phi (Set.Icc m t) t := hmin.isLocalMinOn
  have hdir : m - t ∈ posTangentConeAt (Set.Icc m t) t := by
    have hseg : segment Real t m ⊆ Set.Icc m t := by
      rw [segment_symm, segment_eq_Icc (le_of_lt hmt)]
    exact sub_mem_posTangentConeAt_of_segment_subset hseg
  have hnonneg_deriv :
      0 ≤ (fderivWithin Real phi (Set.Icc m t) t : Real →L[Real] Real) (m - t) :=
    hlocal.fderivWithin_nonneg hdir
  have huniq :
      UniqueDiffWithinAt Real (Set.Icc m t) t :=
    (uniqueDiffOn_Icc hmt).uniqueDiffWithinAt ⟨le_of_lt hmt, le_rfl⟩
  have hderiv_eq : derivWithin phi (Set.Icc m t) t = d :=
    hderiv_m.derivWithin huniq
  have hlin :
      (fderivWithin Real phi (Set.Icc m t) t : Real →L[Real] Real) (m - t) =
        (m - t) * derivWithin phi (Set.Icc m t) t := by
    rw [← fderivWithin_derivWithin (𝕜 := Real) (f := phi)
      (s := Set.Icc m t) (x := t)]
    simpa [smul_eq_mul] using
      ((fderivWithin Real phi (Set.Icc m t) t : Real →L[Real] Real).map_smul
        (m - t) (1 : Real))
  rw [hlin, hderiv_eq] at hnonneg_deriv
  exact nonpos_of_mul_nonneg_right hnonneg_deriv (sub_neg.mpr hmt)

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] [IsManifold I 2 M] in
theorem firstNullTime_nonpos
    {G : Real -> SmoothRiemannianMetric I M}
    {S : TwoTensorFamily (I := I) (M := M)}
    {epsilon delta t0 : Real}
    (d : TensorFirstNullData (I := I) (M := M) G S epsilon delta t0)
    (timeDeriv : TensorQuadraticFormFamily (I := I) (M := M))
    (hderiv :
      ∀ t, t ∈ Set.Ioc t0 (t0 + delta) ->
        ∀ x, ∀ v : TangentSpace I x,
          HasDerivWithinAt
            (fun s : Real =>
              tensorBarrierFamily (I := I) (M := M) G S epsilon delta t0
                s x v v)
            (timeDeriv t x v) (Set.Ioc t0 (t0 + delta)) t) :
    timeDeriv d.t1 d.x1 d.v ≤ 0 := by
  exact deriv_nonpos_of_nonneg_left
    (a := t0) (b := t0 + delta) (t := d.t1)
    (d := timeDeriv d.t1 d.x1 d.v)
    d.t1_mem.1 d.t1_mem.2
    (fun s hs => d.nonnegative_until s hs d.x1 d.v)
    d.null
    (hderiv d.t1 d.t1_mem d.x1 d.v)

theorem nablaEval_extDeriv
    {cov : CovariantDerivative I E (TangentSpace I : M -> Type _)}
    {B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2}
    {nablaB : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 3}
    (hreal :
      TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov B nablaB)
    (Y : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (V : Fin 2 ->
      ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    {x : M} {v : TangentSpace I x}
    (hV : ∀ q : Fin 2, V q x = v)
    (hcovV :
      ∀ q : Fin 2, ((cov (fun p : M => V q p) x) (Y x)) = 0) :
    nablaB x (Fin.cons (Y x) (vec2 (I := I) v v)) =
      mvfderiv (I := I) (fun p : M => B p (fun q : Fin 2 => V q p))
        x (Y x) := by
  have hslots : (fun q : Fin 2 => V q x) = vec2 (I := I) v v := by
    funext q
    rw [hV q]
    fin_cases q <;> simp [vec2, DifferentialGeometry.Geometry.Curvature.vec2]
  have h :=
    TotalNabla0SRealizes.eval_smooth_slots (I := I)
      hreal Y V x
  rw [hslots] at h
  rw [h]
  have hsum :
      (∑ a : Fin 2,
        B x
          (Function.update (vec2 (I := I) v v) a
            ((cov (fun p : M => V a p) x) (Y x)))) = 0 := by
    apply Finset.sum_eq_zero
    intro a _ha
    rw [hcovV a]
    exact (B x).map_update_zero (vec2 (I := I) v v) a
  rw [hsum]
  simp

theorem nabla2Eval_extDeriv
    {cov : CovariantDerivative I E (TangentSpace I : M -> Type _)}
    {nablaB : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 3}
    {nabla2B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4}
    (hreal :
      TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        3 cov nablaB nabla2B)
    (X Y : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (V : Fin 2 ->
      ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    {x : M} {v : TangentSpace I x}
    (hV : ∀ q : Fin 2, V q x = v)
    (hcovY : ((cov (fun p : M => Y p) x) (X x)) = 0)
    (hcovV :
      ∀ q : Fin 2, ((cov (fun p : M => V q p) x) (X x)) = 0) :
    nabla2B x (Fin.cons (X x) (Fin.cons (Y x) (vec2 (I := I) v v))) =
      mvfderiv (I := I)
        (fun p : M => nablaB p (Fin.cons (Y p) (fun q : Fin 2 => V q p)))
        x (X x) := by
  exact DifferentialGeometry.Geometry.Connection.nabla2_eval_eq_deriv_of_parallel_slots
    hreal X Y V hV hcovY hcovV


private theorem nabla2Eval_extDeriv_oneSec_hess
    [T2Space M]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    [ContMDiffVectorBundle (∞ : WithTop ℕ∞) E (TangentSpace I : M -> Type _) I]
    {cov : CovariantDerivative I E (TangentSpace I : M -> Type _)}
    {B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2}
    {nablaB : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 3}
    {nabla2B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4}
    (hreal1 :
      TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov B nablaB)
    (hreal2 :
      TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        3 cov nablaB nabla2B)
    (X Y V : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    {x : M} {v : TangentSpace I x}
    (hV : V x = v)
    (hcovVX : ((cov (fun p : M => V p) x) (X x)) = 0)
    (hcovVY : ((cov (fun p : M => V p) x) (Y x)) = 0)
    (hA_at :
      ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, ((cov (fun q : M => V q) p) (Y p))⟩ :
            TotalSpace E (TangentSpace I : M -> Type _))) x)
    (hkerL : ∀ w : TangentSpace I x, B x (vec2 (I := I) v w) = 0)
    (hkerR : ∀ w : TangentSpace I x, B x (vec2 (I := I) w v) = 0)
    (hdphi :
      MDifferentiableAt I 𝓘(Real, Real)
        (fun p : M =>
          mvfderiv (I := I)
            (fun q : M => B q (vec2 (I := I) (V q) (V q))) p (Y p)) x) :
    nabla2B x (Fin.cons (X x) (Fin.cons (Y x) (vec2 (I := I) v v))) =
      mvfderiv (I := I)
        (fun p : M =>
          mvfderiv (I := I)
            (fun q : M => B q (vec2 (I := I) (V q) (V q))) p (Y p))
        x (X x) -
      mvfderiv (I := I)
        (fun p : M => B p (vec2 (I := I) (V p) (V p))) x
        ((cov (fun p : M => Y p) x) (X x)) := by
  exact DifferentialGeometry.Geometry.Connection.nabla2_eval_self_eq_iterated_deriv_sub_correction
    hreal1 hreal2 X Y V hV hcovVX hcovVY hA_at hkerL hkerR hdphi


private theorem nabla2Eval_hess
    [T2Space M]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    [ContMDiffVectorBundle (∞ : WithTop ℕ∞) E (TangentSpace I : M -> Type _) I]
    {cov : CovariantDerivative I E (TangentSpace I : M -> Type _)}
    {B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2}
    {nablaB : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 3}
    {nabla2B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4}
    {du : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1}
    {Hess : (y : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 y}
    (hreal1 :
      TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov B nablaB)
    (hreal2 :
      TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        3 cov nablaB nabla2B)
    (X Y V : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    {x : M} {v : TangentSpace I x}
    (hV : V x = v)
    (hcovVX : ((cov (fun p : M => V p) x) (X x)) = 0)
    (hcovVY : ((cov (fun p : M => V p) x) (Y x)) = 0)
    (hA_at :
      ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, ((cov (fun q : M => V q) p) (Y p))⟩ :
            TotalSpace E (TangentSpace I : M -> Type _))) x)
    (hkerL : ∀ w : TangentSpace I x, B x (vec2 (I := I) v w) = 0)
    (hkerR : ∀ w : TangentSpace I x, B x (vec2 (I := I) w v) = 0)
    (hdu :
      DuFieldRealizes (I := I)
        (fun p : M => B p (vec2 (I := I) (V p) (V p))) du)
    (hHess :
      HessianRealizesNablaDuAt (I := I) cov du Hess x)
    (hdphi :
      MDifferentiableAt I 𝓘(Real, Real)
        (fun p : M =>
          mvfderiv (I := I)
            (fun q : M => B q (vec2 (I := I) (V q) (V q))) p (Y p)) x) :
    nabla2B x (Fin.cons (X x) (Fin.cons (Y x) (vec2 (I := I) v v))) =
      Hess x (vec2 (I := I) (X x) (Y x)) := by
  exact DifferentialGeometry.Geometry.Connection.nabla2_eval_self_eq_hessian_at
    hreal1 hreal2 X Y V hV hcovVX hcovVY hA_at hkerL hkerR hdu hHess hdphi


theorem nabla2Eval_hess_slots
    [T2Space M]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    [ContMDiffVectorBundle (∞ : WithTop ℕ∞) E (TangentSpace I : M -> Type _) I]
    {cov : CovariantDerivative I E (TangentSpace I : M -> Type _)}
    {B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2}
    {nablaB : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 3}
    {nabla2B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4}
    {du : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1}
    {Hess : (y : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 y}
    (hreal1 :
      TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov B nablaB)
    (hreal2 :
      TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        3 cov nablaB nabla2B)
    (V : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    {x : M} {v : TangentSpace I x}
    (hV : V x = v)
    (hcovV :
      ∀ W : ContMDiffSection I E (∞ : WithTop ℕ∞)
          (TangentSpace I : M -> Type _),
        ((cov (fun p : M => V p) x) (W x)) = 0)
    (hkerL : ∀ w : TangentSpace I x, B x (vec2 (I := I) v w) = 0)
    (hkerR : ∀ w : TangentSpace I x, B x (vec2 (I := I) w v) = 0)
    (hdu :
      DuFieldRealizes (I := I)
        (fun p : M => B p (vec2 (I := I) (V p) (V p))) du)
    (hHess :
      HessianRealizesNablaDuAt (I := I) cov du Hess x)
    (hAreg :
      ∀ Y : ContMDiffSection I E (∞ : WithTop ℕ∞)
          (TangentSpace I : M -> Type _),
        ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
          (fun p : M =>
            (⟨p, ((cov (fun q : M => V q) p) (Y p))⟩ :
              TotalSpace E (TangentSpace I : M -> Type _))) x) :
    ∀ U W : TangentSpace I x,
      nabla2B x (metricTraceInput (I := I) U W (vec2 (I := I) v v)) =
        Hess x (vec2 (I := I) U W) := by
  exact DifferentialGeometry.Geometry.Connection.nabla2_eval_self_eq_hessian
    hreal1 hreal2 V hV hcovV hkerL hkerR hdu hHess hAreg


theorem nablaEval_zero
    {cov : CovariantDerivative I E (TangentSpace I : M -> Type _)}
    {B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2}
    {nablaB : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 3}
    (hreal :
      TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov B nablaB)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (V : Fin 2 ->
      ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    {x : M} {v : TangentSpace I x}
    (hV : ∀ q : Fin 2, V q x = v)
    (hphi :
      mvfderiv (I := I) (fun p : M => B p (fun q : Fin 2 => V q p))
        x (X x) = 0)
    (hcovV :
      ∀ q : Fin 2, ((cov (fun p : M => V q p) x) (X x)) = 0) :
    nablaB x (Fin.cons (X x) (vec2 (I := I) v v)) = 0 := by
  rw [nablaEval_extDeriv (I := I) (M := M) hreal X V hV hcovV]
  exact hphi

omit [IsManifold I 2 M] in
theorem firstNullLocalMin
    {G : Real -> SmoothRiemannianMetric I M}
    {S : TwoTensorFamily (I := I) (M := M)}
    {epsilon delta t0 : Real}
    (d : TensorFirstNullData (I := I) (M := M) G S epsilon delta t0)
    {B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2}
    (V : Fin 2 ->
      ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (hV : ∀ q : Fin 2, V q d.x1 = d.v)
    (hB :
      ∀ p : M,
        B p (fun q : Fin 2 => V q p) =
          tensorBarrierFamily (I := I) (M := M) G S epsilon delta t0
            d.t1 p (V 0 p) (V 0 p)) :
    IsLocalMin (fun p : M => B p (fun q : Fin 2 => V q p)) d.x1 := by
  unfold IsLocalMin IsMinFilter
  filter_upwards [] with p
  have hbase :
      B d.x1 (fun q : Fin 2 => V q d.x1) = 0 := by
    rw [hB d.x1, hV 0]
    exact d.null
  have hp :
      0 ≤ B p (fun q : Fin 2 => V q p) := by
    rw [hB p]
    exact d.nonnegative_until d.t1
      ⟨le_of_lt d.t1_mem.1, le_rfl⟩ p (V 0 p)
  rw [hbase]
  exact hp

end

end DifferentialGeometry.RicciFlow

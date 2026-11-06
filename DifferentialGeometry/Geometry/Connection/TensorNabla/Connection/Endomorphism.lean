module

public import DifferentialGeometry.Geometry.Coordinates.Connection.ChristoffelFormula

@[expose] public section

namespace DifferentialGeometry
namespace TensorLieDeriv

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap VectorField Filter
    DifferentialGeometry.Tensor0SBundle Function
open scoped Manifold Topology Bundle ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable (n : WithTop ℕ∞ := ⊤) [IsManifold I n M]
variable {x x₀ : M} {s : Set M}

variable [CompleteSpace 𝕜]

private theorem contDiffWithinAt_clm_of_apply
    {D F : Type*} [NormedAddCommGroup D] [NormedSpace 𝕜 D]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : WithTop ℕ∞} {Γ : D → E →L[𝕜] F} {u : Set D} {y : D}
    (hΓ : ∀ v : E, ContDiffWithinAt 𝕜 n (fun z => Γ z v) u y) :
    ContDiffWithinAt 𝕜 n Γ u y := by
  classical
  let d := Module.finrank 𝕜 E
  have hd : d = Module.finrank 𝕜 (Fin d → 𝕜) :=
    (Module.finrank_fin_fun (R := 𝕜) (n := d)).symm
  let e₁ : E ≃L[𝕜] (Fin d → 𝕜) := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ : (E →L[𝕜] F) ≃L[𝕜] (Fin d → F) :=
    (e₁.arrowCongr (ContinuousLinearEquiv.refl 𝕜 F)).trans
      (ContinuousLinearEquiv.piRing (Fin d))
  rw [← id_comp Γ, ← e₂.symm_comp_self]
  refine e₂.symm.contDiff.comp_contDiffWithinAt ?_
  refine contDiffWithinAt_pi.mpr fun i => ?_
  apply ContDiffWithinAt.congr_of_eventuallyEq
    (hΓ (e₁.symm (Pi.single i (1 : 𝕜))))
  · exact Filter.Eventually.of_forall fun z => by
      simp [e₁, e₂, ContinuousLinearEquiv.piRing]
  · simp [e₁, e₂, ContinuousLinearEquiv.piRing]

section ConnectionEndomorphism

variable [IsManifold I 2 M]

omit [FiniteDimensional 𝕜 E] [CompleteSpace 𝕜] in
private theorem covariantDerivative_finset_sum
    {ι : Type*} (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (t : Finset ι) (σ : ι → (x : M) → TangentSpace I x)
    {x : M} (v : TangentSpace I x)
    (hσ : ∀ i, MDiffAt (T% (σ i)) x) :
    (cov (t.sum σ) x) v = t.sum (fun i => (cov (σ i) x) v) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simp [cov.isCovariantDerivativeOnUniv.zero]
  | insert i t hit ih =>
      have hσi : MDiffAt (T% (σ i)) x := hσ i
      have hsum : MDiffAt (T% (t.sum σ)) x := by
        have hsum_raw := MDifferentiableAt.sum_section (s := t) (t := σ)
          (fun i _ => hσ i)
        simpa using hsum_raw
      calc
        (cov ((insert i t).sum σ) x) v
            = (cov (σ i + t.sum σ) x) v := by
              simp [Finset.sum_insert, hit]
        _ = ((cov (σ i) x + cov (t.sum σ) x) v) := by
              rw [cov.isCovariantDerivativeOnUniv.add hσi hsum]
        _ = (cov (σ i) x) v + (cov (t.sum σ) x) v := by
              simp
        _ = (insert i t).sum (fun j => (cov (σ j) x) v) := by
              rw [ih]
              simp [Finset.sum_insert, hit]

omit [FiniteDimensional 𝕜 E] [CompleteSpace 𝕜] in
omit [IsManifold I n M] in
lemma covariantDerivative_tangentConst_apply_contMDiffOn_baseSet
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov n)
    (X : ContMDiffSection I E n (TangentSpace I : M → Type _))
    (x₀ : M) (v : E) [IsManifold I (n + 1 + 1) M] :
    CMDiff[(trivializationAt E (TangentSpace I) x₀).baseSet] n
      (T% (fun p : M =>
        (cov (tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ v) p) (X p))) := by
  let e := trivializationAt E (TangentSpace I) x₀
  have hσ :
      CMDiff[e.baseSet] (n + 1)
        (T% (tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ v :
          (p : M) → TangentSpace I p)) := by
    simpa [e] using
      (tangentConstInChart_contMDiffOn_baseSet (𝕜 := 𝕜) (I := I) (M := M)
        (n := n + 1) x₀ v)
  have hcovσ :
      ContMDiffOn I (I.prod 𝓘(𝕜, E →L[𝕜] E)) n
        (fun p : M =>
          (⟨p, cov (tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ v) p⟩ :
            TotalSpace (E →L[𝕜] E)
              (fun p : M => TangentSpace I p →L[𝕜] TangentSpace I p)))
        e.baseSet := by
    exact (hcov e.open_baseSet).contMDiff hσ
  have hX :
      CMDiff[e.baseSet] n (T% (fun p : M => X p)) :=
    X.contMDiff.contMDiffOn
  simpa [e] using hcovσ.clm_bundle_apply hX

noncomputable def connectionEndomorphismInChartL
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x₀ : M) (y : E) : E →L[𝕜] E →L[𝕜] E := by
  classical
  let e := trivializationAt E (TangentSpace I) x₀
  let p := (extChartAt I x₀).symm y
  refine LinearMap.toContinuousLinearMap ?_
  refine
    { toFun := fun X =>
        LinearMap.toContinuousLinearMap
          { toFun := fun v =>
              if y ∈ (extChartAt I x₀).target then
                e.continuousLinearMapAt 𝕜 p
                  ((cov (tangentConstInChart x₀ v) p) (e.symmL 𝕜 p X))
              else
                0
            map_add' := ?_
            map_smul' := ?_ }
      map_add' := ?_
      map_smul' := ?_ }
  · intro v w
    by_cases hy : y ∈ (extChartAt I x₀).target
    · have hp_source : p ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hy
      have hp_base : p ∈ e.baseSet := by
        simpa [e, p, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hp_source
      have hv : MDiffAt
          (T% (tangentConstInChart x₀ v : (p : M) → TangentSpace I p)) p :=
        mdifferentiableAt_tangentConstInChart_of_mem
          (x₀ := x₀) (p := p) v hp_base
      have hw : MDiffAt
          (T% (tangentConstInChart x₀ w : (p : M) → TangentSpace I p)) p :=
        mdifferentiableAt_tangentConstInChart_of_mem
          (x₀ := x₀) (p := p) w hp_base
      have hsection :
          (tangentConstInChart x₀ (v + w) : (p : M) → TangentSpace I p) =
            (tangentConstInChart x₀ v : (p : M) → TangentSpace I p) +
              tangentConstInChart x₀ w :=
        tangentConstInChart_add x₀ v w
      have hcov :
          cov ((tangentConstInChart x₀ v : (p : M) → TangentSpace I p) +
              tangentConstInChart x₀ w) p =
            cov (tangentConstInChart x₀ v) p +
              cov (tangentConstInChart x₀ w) p :=
        cov.isCovariantDerivativeOnUniv.add hv hw
      rw [ite_eq_left hy, ite_eq_left hy, ite_eq_left hy]
      rw [hsection, hcov]
      simp [map_add]
    · rw [ite_eq_right hy, ite_eq_right hy, ite_eq_right hy]
      simp
  · intro a v
    by_cases hy : y ∈ (extChartAt I x₀).target
    · have hp_source : p ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hy
      have hp_base : p ∈ e.baseSet := by
        simpa [e, p, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hp_source
      have hv : MDiffAt
          (T% (tangentConstInChart x₀ v : (p : M) → TangentSpace I p)) p :=
        mdifferentiableAt_tangentConstInChart_of_mem
          (x₀ := x₀) (p := p) v hp_base
      have hsection :
          (tangentConstInChart x₀ (a • v) : (p : M) → TangentSpace I p) =
            a • (tangentConstInChart x₀ v : (p : M) → TangentSpace I p) :=
        tangentConstInChart_smul x₀ a v
      have hcov :
          cov (a • (tangentConstInChart x₀ v : (p : M) → TangentSpace I p)) p =
            a • cov (tangentConstInChart x₀ v) p :=
        cov.isCovariantDerivativeOnUniv.smul_const a hv
      rw [ite_eq_left hy, ite_eq_left hy]
      rw [hsection, hcov]
      simp [map_smul]
    · rw [ite_eq_right hy, ite_eq_right hy]
      simp
  · intro X Y
    ext v
    change (if y ∈ (extChartAt I x₀).target then
        e.continuousLinearMapAt 𝕜 p
          ((cov (tangentConstInChart x₀ v) p) (e.symmL 𝕜 p (X + Y)))
      else 0) =
      (if y ∈ (extChartAt I x₀).target then
        e.continuousLinearMapAt 𝕜 p
          ((cov (tangentConstInChart x₀ v) p) (e.symmL 𝕜 p X))
      else 0) +
      (if y ∈ (extChartAt I x₀).target then
        e.continuousLinearMapAt 𝕜 p
          ((cov (tangentConstInChart x₀ v) p) (e.symmL 𝕜 p Y))
      else 0)
    by_cases hy : y ∈ (extChartAt I x₀).target
    · rw [ite_eq_left hy, ite_eq_left hy, ite_eq_left hy]
      simp [map_add]
    · rw [ite_eq_right hy, ite_eq_right hy, ite_eq_right hy]
      simp
  · intro a X
    ext v
    change (if y ∈ (extChartAt I x₀).target then
        e.continuousLinearMapAt 𝕜 p
          ((cov (tangentConstInChart x₀ v) p) (e.symmL 𝕜 p (a • X)))
      else 0) =
      a •
        (if y ∈ (extChartAt I x₀).target then
          e.continuousLinearMapAt 𝕜 p
            ((cov (tangentConstInChart x₀ v) p) (e.symmL 𝕜 p X))
        else 0)
    by_cases hy : y ∈ (extChartAt I x₀).target
    · rw [ite_eq_left hy, ite_eq_left hy]
      simp [map_smul]
    · rw [ite_eq_right hy, ite_eq_right hy]
      simp

lemma connectionEndomorphismInChartL_apply_of_mem
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt I x₀).target) (X v : E) :
    connectionEndomorphismInChartL (𝕜 := 𝕜) (I := I) cov x₀ y X v =
      (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt 𝕜
        ((extChartAt I x₀).symm y)
        ((cov (tangentConstInChart x₀ v)
          ((extChartAt I x₀).symm y))
          ((trivializationAt E (TangentSpace I) x₀).symmL 𝕜
            ((extChartAt I x₀).symm y) X)) := by
  classical
  change (if y ∈ (extChartAt I x₀).target then
      (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt 𝕜
        ((extChartAt I x₀).symm y)
        ((cov (tangentConstInChart x₀ v) ((extChartAt I x₀).symm y))
          ((trivializationAt E (TangentSpace I) x₀).symmL 𝕜
            ((extChartAt I x₀).symm y) X))
    else 0) =
      (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt 𝕜
        ((extChartAt I x₀).symm y)
        ((cov (tangentConstInChart x₀ v) ((extChartAt I x₀).symm y))
          ((trivializationAt E (TangentSpace I) x₀).symmL 𝕜
            ((extChartAt I x₀).symm y) X))
  rw [ite_eq_left hy]

lemma connectionEndomorphismInChartL_apply_of_notMem
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x₀ : M) {y : E}
    (hy : y ∉ (extChartAt I x₀).target) (X v : E) :
    connectionEndomorphismInChartL (𝕜 := 𝕜) (I := I) cov x₀ y X v = 0 := by
  classical
  change (if y ∈ (extChartAt I x₀).target then
      (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt 𝕜
        ((extChartAt I x₀).symm y)
        ((cov (tangentConstInChart x₀ v) ((extChartAt I x₀).symm y))
          ((trivializationAt E (TangentSpace I) x₀).symmL 𝕜
            ((extChartAt I x₀).symm y) X))
    else 0) = 0
  rw [ite_eq_right hy]

lemma connectionEndomorphismInChartL_apply_modelVector
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : (x : M) → TangentSpace I x) (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt I x₀).target) (v : E) :
    connectionEndomorphismInChartL (𝕜 := 𝕜) (I := I) cov x₀ y
        ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt 𝕜
          ((extChartAt I x₀).symm y) (X ((extChartAt I x₀).symm y))) v =
      connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov X x₀ y v := by
  rw [connectionEndomorphismInChartL_apply_of_mem (𝕜 := 𝕜) (I := I) cov x₀ hy]
  rw [connectionEndomorphismInChart_apply_of_mem (𝕜 := 𝕜) (I := I) cov X x₀ hy]
  rw [(trivializationAt E (TangentSpace I) x₀).symmL_continuousLinearMapAt
      (R := 𝕜)
      (by
        have hp_source : (extChartAt I x₀).symm y ∈ (extChartAt I x₀).source :=
          (extChartAt I x₀).map_target hy
        simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hp_source)
      (X ((extChartAt I x₀).symm y))]

lemma connectionEndomorphismInChartL_apply_center_modelVector
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : (x : M) → TangentSpace I x) (x : M) (v : E) :
    connectionEndomorphismInChartL (𝕜 := 𝕜) (I := I) cov x (extChartAt I x x)
        ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt 𝕜
          x (X x)) v =
      connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov X x
        (extChartAt I x x) v := by
  have h :=
    connectionEndomorphismInChartL_apply_modelVector
      (𝕜 := 𝕜) (I := I) cov X x (mem_extChartAt_target (I := I) x) v
  rw [extChartAt_to_inv] at h
  exact h

lemma connectionEndomorphismInChartL_apply_center
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : (x : M) → TangentSpace I x) (x : M) (v : E) :
    connectionEndomorphismInChartL (𝕜 := 𝕜) (I := I) cov x (extChartAt I x x)
        (X x) v =
      connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov X x
        (extChartAt I x x) v := by
  have h :=
    connectionEndomorphismInChartL_apply_center_modelVector
      (𝕜 := 𝕜) (I := I) cov X x v
  rw [TangentBundle.continuousLinearMapAt_trivializationAt
    (I := I) (x₀ := x) (x := x) (mem_chart_source H x)] at h
  rw [mfderiv_extChartAt_self] at h
  have hid :
      (ContinuousLinearMap.id 𝕜 (TangentSpace I x)) (X x) = X x := rfl
  exact (congrArg
    (fun w : TangentSpace I x =>
      connectionEndomorphismInChartL (𝕜 := 𝕜) (I := I) cov x
        (extChartAt I x x) w v) hid).symm.trans h


omit [IsManifold I n M] in
theorem connectionEndomorphismInChartL_congr
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M]
    (D C : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x₀ : M) (y : E)
    (hDC : ∀ σ : (p : M) → TangentSpace I p,
      MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% σ) ((extChartAt I x₀).symm y) →
        D σ ((extChartAt I x₀).symm y) = C σ ((extChartAt I x₀).symm y)) :
    connectionEndomorphismInChartL (𝕜 := ℝ) (I := I) D x₀ y =
      connectionEndomorphismInChartL (𝕜 := ℝ) (I := I) C x₀ y := by
  ext X v
  by_cases hy : y ∈ (extChartAt I x₀).target
  · rw [connectionEndomorphismInChartL_apply_of_mem D x₀ hy,
      connectionEndomorphismInChartL_apply_of_mem C x₀ hy]
    rw [hDC (tangentConstInChart x₀ v)
      (mdifferentiableAt_tangentConstInChart_of_mem v (by
        simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
          (extChartAt I x₀).map_target hy))]
  · rw [connectionEndomorphismInChartL_apply_of_notMem D x₀ hy,
      connectionEndomorphismInChartL_apply_of_notMem C x₀ hy]

theorem covariantDerivative_modelInChart_center_eq_sum
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X V : (x : M) → TangentSpace I x) (x₀ : M)
    (hV : MDiffAt (T% V) x₀)
    (hz : ∀ i : Fin (Module.finrank 𝕜 E),
      MDiffAt
        (fun p : M =>
          (Module.finBasis 𝕜 E).coord i
            (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
              (extChartAt I x₀ p))) x₀) :
    let b := Module.finBasis 𝕜 E
    let zfun : Fin (Module.finrank 𝕜 E) → M → 𝕜 :=
      fun i p =>
        b.coord i
          (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
            (extChartAt I x₀ p))
    tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀
        (fun p : M => (cov V p) (X p)) (extChartAt I x₀ x₀) =
      (∑ i : Fin (Module.finrank 𝕜 E),
        mvfderiv (I := I) (zfun i) x₀ (X x₀) • b i) +
        connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov X x₀
          (extChartAt I x₀ x₀)
          (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
            (extChartAt I x₀ x₀)) := by
  simpa using
    CovariantDerivative.local_eq_sum_mvfderiv_add_connectionEndomorphism_center
      (𝕜 := 𝕜) (I := I) cov X V x₀ hV hz

theorem covariantDerivative_modelInChart_eq_sum
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X V : (x : M) → TangentSpace I x) (x₀ p : M)
    (hp : p ∈ (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet)
    (hV : MDiffAt (T% V) p)
    (hz : ∀ i : Fin (Module.finrank 𝕜 E),
      MDiffAt
        (fun q : M =>
          (Module.finBasis 𝕜 E).coord i
            (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
              (extChartAt I x₀ q))) p) :
    let b := Module.finBasis 𝕜 E
    let zfun : Fin (Module.finrank 𝕜 E) → M → 𝕜 :=
      fun i q =>
        b.coord i
          (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
            (extChartAt I x₀ q))
    tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀
        (fun q : M => (cov V q) (X q)) (extChartAt I x₀ p) =
      (∑ i : Fin (Module.finrank 𝕜 E),
        mvfderiv (I := I) (zfun i) p (X p) • b i) +
        connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov X x₀
          (extChartAt I x₀ p)
          (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
            (extChartAt I x₀ p)) := by
  simpa using
    CovariantDerivative.local_eq_sum_mvfderiv_add_connectionEndomorphism
      (𝕜 := 𝕜) (I := I) cov X V x₀ p hp hV hz

omit [IsManifold I n M] in
lemma connectionEndomorphismInChart_apply_contDiffWithinAt
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov n)
    (X : ContMDiffSection I E n (TangentSpace I : M → Type _))
    (x₀ : M) (v : E) [IsManifold I (n + 1) M] [IsManifold I (n + 1 + 1) M] :
    ContDiffWithinAt 𝕜 n
      (fun y : E =>
        connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀ y v)
      (Set.range I) (extChartAt I x₀ x₀) := by
  let e := trivializationAt E (TangentSpace I) x₀
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := n)
  let σ : (p : M) → TangentSpace I p :=
    tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ v
  let W : (p : M) → TangentSpace I p := fun p => (cov σ p) (X p)
  have hp₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hW_on :
      CMDiff[e.baseSet] n (T% W) := by
    simpa [e, σ, W] using
      (covariantDerivative_tangentConst_apply_contMDiffOn_baseSet
        (𝕜 := 𝕜) (I := I) (M := M) (n := n) cov hcov X x₀ v)
  have hW_at : CMDiffAt n (T% W) x₀ :=
    (hW_on x₀ hp₀).contMDiffAt (e.open_baseSet.mem_nhds hp₀)
  have hcoord :
      ContMDiffAt I 𝓘(𝕜, E) n
        (fun p : M => (e ⟨p, W p⟩).2) x₀ :=
    (e.contMDiffAt_section_iff hp₀).mp hW_at
  have hsymm :
      ContMDiffWithinAt 𝓘(𝕜, E) I n (extChartAt I x₀).symm
        (Set.range I) (extChartAt I x₀ x₀) := by
    simpa using
      contMDiffWithinAt_extChartAt_symm_range_self (I := I) (n := n) x₀
  have hcenter :
      (extChartAt I x₀).symm (extChartAt I x₀ x₀) = x₀ :=
    (extChartAt I x₀).left_inv (mem_extChartAt_source (I := I) x₀)
  have hcoord_center :
      ContMDiffAt I 𝓘(𝕜, E) n
        (fun p : M => (e ⟨p, W p⟩).2)
        ((extChartAt I x₀).symm (extChartAt I x₀ x₀)) := by
    simpa [hcenter] using hcoord
  have hfixed :
      ContMDiffWithinAt 𝓘(𝕜, E) 𝓘(𝕜, E) n
        ((fun p : M => (e ⟨p, W p⟩).2) ∘ (extChartAt I x₀).symm)
        (Set.range I) (extChartAt I x₀ x₀) :=
    hcoord_center.comp_contMDiffWithinAt (x := extChartAt I x₀ x₀) hsymm
  have hmdiff : ContMDiffWithinAt 𝓘(𝕜, E) 𝓘(𝕜, E) n
      (fun y : E =>
        connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀ y v)
      (Set.range I) (extChartAt I x₀ x₀) := by
    refine hfixed.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x₀] with y hy
      have hp_source : (extChartAt I x₀).symm y ∈ (extChartAt I x₀).source :=
        (extChartAt I x₀).map_target hy
      have hp_base : (extChartAt I x₀).symm y ∈ e.baseSet := by
        simpa [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hp_source
      have hcoe :
          ⇑(e.linearMapAt 𝕜 ((extChartAt I x₀).symm y)) =
            fun z => (e ⟨(extChartAt I x₀).symm y, z⟩).2 :=
        e.coe_linearMapAt_of_mem (R := 𝕜) hp_base
      rw [connectionEndomorphismInChart_apply_of_mem
        (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀ hy v]
      rw [Bundle.Trivialization.continuousLinearMapAt_apply]
      change (e.linearMapAt 𝕜 ((extChartAt I x₀).symm y))
          (W ((extChartAt I x₀).symm y)) =
        (e ⟨(extChartAt I x₀).symm y, W ((extChartAt I x₀).symm y)⟩).2
      rw [hcoe]
    · have hy : extChartAt I x₀ x₀ ∈ (extChartAt I x₀).target :=
        mem_extChartAt_target (I := I) x₀
      have hp_source :
          (extChartAt I x₀).symm (extChartAt I x₀ x₀) ∈ (extChartAt I x₀).source :=
        (extChartAt I x₀).map_target hy
      have hp_base : (extChartAt I x₀).symm (extChartAt I x₀ x₀) ∈ e.baseSet := by
        simp [e, TangentBundle.trivializationAt_baseSet] at hp_source ⊢
      have hcoe :
          ⇑(e.linearMapAt 𝕜 ((extChartAt I x₀).symm (extChartAt I x₀ x₀))) =
            fun z => (e ⟨(extChartAt I x₀).symm (extChartAt I x₀ x₀), z⟩).2 :=
        e.coe_linearMapAt_of_mem (R := 𝕜) hp_base
      rw [connectionEndomorphismInChart_apply_of_mem
        (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀ hy v]
      rw [Bundle.Trivialization.continuousLinearMapAt_apply]
      change (e.linearMapAt 𝕜 ((extChartAt I x₀).symm (extChartAt I x₀ x₀)))
          (W ((extChartAt I x₀).symm (extChartAt I x₀ x₀))) =
        (e ⟨(extChartAt I x₀).symm (extChartAt I x₀ x₀),
          W ((extChartAt I x₀).symm (extChartAt I x₀ x₀))⟩).2
      rw [hcoe]
  exact hmdiff.contDiffWithinAt

omit [IsManifold I n M] in
lemma connectionEndomorphismInChart_contDiffWithinAt
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov n)
    (X : ContMDiffSection I E n (TangentSpace I : M → Type _))
    (x₀ : M) [IsManifold I (n + 1) M] [IsManifold I (n + 1 + 1) M] :
    ContDiffWithinAt 𝕜 n
      (connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov (fun x => X x) x₀)
      (Set.range I) (extChartAt I x₀ x₀) := by
  refine contDiffWithinAt_clm_of_apply (𝕜 := 𝕜) (E := E) ?_
  intro v
  exact connectionEndomorphismInChart_apply_contDiffWithinAt
    (𝕜 := 𝕜) (I := I) (M := M) (n := n) cov hcov X x₀ v

end ConnectionEndomorphism

end

end TensorLieDeriv
end DifferentialGeometry

import DifferentialGeometry.Geometry.Connection.TensorNabla.Connection.Tangent
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.Dimension.Free

set_option autoImplicit false
noncomputable section

open Bundle Set IsManifold Filter
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace CovariantDerivative

open DifferentialGeometry
open DifferentialGeometry.TensorLieDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I 2 M]

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] in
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

private theorem fderivWithin_eq_sum_basis_coord
    {F : E → E} {u : Set E} {y Xy : E}
    (hF : DifferentiableWithinAt 𝕜 F u y)
    (hu : UniqueDiffWithinAt 𝕜 u y) :
    fderivWithin 𝕜 F u y Xy =
      ∑ i : Fin (Module.finrank 𝕜 E),
        fderivWithin 𝕜
          (fun z : E => (Module.finBasis 𝕜 E).coord i (F z)) u y Xy •
          (Module.finBasis 𝕜 E) i := by
  classical
  let b : Module.Basis (Fin (Module.finrank 𝕜 E)) 𝕜 E := Module.finBasis 𝕜 E
  apply b.ext_elem
  intro i
  let L : E →L[𝕜] 𝕜 := LinearMap.toContinuousLinearMap (b.coord i)
  have hcomp :
      fderivWithin 𝕜 (fun z : E => L (F z)) u y =
        L.comp (fderivWithin 𝕜 F u y) := by
    have hlin : DifferentiableAt 𝕜 (fun w : E => L w) (F y) := L.differentiableAt
    have hcomp0 :=
      (fderivWithin_comp (x := y) (f := F)
        (g := fun w : E => L w) (s := u) (t := Set.univ)
        (by simpa using hlin.differentiableWithinAt)
        hF (by intro z hz; simp) hu)
    rw [L.fderivWithin (s := Set.univ) (x := F y) uniqueDiffWithinAt_univ] at hcomp0
    simpa [L, b, Function.comp_def] using hcomp0
  have hcoord' :
      b.coord i ((fderivWithin 𝕜 F u y) Xy) =
        fderivWithin 𝕜 (fun z : E => b.coord i (F z)) u y Xy := by
    change L ((fderivWithin 𝕜 F u y) Xy) =
      fderivWithin 𝕜 (fun z : E => L (F z)) u y Xy
    rw [hcomp]
    simp [L, LinearMap.coe_toContinuousLinearMap']
  have hcoord :
      b.repr ((fderivWithin 𝕜 F u y) Xy) i =
        fderivWithin 𝕜 (fun z : E => b.coord i (F z)) u y Xy := by
    simpa [Module.Basis.coord_apply] using hcoord'
  rw [hcoord]
  change (fderivWithin 𝕜 (fun z : E => b.coord i (F z)) u y) Xy =
    b.coord i
      (∑ j : Fin (Module.finrank 𝕜 E),
        (fderivWithin 𝕜
          (fun z : E => (Module.finBasis 𝕜 E).coord j (F z)) u y) Xy •
          (Module.finBasis 𝕜 E) j)
  rw [map_sum]
  simp only [b, Module.Basis.coord_apply, map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have hrepr :
        ((Module.finBasis 𝕜 E).repr ((Module.finBasis 𝕜 E) j)) i = 0 := by
      have hji : i ≠ j := fun h => hj h.symm
      rw [(Module.finBasis 𝕜 E).repr_self j]
      exact Finsupp.single_eq_of_ne hji
    rw [hrepr]
    simp
  · intro hi
    simp at hi

omit [CompleteSpace 𝕜] in
private theorem tangentFieldModelInChart_differentiableWithinAt_of_coord
    (V : (x : M) → TangentSpace I x) (x₀ : M)
    (hcoord : ∀ i : Fin (Module.finrank 𝕜 E),
      MDiffAt
        (fun p : M =>
          (Module.finBasis 𝕜 E).coord i
            (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
              (extChartAt I x₀ p))) x₀) :
    DifferentiableWithinAt 𝕜
      (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V)
      (Set.range I) (extChartAt I x₀ x₀) := by
  classical
  let b := Module.finBasis 𝕜 E
  let zfun : Fin (Module.finrank 𝕜 E) → M → 𝕜 :=
    fun i p => b.coord i (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
      (extChartAt I x₀ p))
  have hmodel_eq :
      tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V =ᶠ[𝓝[Set.range I]
        (extChartAt I x₀ x₀)]
        fun y : E => ∑ i : Fin (Module.finrank 𝕜 E),
          zfun i ((extChartAt I x₀).symm y) • b i := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x₀] with y hy
    have hright : extChartAt I x₀ ((extChartAt I x₀).symm y) = y :=
      (extChartAt I x₀).right_inv hy
    simp only [zfun, b]
    rw [hright]
    exact (b.sum_repr (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V y)).symm
  have hcoord_pull (i : Fin (Module.finrank 𝕜 E)) :
      DifferentiableWithinAt 𝕜
        (fun y : E => zfun i ((extChartAt I x₀).symm y))
        (Set.range I) (extChartAt I x₀ x₀) := by
    have h := (hcoord i).differentiableWithinAt_writtenInExtChartAt
    convert h using 1
    funext y
    simp [writtenInExtChartAt, zfun, b]
  have hsum_diff :
      DifferentiableWithinAt 𝕜
        (fun y : E => ∑ i : Fin (Module.finrank 𝕜 E),
          zfun i ((extChartAt I x₀).symm y) • b i)
        (Set.range I) (extChartAt I x₀ x₀) := by
    simpa using (DifferentiableWithinAt.fun_sum (u := Finset.univ)
      (A := fun i y => zfun i ((extChartAt I x₀).symm y) • b i)
      fun i _ => (hcoord_pull i).smul_const (b i))
  exact hsum_diff.congr_of_eventuallyEq hmodel_eq
    (hmodel_eq.self_of_nhdsWithin
      (extChartAt_target_subset_range x₀ (mem_extChartAt_target (I := I) x₀)))

private theorem tangentFieldModelInChart_fderivWithin_eq_sum_mvfderiv_coord
    (X V : (x : M) → TangentSpace I x) (x₀ : M)
    (hcoord : ∀ i : Fin (Module.finrank 𝕜 E),
      MDiffAt
        (fun p : M =>
          (Module.finBasis 𝕜 E).coord i
            (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
              (extChartAt I x₀ p))) x₀) :
    fderivWithin 𝕜
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V)
        (Set.range I) (extChartAt I x₀ x₀) (X x₀) =
      ∑ i : Fin (Module.finrank 𝕜 E),
        mvfderiv (I := I)
          (fun p : M =>
            (Module.finBasis 𝕜 E).coord i
              (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
                (extChartAt I x₀ p))) x₀ (X x₀) •
          (Module.finBasis 𝕜 E) i := by
  classical
  let b := Module.finBasis 𝕜 E
  let zfun : Fin (Module.finrank 𝕜 E) → M → 𝕜 :=
    fun i p => b.coord i (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
      (extChartAt I x₀ p))
  let F : E → E := tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
  have hF : DifferentiableWithinAt 𝕜 F (Set.range I) (extChartAt I x₀ x₀) :=
    tangentFieldModelInChart_differentiableWithinAt_of_coord (𝕜 := 𝕜) (I := I)
      V x₀ hcoord
  have hbasis := fderivWithin_eq_sum_basis_coord
    (𝕜 := 𝕜) (E := E) (F := F) (u := Set.range I)
    (y := extChartAt I x₀ x₀) (Xy := X x₀) hF
    (I.uniqueDiffOn (extChartAt I x₀ x₀)
      (extChartAt_target_subset_range x₀ (mem_extChartAt_target (I := I) x₀)))
  rw [hbasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  let f : M → 𝕜 := zfun i
  let φ : E → 𝕜 := fun y => b.coord i (F y)
  have heq :
      φ =ᶠ[𝓝[Set.range I] (extChartAt I x₀ x₀)]
        writtenInExtChartAt I 𝓘(𝕜, 𝕜) x₀ f := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x₀] with y hy
    have hright : extChartAt I x₀ ((extChartAt I x₀).symm y) = y :=
      (extChartAt I x₀).right_inv hy
    simp only [φ, f, zfun, b, writtenInExtChartAt, Function.comp_apply,
      ext_chart_model_space_apply]
    change b.coord i (F y) = b.coord i (F (extChartAt I x₀ ((extChartAt I x₀).symm y)))
    rw [hright]
  have hzRange : extChartAt I x₀ x₀ ∈ Set.range I :=
    extChartAt_target_subset_range x₀ (mem_extChartAt_target (I := I) x₀)
  have h := mvfderiv_apply_eq_fderivWithin_writtenInExtChartAt
    (I := I) (f := f) (x := x₀) (hcoord i) (X x₀)
  rw [tangentSpaceModelContinuousLinearEquiv_apply] at h
  rw [heq.fderivWithin_eq_of_mem hzRange, ← h]

theorem local_eq_sum_mvfderiv_add_connectionEndomorphism
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X V : (x : M) → TangentSpace I x) (x₀ p : M)
    (hp : p ∈ (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet)
    (hV : MDiffAt (T% V) p)
    (hcoord : ∀ i : Fin (Module.finrank 𝕜 E),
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
  classical
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  let b := Module.finBasis 𝕜 E
  let zfun : Fin (Module.finrank 𝕜 E) → M → 𝕜 :=
    fun i q =>
      b.coord i
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V (extChartAt I x₀ q))
  let term : Fin (Module.finrank 𝕜 E) → (q : M) → TangentSpace I q :=
    fun i => zfun i • tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i)
  have hconst_diff (i : Fin (Module.finrank 𝕜 E)) :
      MDiffAt
        (T% (tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i) :
          (q : M) → TangentSpace I q)) p :=
    mdifferentiableAt_tangentConstInChart_of_mem
      (𝕜 := 𝕜) (I := I) (x₀ := x₀) (p := p) (b i) hp
  have hterm_diff : ∀ i : Fin (Module.finrank 𝕜 E), MDiffAt (T% (term i)) p := by
    intro i
    exact (hcoord i).smul_section (hconst_diff i)
  have hsum_diff : MDiffAt (T% ((Finset.univ : Finset (Fin (Module.finrank 𝕜 E))).sum term)) p := by
    simpa using MDifferentiableAt.sum_section
      (s := (Finset.univ : Finset (Fin (Module.finrank 𝕜 E)))) (t := term)
      (fun i _ => hterm_diff i)
  have hV_ev :
      V =ᶠ[𝓝 p]
        fun q : M =>
          ∑ i : Fin (Module.finrank 𝕜 E),
            zfun i q • tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i) q := by
    simpa [zfun, b, term] using
      (tangentField_eq_sum_modelCoord_tangentConst_eventually_of_mem
        (𝕜 := 𝕜) (I := I) x₀ V hp)
  have hcov_congr :
      cov V p = cov ((Finset.univ : Finset (Fin (Module.finrank 𝕜 E))).sum term) p :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hV hsum_diff
      (by simp) (by
        filter_upwards [hV_ev] with q hq
        rw [Finset.sum_apply]
        change V q = ∑ i : Fin (Module.finrank 𝕜 E),
          zfun i q • tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i) q
        exact hq)
  have hcov_sum :
      (cov V p) (X p) =
        ∑ i : Fin (Module.finrank 𝕜 E),
          (mvfderiv (I := I) (zfun i) p (X p) •
              tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i) p +
            zfun i p •
              (cov (tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i)) p) (X p)) := by
    calc
      (cov V p) (X p)
          = (cov ((Finset.univ : Finset (Fin (Module.finrank 𝕜 E))).sum term) p)
              (X p) := by
            rw [hcov_congr]
      _ = ∑ i : Fin (Module.finrank 𝕜 E), (cov (term i) p) (X p) := by
            exact covariantDerivative_finset_sum (𝕜 := 𝕜) (I := I) cov
              (Finset.univ : Finset (Fin (Module.finrank 𝕜 E))) term (X p) hterm_diff
      _ = ∑ i : Fin (Module.finrank 𝕜 E),
            (mvfderiv (I := I) (zfun i) p (X p) •
                tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i) p +
              zfun i p •
                (cov (tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i)) p) (X p)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hleib := congr($(cov.isCovariantDerivativeOnUniv.leibniz
              (σ := tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i))
              (g := zfun i) (x := p)
              (hconst_diff i) (hcoord i)) (X p))
            simpa [term, zfun, Pi.smul_apply, add_comm] using hleib
  have hp_target : extChartAt I x₀ p ∈ (extChartAt I x₀).target := by
    have hp_source : p ∈ (extChartAt I x₀).source := by
      simpa [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hp
    exact (extChartAt I x₀).map_source hp_source
  have hleft : (extChartAt I x₀).symm (extChartAt I x₀ p) = p := by
    have hp_source : p ∈ (extChartAt I x₀).source := by
      simpa [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hp
    exact (extChartAt I x₀).left_inv hp_source
  have hconst_model (i : Fin (Module.finrank 𝕜 E)) :
      e.continuousLinearMapAt 𝕜 p
          (tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i) p) =
        b i := by
    unfold tangentConstInChart
    exact e.continuousLinearMapAt_symmL (R := 𝕜) hp (b i)
  have hΓ_basis (i : Fin (Module.finrank 𝕜 E)) :
      e.continuousLinearMapAt 𝕜 p
          ((cov (tangentConstInChart (𝕜 := 𝕜) (I := I) x₀ (b i)) p) (X p)) =
        connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov X x₀
          (extChartAt I x₀ p) (b i) := by
    rw [connectionEndomorphismInChart_apply_of_mem
      (𝕜 := 𝕜) (I := I) cov X x₀ hp_target (b i)]
    rw [hleft]
  have hcenter_model :
      tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
          (extChartAt I x₀ p) =
        e.continuousLinearMapAt 𝕜 p (V p) := by
    unfold tangentFieldModelInChart
    rw [hleft]
  have hmodel_sum :
      tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
          (extChartAt I x₀ p) =
        ∑ i : Fin (Module.finrank 𝕜 E), zfun i p • b i := by
    calc
      tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
          (extChartAt I x₀ p)
          = e.continuousLinearMapAt 𝕜 p (V p) := hcenter_model
      _ = ∑ i : Fin (Module.finrank 𝕜 E),
            b.coord i (e.continuousLinearMapAt 𝕜 p (V p)) • b i := by
            exact (b.sum_repr (e.continuousLinearMapAt 𝕜 p (V p))).symm
      _ = ∑ i : Fin (Module.finrank 𝕜 E), zfun i p • b i := by
            congr
            ext i
            rw [← hcenter_model]
  have hΓ_sum :
      connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov X x₀
          (extChartAt I x₀ p)
          (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
            (extChartAt I x₀ p)) =
        ∑ i : Fin (Module.finrank 𝕜 E),
          zfun i p •
            connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov X x₀
              (extChartAt I x₀ p) (b i) := by
    rw [hmodel_sum, map_sum]
    simp_rw [map_smul]
  dsimp only
  unfold tangentFieldModelInChart
  rw [hleft]
  change e.continuousLinearMapAt 𝕜 p ((cov V p) (X p)) =
    (∑ i : Fin (Module.finrank 𝕜 E),
      mvfderiv (I := I) (zfun i) p (X p) • b i) +
      connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov X x₀
        (extChartAt I x₀ p)
        (e.continuousLinearMapAt 𝕜 p (V p))
  rw [hcov_sum]
  rw [map_sum]
  simp_rw [map_add, map_smul, hconst_model, hΓ_basis]
  rw [Finset.sum_add_distrib]
  rw [← hcenter_model]
  rw [hΓ_sum]


theorem local_eq_sum_mvfderiv_add_connectionEndomorphism_center
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X V : (x : M) → TangentSpace I x) (x₀ : M)
    (hV : MDiffAt (T% V) x₀)
    (hcoord : ∀ i : Fin (Module.finrank 𝕜 E),
      MDiffAt
        (fun p : M =>
          (Module.finBasis 𝕜 E).coord i
            (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
              (extChartAt I x₀ p))) x₀) :
    tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀
        (fun p : M => (cov V p) (X p)) (extChartAt I x₀ x₀) =
      (∑ i : Fin (Module.finrank 𝕜 E),
        mvfderiv (I := I)
          (fun p : M =>
            (Module.finBasis 𝕜 E).coord i
              (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
                (extChartAt I x₀ p))) x₀ (X x₀) •
          (Module.finBasis 𝕜 E) i) +
        connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov X x₀
          (extChartAt I x₀ x₀)
          (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
            (extChartAt I x₀ x₀)) := by
  simpa using
    local_eq_sum_mvfderiv_add_connectionEndomorphism (𝕜 := 𝕜) (I := I)
      cov X V x₀ x₀ (FiberBundle.mem_baseSet_trivializationAt' x₀) hV hcoord

theorem local_eq_fderiv_add_connectionEndomorphism
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X V : (x : M) → TangentSpace I x) (x₀ : M)
    (hV : MDiffAt (T% V) x₀)
    (hcoord : ∀ i : Fin (Module.finrank 𝕜 E),
      MDiffAt
        (fun p : M =>
          (Module.finBasis 𝕜 E).coord i
            (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
              (extChartAt I x₀ p))) x₀) :
    tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀
        (fun p : M => (cov V p) (X p)) (extChartAt I x₀ x₀) =
      fderivWithin 𝕜
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V)
        (Set.range I) (extChartAt I x₀ x₀) (X x₀) +
      connectionEndomorphismInChart (𝕜 := 𝕜) (I := I) cov X x₀
        (extChartAt I x₀ x₀)
        (tangentFieldModelInChart (𝕜 := 𝕜) (I := I) x₀ V
          (extChartAt I x₀ x₀)) := by
  rw [local_eq_sum_mvfderiv_add_connectionEndomorphism_center (𝕜 := 𝕜) (I := I)
    cov X V x₀ hV hcoord,
    ← tangentFieldModelInChart_fderivWithin_eq_sum_mvfderiv_coord (𝕜 := 𝕜)
      (I := I) X V x₀ hcoord]

end CovariantDerivative

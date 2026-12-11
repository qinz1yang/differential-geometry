module

public import DifferentialGeometry.Geometry.Connection.AlongCurve
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Basic

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Function Filter Manifold
open scoped Topology Manifold ContDiff BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Connection

open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated
open DifferentialGeometry.Geometry.Connection.TensorNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (∞ : WithTop ℕ∞) M]


theorem tensor0SField_hasDerivAt_evalAlong {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (γ : Real → M) (V : Fin s → (r : Real) → TangentSpace I (γ r))
    (t : Real)
    (hγ : MDifferentiableAt 𝓘(Real, Real) I γ t)
    (hint : I.IsInteriorPoint (γ t))
    (hV : ∀ a, DifferentiableAt Real (chartRepAt (I := I) γ (V a) t) t) :
    HasDerivAt (fun r => A (γ r) (fun a => V a r))
      ((totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          s cov A (γ t))
        (Fin.cons ((mfderiv 𝓘(Real, Real) I γ t) (1 : Real)) (fun a => V a t)) +
        ∑ a, A (γ t)
          (Function.update (fun b => V b t) a
            (cov.derivAlongWithin γ (V a) Set.univ t))) t := by
  classical
  let : CompleteSpace E := FiniteDimensional.completeSpace Real E
  let x : M := γ t
  let e := trivializationAt E (TangentSpace I) x
  let u : Real → E := AlongCurve.chartCurve (I := I) x γ
  let Vm : Fin s → Real → E := fun a => chartRepAt (I := I) γ (V a) t
  let Am : E → TensorField.Tensor0SModel (𝕜 := Real) (E := E) s :=
    tensor0SModelInChart (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s x (fun p => A p)
  let y : E := extChartAt I x x
  let U : E := deriv u t
  let slots : Fin s → E := fun a => Vm a t
  let Γ : E →L[Real] E :=
    connectionEndomorphismInChartL (I := I) cov x y U
  have hu : DifferentiableAt Real u t := by
    have hchart : MDifferentiableAt 𝓘(Real, Real) 𝓘(Real, E)
        (fun r => extChartAt I x (γ r)) t :=
      (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H (γ t))).comp t hγ
    apply mdifferentiableAt_iff_differentiableAt.mp
    change MDifferentiableAt 𝓘(Real, Real) 𝓘(Real, E)
      (fun r => extChartAt I x (γ r)) t
    exact hchart
  have hAm : DifferentiableAt Real Am (u t) := by
    have hcd := tensor0SModelInChart_contMDiffWithinAt
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s x A
    have hmdiff := hcd.mdifferentiableWithinAt (by simp)
    have hat : MDifferentiableAt 𝓘(Real, E)
        𝓘(Real, TensorField.Tensor0SModel (𝕜 := Real) (E := E) s) Am (u t) := by
      have hmem : Set.range I ∈ 𝓝 (extChartAt I x x) :=
        range_mem_nhds_isInteriorPoint (I := I) hint
      simpa [u, x] using hmdiff.mdifferentiableAt (by simpa using hmem)
    exact mdifferentiableAt_iff_differentiableAt.mp hat
  have hmodel :
      HasDerivAt (fun r => Am (u r) (fun a => Vm a r))
        (fderiv Real Am (u t) (deriv u t) (fun a => Vm a t) +
          ∑ a, Am (u t)
            (Function.update (fun b => Vm b t) a (deriv (Vm a) t))) t
      := by
        classical
        let : CompleteSpace E := FiniteDimensional.completeSpace Real E
        have hAc := (hAm.comp t hu).hasDerivAt
        have h := hAc.hasFDerivAt.continuousMultilinearMap_apply
          (fun a => (hV a).hasDerivAt.hasFDerivAt)
        have hcomp : deriv (Am ∘ u) t =
            fderiv Real Am (u t) (deriv u t) := by
          exact fderiv_comp_deriv t hAm hu
        convert h.hasDerivAt using 1 <;>
          first
          | rfl
          | simp only [add_apply, ContinuousLinearMap.comp_apply,
              ContinuousMultilinearMap.apply_apply,
              ContinuousMultilinearMap.toContinuousLinearMap_apply,
              FunLike.coe_sum, Finset.sum_apply,
              ContinuousLinearMap.toSpanSingleton_apply, one_smul, hcomp,
              Function.comp_apply, Vm]
  have hbase : x ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  have hsrc : {r : Real | γ r ∈ e.baseSet} ∈ 𝓝 t :=
    hγ.continuousAt (e.open_baseSet.mem_nhds (by simpa [x] using hbase))
  have heval :
      (fun r => A (γ r) (fun a => V a r)) =ᶠ[𝓝 t]
        fun r => Am (u r) (fun a => Vm a r) := by
    filter_upwards [hsrc] with r hr
    rw [FixedChart.tensor0SModelInChart_apply]
    simp only [u, chartCurve_def]
    have hsource : γ r ∈ (extChartAt I x).source := by
      simpa [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hr
    rw [(extChartAt I x).left_inv hsource]
    congr 1
    funext a
    change V a r = e.symmL Real (γ r)
      (e.continuousLinearMapAt Real (γ r) (V a r))
    exact (e.symmL_continuousLinearMapAt (R := Real) hr (V a r)).symm
  refine (hmodel.congr_of_eventuallyEq heval).congr_deriv ?_
  have hy : u t = y := by
    simp only [u, y, x, chartCurve_def]
  have hUcoord : e.continuousLinearMapAt Real x
      ((mfderiv 𝓘(Real, Real) I γ t) (1 : Real)) = U := by
    have hbridge :=
      chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
        (I := I) (M := M) hγ x (mem_chart_source H (γ t))
    change e.continuousLinearMapAt Real x
        ((mfderiv 𝓘(Real, Real) I γ t) (1 : Real)) =
      (fderiv Real ((extChartAt I x) ∘ γ) t) (1 : Real)
    exact hbridge
  have hvel : tangentConstInChart (I := I) x U x =
      (mfderiv 𝓘(Real, Real) I γ t) (1 : Real) := by
    rw [← hUcoord]
    exact tangentConstInChart_self_continuousLinearMapAt
      (I := I) x ((mfderiv 𝓘(Real, Real) I γ t) (1 : Real))
  have hslot : ∀ a, tangentConstInChart (I := I) x (slots a) x = V a t := by
    intro a
    exact tangentConstInChart_self_continuousLinearMapAt (I := I) x (V a t)
  have hnabla := totalNabla0SFun_apply_tangentConstInChart
    (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    s cov A x U slots
  rw [TensorNabla.Model.covariantDeriv_tensor0SModelAt_apply_slots,
    fderivWithin_of_mem_nhds
      (range_mem_nhds_isInteriorPoint (I := I) hint)] at hnabla
  rw [← FixedChart.tensor0SModelInChart_center_eq_tensor0SModelAt] at hnabla
  rw [hvel] at hnabla
  simp_rw [hslot] at hnabla
  have hnabla' :
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          s cov A x
          (Fin.cons ((mfderiv 𝓘(Real, Real) I γ t) (1 : Real)) (fun a => V a t)) =
        fderiv Real Am y U slots -
          ∑ a, Am y (Function.update slots a (Γ (slots a))) := by
    simpa only [Am, y, Γ] using hnabla
  have hDcoord : ∀ a, e.continuousLinearMapAt Real x
      (cov.derivAlongWithin γ (V a) Set.univ t) =
        deriv (Vm a) t + Γ (slots a) := by
    intro a
    have hZ : MDifferentiableWithinAt 𝓘(Real, Real)
        (I.prod 𝓘(Real, E))
        (fun s => (⟨γ s, V a s⟩ : TangentBundle I M)) Set.univ t :=
      (mdifferentiableAt_tangentField_iff.mpr ⟨hγ, hV a⟩).mdifferentiableWithinAt
    have hcoord := cov.derivAlongWithin_coord e hbase hZ
    rw [derivWithin_univ, mfderivWithin_univ] at hcoord
    calc
      e.continuousLinearMapAt Real x
          (cov.derivAlongWithin γ (V a) Set.univ t) =
          deriv (Vm a) t +
            e.continuousLinearMapAt Real x
              ((cov (fun y => e.symmL Real y
                  (e.continuousLinearMapAt Real x (V a t))) x)
                ((mfderiv 𝓘(Real, Real) I γ t) (1 : Real))) := by
        rw [hcoord, CovariantDerivative.connectionForm_apply cov e hbase]
        rfl
      _ = deriv (Vm a) t +
          connectionEndomorphismInChartL (I := I) cov x y
            (e.continuousLinearMapAt Real x
              ((mfderiv 𝓘(Real, Real) I γ t) (1 : Real)))
            (e.continuousLinearMapAt Real x (V a t)) := by
        congr 1
        rw [connectionEndomorphismInChartL_apply_of_mem (𝕜 := Real) (I := I) cov x
          (mem_extChartAt_target (I := I) x)]
        rw [extChartAt_to_inv, e.symmL_continuousLinearMapAt (R := Real) hbase]
        rfl
      _ = deriv (Vm a) t + Γ (slots a) := by
        congr 1
        rw [show Γ (slots a) = connectionEndomorphismInChartL (I := I) cov x y U
            (slots a) from rfl]
        rw [← hUcoord]
        rfl
  have hslotD : ∀ a,
      A x (Function.update (fun b => V b t) a
          (cov.derivAlongWithin γ (V a) Set.univ t)) =
        Am y (Function.update slots a (deriv (Vm a) t + Γ (slots a))) := by
    intro a
    rw [← hDcoord a]
    rw [show Am y = tensor0SModelAt (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) s x x (A x) by
      simpa only [Am, y] using
        FixedChart.tensor0SModelInChart_center_eq_tensor0SModelAt
          (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          s x (fun p => A p)]
    rw [FixedChart.tensor0SModelAt_apply]
    congr 1
    funext b
    by_cases hb : b = a
    · subst b
      simp only [Function.update_self]
      exact (e.symmL_continuousLinearMapAt (R := Real) hbase _).symm
    · simp only [Function.update_of_ne hb]
      exact (symmL_chartRepAt_self (I := I) γ (V b) t).symm
  change
    fderiv Real Am (u t) U slots +
        ∑ a, Am (u t) (Function.update slots a (deriv (Vm a) t)) = _
  rw [hy, hnabla']
  change _ = _ + ∑ a, A x
    (Function.update (fun b => V b t) a
      (cov.derivAlongWithin γ (V a) Set.univ t))
  simp_rw [hslotD]
  simp_rw [(Am y).map_update_add]
  rw [Finset.sum_add_distrib]
  abel

end Connection
end Geometry
end DifferentialGeometry

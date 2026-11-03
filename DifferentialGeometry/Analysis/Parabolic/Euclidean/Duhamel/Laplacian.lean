module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.Duhamel.Frozen
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Duhamel.LowerOrder
public import DifferentialGeometry.Analysis.Schauder.Holder.Basic
public import DifferentialGeometry.Analysis.InnerProductSpace.Laplacian

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.Analysis.Schauder

variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [MeasurableSpace V] [BorelSpace V] [CompleteSpace F] in
theorem coreLap_eq_laplacian
    (u : BoundedContinuousFunction V F)
    (du : BoundedContinuousFunction V (V →L[ℝ] F))
    (d2u : BoundedContinuousFunction V (V →L[ℝ] V →L[ℝ] F))
    (hu : ∀ x : V, HasFDerivAt (u : V → F) (du x) x)
    (hdu : ∀ x : V, HasFDerivAt (du : V → V →L[ℝ] F) (d2u x) x)
    (x : V) : coreLap d2u x = Laplacian.laplacian (u : V → F) x := by
  have hdu' : ContDiffAt ℝ 1 (du : V → V →L[ℝ] F) x := by
    rw [contDiffAt_one_iff]
    exact ⟨d2u, Set.univ, Filter.univ_mem, d2u.continuous.continuousOn,
      fun y _ => hdu y⟩
  have hu' : ContDiffAt ℝ 2 (u : V → F) x :=
    (contDiffAt_succ_iff_hasFDerivAt (n := 1) (𝕜 := ℝ) (f := (u : V → F))
      (x := x)).2 ⟨du, ⟨Set.univ, Filter.univ_mem, fun y _ => hu y⟩, hdu'⟩
  have hid : ContDiffAt ℝ 2 (id : V → V) x := contDiffAt_id
  have h := ContDiffAt.laplacian_comp (f := id) (g := (u : V → F)) (x := x) hid hu'
  have hfid : fderiv ℝ (id : V → V) x = ContinuousLinearMap.id ℝ V := fderiv_id
  have hlapid : Laplacian.laplacian (id : V → V) x = 0 := by
    have he : fderiv ℝ (id : V → V) = fun _ => ContinuousLinearMap.id ℝ V := by
      funext z
      exact fderiv_id
    simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      iteratedFDeriv_two_apply, he, fderiv_fun_const, Pi.zero_apply,
      _root_.zero_apply, Finset.sum_const_zero]
  rw [show (u : V → F) ∘ id = (u : V → F) from rfl, hfid, hlapid, map_zero,
    zero_add] at h
  simp only [ContinuousLinearMap.id_apply, id_eq] at h
  have he : fderiv ℝ (u : V → F) = (du : V → V →L[ℝ] F) :=
    funext fun y => (hu y).fderiv
  have hd2 : fderiv ℝ (fderiv ℝ (u : V → F)) x =
      (d2u x : V →L[ℝ] V →L[ℝ] F) := by
    rw [he]
    exact (hdu x).fderiv
  rw [hd2] at h
  rw [coreLap_apply]
  exact h.symm

theorem eq_heatSup_sub_heatDuhamel [Nontrivial V]
    {t : ℝ} (ht : 0 < t)
    (u : BoundedContinuousFunction V F)
    (du : BoundedContinuousFunction V (V →L[ℝ] F))
    (d2u : BoundedContinuousFunction V (V →L[ℝ] V →L[ℝ] F))
    (hu : ∀ x : V, HasFDerivAt (u : V → F) (du x) x)
    (hdu : ∀ x : V, HasFDerivAt (du : V → V →L[ℝ] F) (d2u x) x) :
    (u : V → F) = (fun y => heatSup t u y) - heatDuhamel t (fun _ => coreLap d2u) := by
  have hulip : LipschitzWith ‖du‖₊ (u : V → F) := by
    apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    · exact fun y => (hu y).differentiableAt
    · intro y
      rw [(hu y).fderiv]
      exact_mod_cast du.norm_coe_le_norm y
  have huzero : HolderWith (2 * ‖u‖₊) 0 (u : V → F) :=
    holderWith_zero_of_norm_le u.norm_coe_le_norm
  have huhalf : HolderWith (max (2 * ‖u‖₊) ‖du‖₊) (1 / 2 : NNReal) (u : V → F) :=
    huzero.of_le_of_le hulip.holderWith (by positivity) (by norm_num)
  funext y
  rw [Pi.sub_apply, heatDuhamel_const_eq_integral_heatSup,
    heatSup_primitive ht u du d2u hu hdu huhalf y]
  abel

theorem eq_heatSup_sub_heatDuhamel_of_laplacian_eq
    [Nontrivial V]
    (u g : BoundedContinuousFunction V F) (hu : ContDiff ℝ 2 (u : V → F))
    (hcs : HasCompactSupport (u : V → F))
    (hΔ : ∀ x : V, Laplacian.laplacian (u : V → F) x = g x)
    {t : ℝ} (ht : 0 < t) (x : V) :
    u x = heatSup t u x - heatDuhamel t (fun _ => g) x := by
  have hdf : ContDiff ℝ 1 (fderiv ℝ (u : V → F)) := hu.fderiv_right (by norm_num)
  let du : BoundedContinuousFunction V (V →L[ℝ] F) :=
    (⟨⟨fderiv ℝ (u : V → F), hdf.continuous⟩, hcs.fderiv ℝ⟩ :
      CompactlySupportedContinuousMap V (V →L[ℝ] F)).toBoundedContinuousFunction
  let d2u : BoundedContinuousFunction V (V →L[ℝ] V →L[ℝ] F) :=
    (⟨⟨fderiv ℝ (fderiv ℝ (u : V → F)), hdf.continuous_fderiv (by norm_num)⟩,
      (hcs.fderiv ℝ).fderiv ℝ⟩ :
      CompactlySupportedContinuousMap V (V →L[ℝ] V →L[ℝ] F)).toBoundedContinuousFunction
  have hdu (y : V) : HasFDerivAt (u : V → F) (du y) y :=
    (hu.differentiable (by norm_num) y).hasFDerivAt
  have hd2u (y : V) : HasFDerivAt (du : V → V →L[ℝ] F) (d2u y) y :=
    (hdf.differentiable (by norm_num) y).hasFDerivAt
  have hcore : coreLap d2u = g := by
    apply BoundedContinuousFunction.ext
    intro y
    exact (coreLap_eq_laplacian u du d2u hdu hd2u y).trans (hΔ y)
  have hh := congrFun (eq_heatSup_sub_heatDuhamel ht u du d2u hdu hd2u) x
  simpa only [Pi.sub_apply, hcore] using hh

end DifferentialGeometry.Analysis.Parabolic.Euclidean

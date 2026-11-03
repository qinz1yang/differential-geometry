module

public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Basic

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

theorem integral_eq_of_timeH1_ae_derivative
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {T : ℝ} (hT : 0 < T) (u : timeH1 X T) (L : X →L[ℝ] Y) (v : X)
    (q : ℝ → Y)
    (hq : ∀ᵐ t ∂timeMeasure T,
      HasDerivAt (fun s => L (v + u.toFun s)) (q t) t) :
    ∀ t ∈ Icc 0 T, IntervalIntegrable q volume 0 t ∧
      L (v + u.toFun t) = L (v + u.toFun 0) + ∫ s in 0..t, q s := by
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo 0 T := by
    unfold timeMeasure
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hrep : q =ᵐ[timeMeasure T] fun s => L (u.deriv s) := by
    filter_upwards [hq, u.ae_hasDerivWithinAt_toFun, hmem] with t hqt hut ht
    exact hqt.unique (L.hasFDerivAt.comp_hasDerivAt t
      ((hut.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).const_add v))
  intro t ht
  have hd := u.intervalIntegrable_deriv (show 0 ∈ Icc 0 T from ⟨le_rfl, hT.le⟩) ht
  have hsub : uIoc 0 t ⊆ Icc 0 T := by
    rw [uIoc_of_le ht.1]
    exact Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)
  have hae : q =ᵐ[volume.restrict (uIoc 0 t)] fun s => L (u.deriv s) :=
    hrep.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hi : IntervalIntegrable (fun s => L (u.deriv s)) volume 0 t :=
    ⟨L.integrable_comp hd.1, L.integrable_comp hd.2⟩
  refine ⟨hi.congr_ae hae.symm, ?_⟩
  rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hae),
    L.intervalIntegral_comp_comm hd]
  have hu := u.toFun_sub_toFun (show 0 ∈ Icc 0 T from ⟨le_rfl, hT.le⟩) ht
  rw [← hu, map_sub, map_add, map_add]
  abel

end DifferentialGeometry.Analysis.Sobolev

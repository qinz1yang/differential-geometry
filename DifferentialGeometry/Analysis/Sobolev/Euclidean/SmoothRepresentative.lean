import DifferentialGeometry.Analysis.Sobolev.Euclidean.Density
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Iterated

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Euclidean

variable {d : ℕ}

theorem exists_contDiffOn_hasCompactSupport_ae_eq_of_forall_memWkp_two
    {Ω K : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ k : ℕ, MemWkp (d := d) k 2 u Ω)
    (hu0 : u =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω \ K)] 0) :
    ∃ v : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiffOn ℝ (∞ : WithTop ℕ∞) v Ω ∧
      HasCompactSupport v ∧
      tsupport v ⊆ Ω ∧
      v =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω] u := by
  classical
  obtain ⟨u₀, hu₀_cdiff, hu_ae_u₀⟩ :=
    EuclideanIteratedEmbedding.exists_contDiffOn_ae_eq_of_forall_memWkp_two
      (d := d) hΩ hu
  obtain ⟨δ, η, hδ_pos, _hδ_subset, hη_cdiff, hη_compact, _hη_range,
      hη_one_cthick, hη_tsupp⟩ :=
    exists_smooth_cutoff_with_neighborhood (d := d) hK hΩ hKΩ
  have hη_one_K : ∀ y ∈ K, η y = 1 := fun y hy =>
    hη_one_cthick y (Metric.self_subset_cthickening _ hy)
  set v : EuclideanSpace ℝ (Fin d) → ℝ := fun y => η y * u₀ y with hv_def
  have hv_cdiff : ContDiffOn ℝ (∞ : WithTop ℕ∞) v Ω :=
    (hη_cdiff.contDiffOn).mul hu₀_cdiff
  have hv_compact : HasCompactSupport v :=
    HasCompactSupport.mul_right hη_compact
  have hv_tsupp : tsupport v ⊆ Ω :=
    (tsupport_mul_subset_left).trans hη_tsupp
  refine ⟨v, hv_cdiff, hv_compact, hv_tsupp, ?_⟩
  have hK_closed : IsClosed K := hK.isClosed
  have hΩK_open : IsOpen (Ω \ K) := hΩ.sdiff hK_closed
  have hΩK_subset : Ω \ K ⊆ Ω := Set.sdiff_subset
  have hu₀_ae_u_ΩK :
      u₀ =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω \ K)] u :=
    Filter.EventuallyEq.symm
      (ae_restrict_of_ae_restrict_of_subset hΩK_subset hu_ae_u₀)
  have hu₀_ae_zero_ΩK :
      u₀ =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω \ K)]
        (fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℝ)) :=
    hu₀_ae_u_ΩK.trans hu0
  have hv_ae_zero_ΩK :
      v =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω \ K)]
        (fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℝ)) := by
    filter_upwards [hu₀_ae_zero_ΩK] with y hy
    simp [hv_def, hy]
  have hu_ae_v_ΩK :
      u =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω \ K)] v :=
    hu0.trans hv_ae_zero_ΩK.symm
  have hK_meas : MeasurableSet K := hK_closed.measurableSet
  have hu₀_ae_u_K :
      u₀ =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict K] u :=
    Filter.EventuallyEq.symm
      (ae_restrict_of_ae_restrict_of_subset hKΩ hu_ae_u₀)
  have hv_ae_u₀_K :
      v =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict K] u₀ := by
    refine (ae_restrict_iff' hK_meas).mpr ?_
    exact Filter.Eventually.of_forall fun y hy => by
      simp [hv_def, hη_one_K y hy]
  have hu_ae_v_K :
      u =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict K] v :=
    (hu₀_ae_u_K.symm).trans hv_ae_u₀_K.symm
  have hΩ_eq : Ω = K ∪ (Ω \ K) := by
    rw [Set.union_sdiff_cancel hKΩ]
  have hu_ae_v :
      u =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω] v := by
    rw [hΩ_eq]
    exact (MeasureTheory.ae_restrict_union_iff K (Ω \ K)
      (fun x => u x = v x)).mpr ⟨hu_ae_v_K, hu_ae_v_ΩK⟩
  exact hu_ae_v.symm

end Euclidean
end Sobolev
end Analysis
end DifferentialGeometry

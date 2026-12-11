module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Topology.Bornology.BoundedOperation
public import DifferentialGeometry.Analysis.Sobolev.Chart.Defs

public section

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev.Manifold.Embedding




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem wkpNorm_zero_le_wkpNorm
    {d : ℕ} {k : ℕ} {p : ℝ≥0∞} {u : EuclideanSpace ℝ (Fin d) → ℝ}
      {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    eLpNorm u p (MeasureTheory.volume.restrict Ω) ≤
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm (d := d) k p u Ω := by
  classical
  let innerSum : ℕ → ℝ≥0∞ := fun j =>
    ∑ α : Fin j → Fin d,
      eLpNorm
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
          (d := d) p j α u Ω) p (MeasureTheory.volume.restrict Ω)
  have hWkp : DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm (d := d) k p u
    Ω =
      ∑ j ∈ Finset.range (k + 1), innerSum j :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_eq_sum k p u Ω
  have h_inner0 : innerSum 0 = eLpNorm u p (MeasureTheory.volume.restrict Ω) := by
    simp only [innerSum]
    have hUniq : ∀ α : Fin 0 → Fin d, α = (fun i : Fin 0 => i.elim0) := fun α => by
      funext i; exact i.elim0
    have : Unique (Fin 0 → Fin d) :=
      { default := fun i : Fin 0 => i.elim0
        uniq := fun α => (hUniq α).symm ▸ rfl }
    rw [Fintype.sum_unique
          (f := fun α : Fin 0 → Fin d =>
            eLpNorm (DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
              (d := d) p 0 α u Ω) p (MeasureTheory.volume.restrict Ω))]
    simp [DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial_zero]
  have h0 : (0 : ℕ) ∈ Finset.range (k + 1) := by
    rw [Finset.mem_range]; omega
  have h_le : innerSum 0 ≤ ∑ j ∈ Finset.range (k + 1), innerSum j :=
    Finset.single_le_sum (f := innerSum) (fun _ _ => bot_le) h0
  rw [hWkp]
  rw [← h_inner0]
  exact h_le

theorem eLpNorm_chartPushed_p_le_wkpNorm_one
    [T2Space M] [SigmaCompactSpace M] {p : ℝ≥0∞} (u : M → ℝ) (α : M) :
    eLpNorm
        (Chart.chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
        p
        (MeasureTheory.volume.restrict (Chart.chartTargetEuclid (I := I) (M := M) α))
      ≤ Chart.wkpNormChart (I := I) (M := M) 1 p u := by
  classical
  have h_per_α :
      eLpNorm
          (Chart.chartPushed (I := I) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
          p
          (MeasureTheory.volume.restrict (Chart.chartTargetEuclid (I := I) (M := M) α))
        ≤ DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 1 p
            (Chart.chartPushed (I := I) (M := M)
              (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
            (Chart.chartTargetEuclid (I := I) (M := M) α) :=
    Sobolev.Manifold.Embedding.wkpNorm_zero_le_wkpNorm
  have h_le_tsum : DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 p
        (Chart.chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
        (Chart.chartTargetEuclid (I := I) (M := M) α)
      ≤ ∑' β : M,
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 1 p
            (Chart.chartPushed (I := I) (M := M)
              (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) β u)
            (Chart.chartTargetEuclid (I := I) (M := M) β) := by
    exact le_tsum (f := fun β : M =>
      Euclidean.iteratedWeakSobolevNorm (d := Module.finrank ℝ E) 1 p
        (Chart.chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) β u)
        (Chart.chartTargetEuclid (I := I) (M := M) β)) α
  exact h_per_α.trans h_le_tsum

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem image_extChartAt_tsupport_pou_isCompact
    [CompactSpace M]
    (ρ : SmoothPartitionOfUnity M I M Set.univ)
    (hρ : ρ.IsSubordinate (fun β : M => (chartAt H β).source))
    (α : M) :
    IsCompact ((extChartAt I α) '' (tsupport (ρ α : M → ℝ))) := by
  have hsub : tsupport (ρ α : M → ℝ) ⊆ (extChartAt I α).source := by
    intro x hx
    have h1 : x ∈ (chartAt H α).source := hρ α hx
    rwa [extChartAt_source]
  have hcont : ContinuousOn (extChartAt I α) (tsupport (ρ α : M → ℝ)) :=
    (continuousOn_extChartAt α).mono hsub
  exact ((isClosed_tsupport (ρ α : M → ℝ)).isCompact).image_of_continuousOn hcont

omit [IsManifold I ∞ M] in
private theorem image_chartPOU_subset_chartTargetEuclid
    (ρ : SmoothPartitionOfUnity M I M Set.univ)
    (hρ : ρ.IsSubordinate (fun β : M => (chartAt H β).source))
    (α : M) :
    toEuclidean '' ((extChartAt I α) '' (tsupport (ρ α : M → ℝ))) ⊆
      Chart.chartTargetEuclid (I := I) (M := M) α := by
  intro y hy
  obtain ⟨z, hz_mem, hzy⟩ := hy
  obtain ⟨x, hx_mem, hxz⟩ := hz_mem
  have hx_source : x ∈ (extChartAt I α).source := by
    have : x ∈ (chartAt H α).source := hρ α hx_mem
    rwa [extChartAt_source]
  have hz_target : z ∈ (extChartAt I α).target := by
    rw [← hxz]
    exact (extChartAt I α).map_source hx_source
  exact ⟨z, hz_target, hzy⟩

omit [IsManifold I ∞ M] in
private theorem chartPushed_eq_zero_off_image_tsupport
    (ρ : SmoothPartitionOfUnity M I M Set.univ)
    (α : M) (u : M → ℝ) {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy_target : y ∈ Chart.chartTargetEuclid (I := I) (M := M) α)
    (hy_off : y ∉ toEuclidean '' ((extChartAt I α) '' (tsupport (ρ α : M → ℝ)))) :
    Chart.chartPushed (I := I) (M := M) ρ α u y = 0 := by
  obtain ⟨z, hz_target, hzy⟩ := hy_target
  have hsymm_source : (extChartAt I α).symm z ∈ (extChartAt I α).source :=
    (extChartAt I α).map_target hz_target
  have hz_eq : (extChartAt I α) ((extChartAt I α).symm z) = z :=
    (extChartAt I α).right_inv hz_target
  by_contra hne
  apply hy_off
  refine ⟨z, ?_, hzy⟩
  refine ⟨(extChartAt I α).symm z, ?_, hz_eq⟩
  have hy_eq : toEuclidean.symm y = z := by
    rw [← hzy]
    exact toEuclidean.symm_apply_apply z
  unfold Chart.chartPushed at hne
  rw [hy_eq] at hne
  have hρ_ne : (ρ α : C^∞⟮I, M; ℝ⟯) ((extChartAt I α).symm z) ≠ 0 := by
    intro h0
    apply hne
    rw [h0]; ring
  exact subset_tsupport _ (Function.mem_support.mpr hρ_ne)

variable {u : M → ℝ}

theorem chartPushed_support_subset_compact_in_target
    [T2Space M] [SigmaCompactSpace M]
    (α : M) (u : M → ℝ) :
    ∀ y ∈ Chart.chartTargetEuclid (I := I) (M := M) α,
      y ∉ toEuclidean ''
            ((extChartAt I α) ''
              (tsupport ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α : M → ℝ))) →
        Chart.chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u y = 0 := by
  intro y hy_target hy_off
  exact chartPushed_eq_zero_off_image_tsupport (I := I) (M := M)
    (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u hy_target hy_off

omit [IsManifold I ∞ M] in
theorem volume_chartImage_tsupport_lt_top
    [CompactSpace M]
    (ρ : SmoothPartitionOfUnity M I M Set.univ)
    (hρ : ρ.IsSubordinate (fun β : M => (chartAt H β).source))
    (α : M) :
    MeasureTheory.volume
        (toEuclidean '' ((extChartAt I α) '' (tsupport (ρ α : M → ℝ))))
      < (⊤ : ℝ≥0∞) := by
  have hK := (image_extChartAt_tsupport_pou_isCompact (I := I) (M := M) ρ hρ α).image
    toEuclidean.continuous
  exact hK.measure_lt_top

private theorem chartPushed_ae_eq_indicator
    [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] (α : M) (u : M → ℝ) :
    Chart.chartPushed (I := I) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u
      =ᵐ[MeasureTheory.volume.restrict (Chart.chartTargetEuclid (I := I) (M := M) α)]
      (toEuclidean ''
        ((extChartAt I α) ''
          (tsupport
            ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α : M → ℝ)))).indicator
        (Chart.chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u) := by
  classical
  have hmeas : MeasurableSet (Chart.chartTargetEuclid (I := I) (M := M) α) :=
    (Chart.chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
  filter_upwards [MeasureTheory.ae_restrict_mem hmeas] with y hy
  by_cases h_in : y ∈ toEuclidean ''
      ((extChartAt I α) ''
        (tsupport
          ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α : M → ℝ)))
  · rw [Set.indicator_of_mem]
    exact h_in
  · have hf_zero : Chart.chartPushed (I := I) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u y = 0 :=
      chartPushed_eq_zero_off_image_tsupport (I := I) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u hy h_in
    rw [Set.indicator_of_notMem]
    · exact hf_zero
    · exact h_in

theorem chartPushed_memLp_of_memWkpChart_subexp
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {p q : ℝ≥0∞} (hqp : q ≤ p) {u : M → ℝ}
    (hu : Chart.MemWkpChart (I := I) (M := M) 1 p u) (α : M) :
    MeasureTheory.MemLp
      (Chart.chartPushed (I := I) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
      q
      (MeasureTheory.volume.restrict (Chart.chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  let Sα : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    toEuclidean '' ((extChartAt I α) '' (tsupport
      ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α : M → ℝ)))
  let f : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    Chart.chartPushed (I := I) (M := M)
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u
  have hae : f =ᵐ[MeasureTheory.volume.restrict
      (Chart.chartTargetEuclid (I := I) (M := M) α)] Sα.indicator f := by
    change Chart.chartPushed (I := I) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u
      =ᵐ[MeasureTheory.volume.restrict (Chart.chartTargetEuclid (I := I) (M := M) α)]
      (toEuclidean ''
        ((extChartAt I α) ''
          (tsupport
            ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α : M → ℝ)))).indicator
        (Chart.chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
    exact chartPushed_ae_eq_indicator (I := I) (M := M) α u
  have h_memLp_p : MeasureTheory.MemLp f p
      (MeasureTheory.volume.restrict (Chart.chartTargetEuclid (I := I) (M := M) α)) :=
    (hu α).memLp
  have h_indicator_p : MeasureTheory.MemLp (Sα.indicator f) p
      (MeasureTheory.volume.restrict (Chart.chartTargetEuclid (I := I) (M := M) α)) :=
    (MeasureTheory.memLp_congr_ae hae).mp h_memLp_p
  have hSα_meas_lt_top : MeasureTheory.volume.restrict
        (Chart.chartTargetEuclid (I := I) (M := M) α) Sα < ⊤ := by
    have h1 : MeasureTheory.volume.restrict
        (Chart.chartTargetEuclid (I := I) (M := M) α) Sα ≤
      MeasureTheory.volume Sα :=
      MeasureTheory.Measure.restrict_le_self _
    exact lt_of_le_of_lt h1 (volume_chartImage_tsupport_lt_top (I := I) (M := M)
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M)
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I M) α)
  have h_indicator_q := h_indicator_p.mono_exponent_of_measure_support_ne_top
    (fun y hy => Set.indicator_of_notMem hy _) (ne_of_lt hSα_meas_lt_top) hqp
  exact (MeasureTheory.memLp_congr_ae hae).mpr h_indicator_q

theorem eLpNorm_chartPushed_q_le_chartPushed_p_subexp
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {p q : ℝ≥0∞} (hq_pos : q ≠ 0) (hp_top : p ≠ (⊤ : ℝ≥0∞)) (hqp : q ≤ p) {u : M → ℝ}
    (hu : Chart.MemWkpChart (I := I) (M := M) 1 p u) (α : M) :
    eLpNorm
        (Chart.chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
        q
        (MeasureTheory.volume.restrict (Chart.chartTargetEuclid (I := I) (M := M) α))
      ≤
        eLpNorm
          (Chart.chartPushed (I := I) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
          p
          (MeasureTheory.volume.restrict (Chart.chartTargetEuclid (I := I) (M := M) α))
        * (MeasureTheory.volume
            (toEuclidean ''
              ((extChartAt I α) ''
                (tsupport
                  ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α : M → ℝ)))))
            ^ (1 / q.toReal - 1 / p.toReal) := by
  classical
  let Sα : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    toEuclidean '' ((extChartAt I α) '' (tsupport
      ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α : M → ℝ)))
  let f : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    Chart.chartPushed (I := I) (M := M)
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u
  have hae : f =ᵐ[MeasureTheory.volume.restrict
      (Chart.chartTargetEuclid (I := I) (M := M) α)] Sα.indicator f := by
    change Chart.chartPushed (I := I) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u
      =ᵐ[MeasureTheory.volume.restrict (Chart.chartTargetEuclid (I := I) (M := M) α)]
      (toEuclidean ''
        ((extChartAt I α) ''
          (tsupport
            ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α : M → ℝ)))).indicator
        (Chart.chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
    exact chartPushed_ae_eq_indicator (I := I) (M := M) α u
  have hq_lt_top : q < ⊤ := lt_of_le_of_lt hqp (lt_top_iff_ne_top.mpr hp_top)
  have hq_pos_real : 0 < q.toReal := ENNReal.toReal_pos hq_pos hq_lt_top.ne
  have hSα_meas : MeasurableSet Sα :=
    ((image_extChartAt_tsupport_pou_isCompact (I := I) (M := M)
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M)
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I M) α).image
      toEuclidean.continuous).measurableSet
  have hSα_subset : Sα ⊆ Chart.chartTargetEuclid (I := I) (M := M) α :=
    image_chartPOU_subset_chartTargetEuclid (I := I) (M := M)
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M)
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I M) α
  have h_eq (r : ℝ≥0∞) :
      eLpNorm f r (MeasureTheory.volume.restrict
          (Chart.chartTargetEuclid (I := I) (M := M) α)) =
        eLpNorm f r (MeasureTheory.volume.restrict Sα) := by
    calc eLpNorm f r (MeasureTheory.volume.restrict
          (Chart.chartTargetEuclid (I := I) (M := M) α))
        = eLpNorm (Sα.indicator f) r (MeasureTheory.volume.restrict
            (Chart.chartTargetEuclid (I := I) (M := M) α)) := eLpNorm_congr_ae hae
      _ = eLpNorm f r ((MeasureTheory.volume.restrict
            (Chart.chartTargetEuclid (I := I) (M := M) α)).restrict Sα) :=
          eLpNorm_indicator_eq_eLpNorm_restrict hSα_meas.nullMeasurableSet
      _ = eLpNorm f r (MeasureTheory.volume.restrict Sα) := by
          rw [Measure.restrict_restrict hSα_meas,
            Set.inter_eq_left.mpr hSα_subset]
  rw [h_eq q, h_eq p]
  have h_memLp_p : MeasureTheory.MemLp f p
      (MeasureTheory.volume.restrict (Chart.chartTargetEuclid (I := I) (M := M) α)) :=
    (hu α).memLp
  have h_memLp_p_S : MeasureTheory.MemLp f p
      (MeasureTheory.volume.restrict Sα) := by
    rw [MeasureTheory.memLp_iff, ← h_eq p]
    exact h_memLp_p.eLpNorm_lt_top
  have h_aesm_f : MeasureTheory.AEStronglyMeasurable f
      (MeasureTheory.volume.restrict Sα) := h_memLp_p_S.aestronglyMeasurable
  have h_le := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp h_aesm_f
  rw [show (MeasureTheory.volume.restrict Sα) Set.univ = MeasureTheory.volume Sα by simp] at h_le
  exact h_le

theorem eLpNorm_chartPushed_q_le_wkpNorm_one_subexp
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {p q : ℝ≥0∞} (hq_pos : q ≠ 0) (hp_top : p ≠ (⊤ : ℝ≥0∞)) (hqp : q ≤ p) {u : M → ℝ}
    (hu : Chart.MemWkpChart (I := I) (M := M) 1 p u) (α : M) :
    eLpNorm
        (Chart.chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
        q
        (MeasureTheory.volume.restrict (Chart.chartTargetEuclid (I := I) (M := M) α))
      ≤ Chart.wkpNormChart (I := I) (M := M) 1 p u
        * (MeasureTheory.volume
            (toEuclidean ''
              ((extChartAt I α) ''
                (tsupport
                  ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α : M → ℝ)))))
            ^ (1 / q.toReal - 1 / p.toReal) := by
  have h1 := eLpNorm_chartPushed_q_le_chartPushed_p_subexp (I := I) (M := M)
    hq_pos hp_top hqp hu α
  have h2 := eLpNorm_chartPushed_p_le_wkpNorm_one (I := I) (M := M) (p := p) u α
  have h3 : eLpNorm
      (Chart.chartPushed (I := I) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
      p
      (MeasureTheory.volume.restrict (Chart.chartTargetEuclid (I := I) (M := M) α))
      * (MeasureTheory.volume
          (toEuclidean ''
            ((extChartAt I α) ''
              (tsupport
                ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α : M → ℝ)))))
          ^ (1 / q.toReal - 1 / p.toReal)
      ≤ Chart.wkpNormChart (I := I) (M := M) 1 p u
        * (MeasureTheory.volume
            (toEuclidean ''
              ((extChartAt I α) ''
                (tsupport
                  ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α : M → ℝ)))))
            ^ (1 / q.toReal - 1 / p.toReal) :=
    mul_le_mul' h2 le_rfl
  exact h1.trans h3

theorem lqChartSum_le_wkpNormChart_subexp
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {p q : ℝ≥0∞} (hq_pos : q ≠ 0) (hp_top : p ≠ (⊤ : ℝ≥0∞)) (hqp : q ≤ p) {u : M → ℝ}
    (hu : Chart.MemWkpChart (I := I) (M := M) 1 p u) :
    ∑' α : M,
      eLpNorm
        (Chart.chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
        q
        (MeasureTheory.volume.restrict (Chart.chartTargetEuclid (I := I) (M := M) α))
      ≤ ∑' α : M,
        (Chart.wkpNormChart (I := I) (M := M) 1 p u
          * (MeasureTheory.volume
              (toEuclidean ''
                ((extChartAt I α) ''
                  (tsupport
                    ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α : M → ℝ)))))
              ^ (1 / q.toReal - 1 / p.toReal)) := by
  apply tsum_le_tsum
  intro α
  exact eLpNorm_chartPushed_q_le_wkpNorm_one_subexp (I := I) (M := M)
    hq_pos hp_top hqp hu α

theorem lpChartSum_le_wkpNormChart
    [T2Space M] [SigmaCompactSpace M] {p : ℝ≥0∞} (u : M → ℝ) :
    ∑' α : M,
      eLpNorm
        (Chart.chartPushed (I := I) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
        p
        (MeasureTheory.volume.restrict (Chart.chartTargetEuclid (I := I) (M := M) α))
      ≤ Chart.wkpNormChart (I := I) (M := M) 1 p u := by
  have h_per : ∀ α : M,
      eLpNorm
          (Chart.chartPushed (I := I) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
          p
          (MeasureTheory.volume.restrict (Chart.chartTargetEuclid (I := I) (M := M) α))
        ≤ DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 1 p
            (Chart.chartPushed (I := I) (M := M)
              (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
            (Chart.chartTargetEuclid (I := I) (M := M) α) := by
    intro α
    exact Sobolev.Manifold.Embedding.wkpNorm_zero_le_wkpNorm
  have h_step1 : (∑' α : M,
        eLpNorm
          (Chart.chartPushed (I := I) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
          p
          (MeasureTheory.volume.restrict (Chart.chartTargetEuclid (I := I) (M := M) α)))
        ≤ ∑' α : M,
            DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
              (d := Module.finrank ℝ E) 1 p
              (Chart.chartPushed (I := I) (M := M)
                (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
              (Chart.chartTargetEuclid (I := I) (M := M) α) :=
    tsum_le_tsum h_per
  exact h_step1

theorem chartPushed_memLp_p
    [T2Space M] [SigmaCompactSpace M] {p : ℝ≥0∞} {u : M → ℝ}
    (hu : Chart.MemWkpChart (I := I) (M := M) 1 p u) (α : M) :
    MeasureTheory.MemLp
      (Chart.chartPushed (I := I) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α u)
      p
      (MeasureTheory.volume.restrict (Chart.chartTargetEuclid (I := I) (M := M) α)) :=
  (hu α).memLp




end DifferentialGeometry.Analysis.Sobolev.Manifold.Embedding

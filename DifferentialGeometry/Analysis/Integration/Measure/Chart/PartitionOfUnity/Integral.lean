module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Basic
public import DifferentialGeometry.Topology.PartitionOfUnity.CompactSupport
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

@[expose] public section

section

open MeasureTheory Set

namespace OpenPartialHomeomorph

variable {M N : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace N] [MeasurableSpace N] [OpensMeasurableSpace N]

theorem map_symm_restrict_compl_le
    (e : OpenPartialHomeomorph M N) (mu : Measure N)
    {K : Set M} (hK : MeasurableSet K) (hKsrc : K ⊆ e.source)
    {B : Set N} (hcap : B ⊆ e '' K) :
    Measure.map e.symm (mu.restrict e.target) Kᶜ ≤ mu Bᶜ := by
  have htarget : MeasurableSet e.target := e.open_target.measurableSet
  have hinv : AEMeasurable e.symm (mu.restrict e.target) :=
    e.continuousOn_symm.aemeasurable htarget
  rw [Measure.map_apply_of_aemeasurable hinv hK.compl,
    Measure.restrict_apply' htarget]
  apply measure_mono
  rintro y ⟨hyK, _hyt⟩ hyB
  obtain ⟨x, hxK, hxy⟩ := hcap hyB
  apply hyK
  have hback : e.symm y = x := by
    rw [← hxy]
    exact e.left_inv (hKsrc hxK)
  rw [hback]
  exact hxK

theorem lintegral_map_symm_restrict_eq_sum
    {A : Type*} (e : OpenPartialHomeomorph M N) (mu : Measure N)
    (s : Finset A) (F : M → ENNReal) (G : A → M → ENNReal)
    (K : A → Set M)
    (hG : ∀ a ∈ s, Measurable (G a))
    (hsum : ∀ x, F x = ∑ a ∈ s, G a x)
    (hKsrc : ∀ a ∈ s, K a ⊆ e.source)
    (hSupp : ∀ a ∈ s, Function.support (G a) ⊆ K a)
    (hKimg : ∀ a ∈ s, MeasurableSet (e '' K a)) :
    ∫⁻ x, F x ∂Measure.map e.symm (mu.restrict e.target) =
      ∑ a ∈ s, ∫⁻ y in e '' K a, G a (e.symm y) ∂mu := by
  classical
  have hF : Measurable F := by
    have hfun : F = fun x => ∑ a ∈ s, G a x := funext hsum
    rw [hfun]
    exact Finset.measurable_sum s hG
  have htarget : MeasurableSet e.target := e.open_target.measurableSet
  have hinv : AEMeasurable e.symm (mu.restrict e.target) :=
    e.continuousOn_symm.aemeasurable htarget
  rw [MeasureTheory.lintegral_map' hF.aemeasurable hinv]
  calc
    ∫⁻ y in e.target, F (e.symm y) ∂mu =
        ∫⁻ y in e.target, ∑ a ∈ s, G a (e.symm y) ∂mu := by
      apply MeasureTheory.lintegral_congr
      intro y
      exact hsum (e.symm y)
    _ = ∑ a ∈ s, ∫⁻ y in e.target, G a (e.symm y) ∂mu := by
      rw [MeasureTheory.lintegral_finsetSum']
      intro a ha
      exact (hG a ha).aemeasurable.comp_aemeasurable hinv
    _ = ∑ a ∈ s, ∫⁻ y in e '' K a, G a (e.symm y) ∂mu := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [← MeasureTheory.lintegral_indicator htarget,
        ← MeasureTheory.lintegral_indicator (hKimg a ha)]
      apply MeasureTheory.lintegral_congr
      intro y
      by_cases hyK : y ∈ e '' K a
      · have hyt : y ∈ e.target := by
          rcases hyK with ⟨x, hxK, rfl⟩
          exact e.map_source (hKsrc a ha hxK)
        simp only [Set.indicator_of_mem hyK, Set.indicator_of_mem hyt]
      · rw [Set.indicator_of_notMem hyK]
        by_cases hyt : y ∈ e.target
        · rw [Set.indicator_of_mem hyt]
          have hzero : G a (e.symm y) = 0 := by
            by_contra hne
            have hxK : e.symm y ∈ K a := hSupp a ha hne
            exact hyK ⟨e.symm y, hxK, e.right_inv hyt⟩
          exact hzero
        · rw [Set.indicator_of_notMem hyt]

end OpenPartialHomeomorph

end

section

noncomputable section

open MeasureTheory Set

namespace PartitionOfUnity

variable {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {s : Set X}

theorem lintegral_eq_sum_fintsupportOn (ρ : PartitionOfUnity ι X s)
    (μ : Measure X) {K : Set X} (hK : IsCompact K) {f : X → ENNReal}
    (hf : AEMeasurable f μ) (hfK : Function.support f ⊆ K)
    (hfs : Function.support f ⊆ s) :
    ∫⁻ x, f x ∂μ = ∑ i ∈ ρ.fintsupportOn K hK,
      ∫⁻ x in tsupport (ρ i) ∩ K, ENNReal.ofReal (ρ i x) * f x ∂μ := by
  have hsum (x : X) : f x =
      ∑ i ∈ ρ.fintsupportOn K hK, ENNReal.ofReal (ρ i x) * f x := by
    by_cases hx : f x = 0
    · simp only [hx, mul_zero, Finset.sum_const_zero]
    · rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg
        (fun i _ => ρ.nonneg i x),
        ρ.sum_fintsupportOn hK (hfK hx) (hfs hx), ENNReal.ofReal_one, one_mul]
  calc
    ∫⁻ x, f x ∂μ = ∫⁻ x, ∑ i ∈ ρ.fintsupportOn K hK,
        ENNReal.ofReal (ρ i x) * f x ∂μ := lintegral_congr hsum
    _ = ∑ i ∈ ρ.fintsupportOn K hK, ∫⁻ x, ENNReal.ofReal (ρ i x) * f x ∂μ :=
      lintegral_finsetSum' _ (fun i _ =>
        ((ENNReal.measurable_ofReal.comp (ρ i).continuous.measurable).aemeasurable).mul hf)
    _ = ∑ i ∈ ρ.fintsupportOn K hK,
        ∫⁻ x in tsupport (ρ i) ∩ K, ENNReal.ofReal (ρ i x) * f x ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      symm
      apply setLIntegral_eq_of_support_subset
      intro x hx
      refine ⟨subset_tsupport _ ?_, hfK (right_ne_zero_of_mul hx)⟩
      intro hzero
      exact (left_ne_zero_of_mul hx) (by rw [hzero, ENNReal.ofReal_zero])

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem integrable_iff_fintsupportOn (ρ : PartitionOfUnity ι X s)
    (μ : Measure X) {K : Set X} (hK : IsCompact K) {f : X → A}
    (hfK : Function.support f ⊆ K) (hfs : Function.support f ⊆ s) :
    Integrable f μ ↔ ∀ i ∈ ρ.fintsupportOn K hK,
      IntegrableOn (fun x => ρ i x • f x) (tsupport (ρ i) ∩ K) μ := by
  constructor
  · intro hf i _
    exact (hf.bdd_smul 1 (ρ i).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (ρ.nonneg i x)]
        exact ρ.le_one i x)).integrableOn
  · intro h
    have hi (i : ι) (hi : i ∈ ρ.fintsupportOn K hK) :
        Integrable (fun x => ρ i x • f x) μ := by
      exact (integrableOn_iff_integrable_of_support_subset
        (subset_inter ((Function.support_smul_subset_left (ρ i) f).trans (subset_tsupport _))
          ((Function.support_smul_subset_right (ρ i) f).trans hfK))).mp (h i hi)
    have hsum := integrable_finsetSum (ρ.fintsupportOn K hK) hi
    simpa only [ρ.sum_fintsupportOn_smul hK hfK hfs] using hsum

theorem integral_eq_sum_fintsupportOn (ρ : PartitionOfUnity ι X s)
    (μ : Measure X) {K : Set X} (hK : IsCompact K) {f : X → A}
    (hf : Integrable f μ) (hfK : Function.support f ⊆ K)
    (hfs : Function.support f ⊆ s) :
    ∫ x, f x ∂μ = ∑ i ∈ ρ.fintsupportOn K hK,
      ∫ x in tsupport (ρ i) ∩ K, ρ i x • f x ∂μ := by
  calc
    ∫ x, f x ∂μ = ∫ x, ∑ i ∈ ρ.fintsupportOn K hK, ρ i x • f x ∂μ := by
      simp only [ρ.sum_fintsupportOn_smul hK hfK hfs]
    _ = ∑ i ∈ ρ.fintsupportOn K hK, ∫ x, ρ i x • f x ∂μ := by
      apply integral_finsetSum
      intro i _
      exact hf.bdd_smul 1 (ρ i).continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (ρ.nonneg i x)]
          exact ρ.le_one i x)
    _ = ∑ i ∈ ρ.fintsupportOn K hK,
        ∫ x in tsupport (ρ i) ∩ K, ρ i x • f x ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      exact Function.support_subset_iff'.mp
        (subset_inter ((Function.support_smul_subset_left (ρ i) f).trans (subset_tsupport _))
          ((Function.support_smul_subset_right (ρ i) f).trans hfK))

end PartitionOfUnity

end
end

noncomputable section

namespace DifferentialGeometry.Analysis.Integration.Measure.Chart.PartitionOfUnity

open MeasureTheory Set Manifold
open scoped ContDiff Manifold Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev indices (K : Set M) (hK : IsCompact K) : Finset M :=
  (Riemannian.chartAtlasPOU I M).toPartitionOfUnity.fintsupportOn
    K hK

private abbrev carrier (K : Set M) (i : M) : Set M :=
  tsupport ((Riemannian.chartAtlasPOU I M) i) ∩ K

private abbrev image (K : Set M) (i : M) : Set E :=
  extChartAt I i '' carrier (I := I) K i

private theorem carrier_compact {K : Set M} (hK : IsCompact K) (i : M) :
    IsCompact (carrier (I := I) K i) :=
  hK.of_isClosed_subset
    ((isClosed_tsupport _).inter hK.isClosed) inter_subset_right

private theorem carrier_subset_source (K : Set M) (i : M) :
    carrier (I := I) K i ⊆ (extChartAt I i).source := by
  intro y hy
  rw [extChartAt_source]
  exact Riemannian.chartAtlasPOU_isSubordinate I M i hy.1

variable [MeasurableSpace M] [BorelSpace M]

private theorem lintegral_partition (μ : Measure M) {K : Set M} (hK : IsCompact K)
    (F : M → ENNReal) (hF : Measurable F)
    (hFsupp : Function.support F ⊆ K) :
    ∫⁻ y, F y ∂μ =
      ∑ i ∈ indices (I := I) K hK, ∫⁻ y in carrier (I := I) K i,
        ENNReal.ofReal ((Riemannian.chartAtlasPOU I M) i y) * F y ∂μ := by
  exact (Riemannian.chartAtlasPOU I M).toPartitionOfUnity.lintegral_eq_sum_fintsupportOn
    μ hK hF.aemeasurable hFsupp (subset_univ _)

variable {N : Type*} [TopologicalSpace N] [T2Space N]
  [MeasurableSpace N] [OpensMeasurableSpace N]

private theorem lintegral_map_partition (e : OpenPartialHomeomorph M N)
    (μ : Measure N) {K : Set M} (hK : IsCompact K) (F : M → ENNReal) (hF : Measurable F)
    (hFsupp : Function.support F ⊆ K)
    (hSrc : ∀ i ∈ indices (I := I) K hK, carrier (I := I) K i ⊆ e.source) :
    ∫⁻ y, F y ∂Measure.map e.symm (μ.restrict e.target) =
      ∑ i ∈ indices (I := I) K hK, ∫⁻ y in e '' carrier (I := I) K i,
        ENNReal.ofReal ((Riemannian.chartAtlasPOU I M) i (e.symm y)) * F (e.symm y) ∂μ := by
  apply e.lintegral_map_symm_restrict_eq_sum μ (indices (I := I) K hK)
    (fun y => F y)
    (fun i y => ENNReal.ofReal ((Riemannian.chartAtlasPOU I M) i y) * F y)
    (carrier (I := I) K)
  · intro i _
    exact ((Riemannian.chartAtlasPOU I M) i).contMDiff.continuous.measurable.ennreal_ofReal.mul hF
  · intro y
    by_cases hy : F y = 0
    · simp only [hy, mul_zero, Finset.sum_const_zero]
    · have hsum : (∑ i ∈ indices (I := I) K hK, (Riemannian.chartAtlasPOU I M) i y) = 1 :=
        (Riemannian.chartAtlasPOU I M).toPartitionOfUnity.sum_fintsupportOn hK
          (hFsupp hy) (mem_univ y)
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg
        (fun i _ => (Riemannian.chartAtlasPOU I M).nonneg i y), hsum,
        ENNReal.ofReal_one, one_mul]
  · exact hSrc
  · intro i _ y hy
    refine ⟨subset_tsupport _ ?_, hFsupp (right_ne_zero_of_mul hy)⟩
    intro hzero
    exact (left_ne_zero_of_mul hy) (by rw [hzero, ENNReal.ofReal_zero])
  · intro i hi
    exact ((carrier_compact hK i).image_of_continuousOn
      (e.continuousOn.mono (hSrc i hi))).measurableSet

private theorem lintegral_withDensity_partition (μ : Measure M) (d : M → ENNReal)
    {K : Set M} (hK : IsCompact K) (F : M → ENNReal) (hF : Measurable F)
    (hFsupp : Function.support F ⊆ K)
    (hd : ∀ i ∈ indices (I := I) K hK,
      AEMeasurable d (μ.restrict (carrier (I := I) K i))) :
    ∫⁻ y, F y ∂μ.withDensity d =
      ∑ i ∈ indices (I := I) K hK, ∫⁻ y in carrier (I := I) K i,
        ENNReal.ofReal ((Riemannian.chartAtlasPOU I M) i y) * F y * d y ∂μ := by
  rw [lintegral_partition (I := I) (μ.withDensity d) hK F hF hFsupp]
  apply Finset.sum_congr rfl
  intro i hi
  have hset : MeasurableSet (carrier (I := I) K i) :=
    (carrier_compact hK i).measurableSet
  have hw : AEMeasurable
      (fun y => ENNReal.ofReal ((Riemannian.chartAtlasPOU I M) i y) * F y)
      (μ.restrict (carrier (I := I) K i)) :=
    (((Riemannian.chartAtlasPOU I M) i).contMDiff.continuous.measurable.ennreal_ofReal.mul
      hF).aemeasurable
  rw [restrict_withDensity hset,
    lintegral_withDensity_eq_lintegral_mul₀ (hd i hi) hw]
  exact lintegral_congr (fun _ => mul_comm _ _)

private theorem lintegral_map_withDensity_partition (e : OpenPartialHomeomorph M N)
    (μ : Measure N) (d : N → ENNReal) {K : Set M} (hK : IsCompact K)
    (F : M → ENNReal) (hF : Measurable F)
    (hFsupp : Function.support F ⊆ K)
    (hSrc : ∀ i ∈ indices (I := I) K hK, carrier (I := I) K i ⊆ e.source)
    (hd : ∀ i ∈ indices (I := I) K hK,
      AEMeasurable d (μ.restrict (e '' carrier (I := I) K i))) :
    ∫⁻ y, F y
        ∂Measure.map e.symm ((μ.withDensity d).restrict e.target) =
      ∑ i ∈ indices (I := I) K hK, ∫⁻ y in e '' carrier (I := I) K i,
        ENNReal.ofReal ((Riemannian.chartAtlasPOU I M) i (e.symm y)) * F (e.symm y) * d y ∂μ := by
  rw [lintegral_map_partition (I := I) e (μ.withDensity d) hK F hF hFsupp hSrc]
  apply Finset.sum_congr rfl
  intro i hi
  have hset : MeasurableSet (e '' carrier (I := I) K i) :=
    ((carrier_compact hK i).image_of_continuousOn
    (e.continuousOn.mono (hSrc i hi))).measurableSet
  have htgt : e '' carrier (I := I) K i ⊆ e.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact e.map_source (hSrc i hi hp)
  have hw : AEMeasurable
      (fun y => ENNReal.ofReal ((Riemannian.chartAtlasPOU I M) i (e.symm y)) * F (e.symm y))
      (μ.restrict (e '' carrier (I := I) K i)) :=
    (Measurable.aemeasurable
      (((Riemannian.chartAtlasPOU I M) i).contMDiff.continuous.measurable.ennreal_ofReal.mul hF)).comp_aemeasurable
      ((e.continuousOn_symm.mono htgt).aemeasurable hset)
  rw [restrict_withDensity hset, lintegral_withDensity_eq_lintegral_mul₀ (hd i hi) hw]
  exact lintegral_congr (fun _ => mul_comm _ _)

theorem lintegral_withDensity_eq_sum_chartAtlasPOU (μ : Measure M) (d : M → ENNReal)
    {K : Set M} (hK : IsCompact K) (F : M → ENNReal) (hF : Measurable F)
    (hFsupp : Function.support F ⊆ K)
    (hd : ∀ i ∈ (Riemannian.chartAtlasPOU I M).toPartitionOfUnity.fintsupportOn K hK,
      AEMeasurable d (μ.restrict (tsupport ((Riemannian.chartAtlasPOU I M) i) ∩ K))) :
    ∫⁻ y, F y ∂μ.withDensity d =
      ∑ i ∈ (Riemannian.chartAtlasPOU I M).toPartitionOfUnity.fintsupportOn K hK,
        ∫⁻ y in (extChartAt I i).symm ''
            (extChartAt I i '' (tsupport ((Riemannian.chartAtlasPOU I M) i) ∩ K)),
          ENNReal.ofReal ((Riemannian.chartAtlasPOU I M) i ((extChartAt I i).symm (extChartAt I i y))) *
            F ((extChartAt I i).symm (extChartAt I i y)) * d y ∂μ := by
  rw [lintegral_withDensity_partition (I := I) μ d hK F hF hFsupp hd]
  apply Finset.sum_congr rfl
  intro i hi
  have hback : (extChartAt I i).symm '' image (I := I) K i = carrier (I := I) K i :=
    (extChartAt I i).symm_image_image_of_subset_source
      (carrier_subset_source K i)
  rw [hback]
  apply setLIntegral_congr_fun (carrier_compact hK i).measurableSet
  intro y hy
  dsimp only
  rw [(extChartAt I i).left_inv (carrier_subset_source K i hy)]

private abbrev chartMap (e : OpenPartialHomeomorph M N) (i : M) : PartialEquiv E N :=
  (extChartAt I i).symm.trans e.toPartialEquiv

theorem _root_.OpenPartialHomeomorph.lintegral_map_symm_withDensity_eq_sum_chartAtlasPOU
    (e : OpenPartialHomeomorph M N) (μ : Measure N) (d : N → ENNReal)
    {K : Set M} (hK : IsCompact K) (F : M → ENNReal) (hF : Measurable F)
    (hFsupp : Function.support F ⊆ K)
    (hSrc : ∀ i ∈ (Riemannian.chartAtlasPOU I M).toPartitionOfUnity.fintsupportOn K hK,
      tsupport ((Riemannian.chartAtlasPOU I M) i) ∩ K ⊆ e.source)
    (hd : ∀ i ∈ (Riemannian.chartAtlasPOU I M).toPartitionOfUnity.fintsupportOn K hK,
      AEMeasurable d (μ.restrict (e '' (tsupport ((Riemannian.chartAtlasPOU I M) i) ∩ K)))) :
    ∫⁻ y, F y
        ∂Measure.map e.symm ((μ.withDensity d).restrict e.target) =
      ∑ i ∈ (Riemannian.chartAtlasPOU I M).toPartitionOfUnity.fintsupportOn K hK,
        ∫⁻ y in ((extChartAt I i).symm.trans e.toPartialEquiv) ''
            (extChartAt I i '' (tsupport ((Riemannian.chartAtlasPOU I M) i) ∩ K)),
          ENNReal.ofReal
            ((Riemannian.chartAtlasPOU I M) i
              ((extChartAt I i).symm (((extChartAt I i).symm.trans e.toPartialEquiv).symm y))) *
            F ((extChartAt I i).symm
              (((extChartAt I i).symm.trans e.toPartialEquiv).symm y)) * d y ∂μ := by
  rw [lintegral_map_withDensity_partition (I := I) e μ d hK F hF hFsupp hSrc hd]
  apply Finset.sum_congr rfl
  intro i hi
  have himage : chartMap (I := I) e i '' image (I := I) K i =
      e '' carrier (I := I) K i := by
    change (fun z => e ((extChartAt I i).symm z)) ''
      (extChartAt I i '' carrier (I := I) K i) = e '' carrier (I := I) K i
    calc
      _ = e '' (extChartAt I i).symm '' (extChartAt I i '' carrier (I := I) K i) :=
        (Set.image_image _ _ _).symm
      _ = e '' carrier (I := I) K i := congrArg (e '' ·)
        ((extChartAt I i).symm_image_image_of_subset_source
          (carrier_subset_source K i))
  rw [himage]
  have hset : MeasurableSet (e '' carrier (I := I) K i) :=
    ((carrier_compact hK i).image_of_continuousOn
      (e.continuousOn.mono (hSrc i hi))).measurableSet
  apply setLIntegral_congr_fun hset
  rintro y ⟨p, hp, rfl⟩
  change ENNReal.ofReal ((Riemannian.chartAtlasPOU I M) i (e.symm (e p))) * F (e.symm (e p)) * d (e p) =
    ENNReal.ofReal
      ((Riemannian.chartAtlasPOU I M) i ((extChartAt I i).symm (extChartAt I i (e.symm (e p))))) *
        F ((extChartAt I i).symm (extChartAt I i (e.symm (e p)))) * d (e p)
  rw [e.left_inv (hSrc i hi hp),
    (extChartAt I i).left_inv (carrier_subset_source K i hp)]

end DifferentialGeometry.Analysis.Integration.Measure.Chart.PartitionOfUnity

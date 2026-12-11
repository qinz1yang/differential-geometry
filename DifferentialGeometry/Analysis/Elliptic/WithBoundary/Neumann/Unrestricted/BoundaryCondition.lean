module

public import DifferentialGeometry.Analysis.Elliptic.WithBoundary.Neumann.Unrestricted.InteriorSupport
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.BoundaryContribution.GreenBoundaryIntegral
public import DifferentialGeometry.Analysis.Elliptic.WithBoundary.InteriorH1Density
public import DifferentialGeometry.Geometry.Boundary.SecondFundamentalForm
public import DifferentialGeometry.Geometry.Curvature.Riemann.Defs

@[expose] public section

open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Elliptic.WithBoundary.Neumann.Unrestricted





variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.BoundaryContribution
open DifferentialGeometry.Geometry.Operator.WithBoundary

private local instance : MeasurableSpace (EuclideanSpace ℝ (Fin n)) :=
  borel _
private local instance : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

abbrev BoundaryCondition.halfSpaceModel (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

variable [T2Space M] [CompactSpace M]

private lemma localDivergenceWithin_mul_pou_continuous
    (g : SmoothRiemannianMetric (BoundaryCondition.halfSpaceModel n) M) (α : M)
    (X : Cₛ^∞⟮(BoundaryCondition.halfSpaceModel n); EuclideanSpace ℝ (Fin n),
      (TangentSpace (BoundaryCondition.halfSpaceModel n) : M → Type _)⟯) :
    Continuous (fun x : M => Integration.DivergenceTheorem.WithBoundary.Divergence.localDivergenceWithin (I := BoundaryCondition.halfSpaceModel n) g α X x *
      ((chartAtlasPOU (BoundaryCondition.halfSpaceModel n) M) α : M → ℝ) x) := by
  classical
  set ρ : SmoothPartitionOfUnity M (BoundaryCondition.halfSpaceModel n) M (univ : Set M) :=
    chartAtlasPOU (BoundaryCondition.halfSpaceModel n) M with hρ_def
  have hρsub : ρ.IsSubordinate
      (fun α : M => (chartAt (EuclideanHalfSpace n) α).source) :=
    chartAtlasPOU_isSubordinate (BoundaryCondition.halfSpaceModel n) M
  have hsupp_each : tsupport ((ρ α : M → ℝ)) ⊆
      (chartAt (EuclideanHalfSpace n) α).source := hρsub α
  have hα_cont_on_source : ContinuousOn
      (Integration.DivergenceTheorem.WithBoundary.Divergence.localDivergenceWithin (I := BoundaryCondition.halfSpaceModel n) g α X)
      (chartAt (EuclideanHalfSpace n) α).source :=
    Integration.DivergenceTheorem.WithBoundary.Divergence.localDivergenceWithin_continuousOn (I := BoundaryCondition.halfSpaceModel n) g α X
  have hρα_cont : Continuous ((ρ α : M → ℝ)) := (ρ α).contMDiff.continuous
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ (chartAt (EuclideanHalfSpace n) α).source
  · have h_localDiv_at : ContinuousAt
        (Integration.DivergenceTheorem.WithBoundary.Divergence.localDivergenceWithin (I := BoundaryCondition.halfSpaceModel n) g α X) x :=
      (hα_cont_on_source x hx).continuousAt
        ((chartAt (EuclideanHalfSpace n) α).open_source.mem_nhds hx)
    exact h_localDiv_at.mul hρα_cont.continuousAt
  · have hx_nots : x ∉ tsupport ((ρ α : M → ℝ)) :=
      fun h => hx (hsupp_each h)
    have h_open : IsOpen (tsupport ((ρ α : M → ℝ)))ᶜ :=
      (isClosed_tsupport _).isOpen_compl
    have hev : (fun y : M => Integration.DivergenceTheorem.WithBoundary.Divergence.localDivergenceWithin (I := BoundaryCondition.halfSpaceModel n) g α X y *
          (ρ α : M → ℝ) y) =ᶠ[nhds x] (fun _ : M => (0 : ℝ)) := by
      filter_upwards [h_open.mem_nhds hx_nots] with y hy
      have hρy : (ρ α : M → ℝ) y = 0 := by
        by_contra hne
        exact hy (subset_tsupport _ hne)
      change Integration.DivergenceTheorem.WithBoundary.Divergence.localDivergenceWithin (I := BoundaryCondition.halfSpaceModel n) g α X y *
        (ρ α : M → ℝ) y = 0
      rw [hρy, mul_zero]
    exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm

noncomputable def divergenceGWithBoundaryPou
    (g : SmoothRiemannianMetric (BoundaryCondition.halfSpaceModel n) M)
    (X : Cₛ^∞⟮(BoundaryCondition.halfSpaceModel n); EuclideanSpace ℝ (Fin n),
      (TangentSpace (BoundaryCondition.halfSpaceModel n) : M → Type _)⟯) : M → ℝ :=
  fun x => ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := BoundaryCondition.halfSpaceModel n) (M := M),
    Integration.DivergenceTheorem.WithBoundary.Divergence.localDivergenceWithin (I := BoundaryCondition.halfSpaceModel n) g α X x *
      ((chartAtlasPOU (BoundaryCondition.halfSpaceModel n) M) α : M → ℝ) x

lemma divergence_g_with_boundary_pou_continuous
    (g : SmoothRiemannianMetric (BoundaryCondition.halfSpaceModel n) M)
    (X : Cₛ^∞⟮(BoundaryCondition.halfSpaceModel n); EuclideanSpace ℝ (Fin n),
      (TangentSpace (BoundaryCondition.halfSpaceModel n) : M → Type _)⟯) :
    Continuous (divergenceGWithBoundaryPou (n := n) (M := M) g X) := by
  classical
  unfold divergenceGWithBoundaryPou
  exact continuous_finsetSum _ (fun α _ =>
    localDivergenceWithin_mul_pou_continuous (n := n) (M := M) g α X)

private lemma divergence_g_with_boundary_mul_pou_chart_local_ae
    (g : SmoothRiemannianMetric (BoundaryCondition.halfSpaceModel n) M) (α : M)
    (X : Cₛ^∞⟮(BoundaryCondition.halfSpaceModel n); EuclideanSpace ℝ (Fin n),
      (TangentSpace (BoundaryCondition.halfSpaceModel n) : M → Type _)⟯) :
    (fun x : M => Integration.DivergenceTheorem.WithBoundary.Divergence.divergenceGWithBoundary (I := BoundaryCondition.halfSpaceModel n) g X x *
        ((chartAtlasPOU (BoundaryCondition.halfSpaceModel n) M) α : M → ℝ) x)
      =ᵐ[Integration.Measure.Chart.chartLocalMeasure (I := BoundaryCondition.halfSpaceModel n) g α]
      (fun x : M => Integration.DivergenceTheorem.WithBoundary.Divergence.localDivergenceWithin (I := BoundaryCondition.halfSpaceModel n) g α X x *
        ((chartAtlasPOU (BoundaryCondition.halfSpaceModel n) M) α : M → ℝ) x) := by
  classical
  set ρ : SmoothPartitionOfUnity M (BoundaryCondition.halfSpaceModel n) M (univ : Set M) :=
    chartAtlasPOU (BoundaryCondition.halfSpaceModel n) M with hρ_def
  have hρsub : ρ.IsSubordinate
      (fun α : M => (chartAt (EuclideanHalfSpace n) α).source) :=
    chartAtlasPOU_isSubordinate (BoundaryCondition.halfSpaceModel n) M
  have hsupp_each : tsupport ((ρ α : M → ℝ)) ⊆
      (chartAt (EuclideanHalfSpace n) α).source := hρsub α
  set bad : Set M := (chartAt (EuclideanHalfSpace n) α).source ∩
    (BoundaryCondition.halfSpaceModel n).boundary M with hbad_def
  have h_bad_measzero :
      Integration.Measure.Chart.chartLocalMeasure (I := BoundaryCondition.halfSpaceModel n) g α bad = 0 :=
    chartLocalMeasure_chart_boundary_zero (I := BoundaryCondition.halfSpaceModel n) g α
  refine MeasureTheory.ae_iff.mpr ?_
  apply MeasureTheory.measure_mono_null _ h_bad_measzero
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  by_cases hx_chart : x ∈ (chartAt (EuclideanHalfSpace n) α).source
  · by_cases hx_int : x ∈ (BoundaryCondition.halfSpaceModel n).interior M
    · exfalso; apply hx
      have hd_eq : Integration.DivergenceTheorem.WithBoundary.Divergence.divergenceGWithBoundary (I := BoundaryCondition.halfSpaceModel n) g X x =
          Integration.DivergenceTheorem.WithBoundary.Divergence.localDivergenceWithin (I := BoundaryCondition.halfSpaceModel n) g α X x :=
        Integration.DivergenceTheorem.WithBoundary.Divergence.voss_weyl_divergence_with_boundary_formula
          (I := BoundaryCondition.halfSpaceModel n) g α X hx_chart
      rw [hd_eq]
    · refine ⟨hx_chart, ?_⟩
      rw [← (BoundaryCondition.halfSpaceModel n).compl_interior]
      exact hx_int
  · exfalso; apply hx
    have hx_nots : x ∉ tsupport ((ρ α : M → ℝ)) :=
      fun h => hx_chart (hsupp_each h)
    have hρ_zero : ((chartAtlasPOU (BoundaryCondition.halfSpaceModel n) M) α : M → ℝ) x = 0 := by
      by_contra hne
      exact hx_nots (subset_tsupport _ hne)
    rw [hρ_zero, mul_zero, mul_zero]

lemma divergence_g_with_boundary_ae_pou
    (g : SmoothRiemannianMetric (BoundaryCondition.halfSpaceModel n) M)
    (X : Cₛ^∞⟮(BoundaryCondition.halfSpaceModel n); EuclideanSpace ℝ (Fin n),
      (TangentSpace (BoundaryCondition.halfSpaceModel n) : M → Type _)⟯) :
    (fun x : M => Integration.DivergenceTheorem.WithBoundary.Divergence.divergenceGWithBoundary (I := BoundaryCondition.halfSpaceModel n) g X x)
      =ᵐ[riemannianVolumeMeasure (I := BoundaryCondition.halfSpaceModel n) (M := M) g]
      divergenceGWithBoundaryPou (n := n) (M := M) g X := by
  classical
  set ρ : SmoothPartitionOfUnity M (BoundaryCondition.halfSpaceModel n) M (univ : Set M) :=
    chartAtlasPOU (BoundaryCondition.halfSpaceModel n) M with hρ_def
  set S : Finset M := Integration.Measure.Family.chartAtlasPOUFinset (I := BoundaryCondition.halfSpaceModel n) (M := M) with hS_def
  have hVol_eq :
      (riemannianVolumeMeasure (I := BoundaryCondition.halfSpaceModel n) (M := M) g) =
        ∑ α ∈ S,
          (Integration.Measure.Chart.chartLocalMeasure (I := BoundaryCondition.halfSpaceModel n) g α).withDensity
            (fun x : M => ENNReal.ofReal ((ρ α : M → ℝ) x)) := by
    rw [hS_def]; exact Integration.Measure.Family.riemannianVolumeMeasure_eq_finset_sum (I := BoundaryCondition.halfSpaceModel n) (M := M) g
  refine (Filter.EventuallyEq.refl _ _).trans ?_
  show (fun x : M => Integration.DivergenceTheorem.WithBoundary.Divergence.divergenceGWithBoundary (I := BoundaryCondition.halfSpaceModel n) g X x)
      =ᵐ[riemannianVolumeMeasure (I := BoundaryCondition.halfSpaceModel n) (M := M) g]
      divergenceGWithBoundaryPou (n := n) (M := M) g X
  rw [hVol_eq]
  rw [Filter.EventuallyEq, ae_finsetSum_measure_iff]
  intro α _hα
  have hρα_meas : Measurable
      (fun y : M => ENNReal.ofReal ((ρ α : M → ℝ) y)) :=
    ENNReal.measurable_ofReal.comp (ρ α).contMDiff.continuous.measurable
  rw [ae_withDensity_iff hρα_meas]
  have hae_per_α :
      (fun x : M => Integration.DivergenceTheorem.WithBoundary.Divergence.divergenceGWithBoundary (I := BoundaryCondition.halfSpaceModel n) g X x *
          ((chartAtlasPOU (BoundaryCondition.halfSpaceModel n) M) α : M → ℝ) x)
        =ᵐ[Integration.Measure.Chart.chartLocalMeasure (I := BoundaryCondition.halfSpaceModel n) g α]
        (fun x : M => Integration.DivergenceTheorem.WithBoundary.Divergence.localDivergenceWithin (I := BoundaryCondition.halfSpaceModel n) g α X x *
          ((chartAtlasPOU (BoundaryCondition.halfSpaceModel n) M) α : M → ℝ) x) :=
    divergence_g_with_boundary_mul_pou_chart_local_ae (n := n) (M := M) g α X
  have hsupp_each :
      tsupport ((ρ α : M → ℝ)) ⊆
        (chartAt (EuclideanHalfSpace n) α).source := by
    have hρsub : ρ.IsSubordinate
        (fun α : M => (chartAt (EuclideanHalfSpace n) α).source) :=
      chartAtlasPOU_isSubordinate (BoundaryCondition.halfSpaceModel n) M
    exact hρsub α
  set bad : Set M := (chartAt (EuclideanHalfSpace n) α).source ∩
    (BoundaryCondition.halfSpaceModel n).boundary M with hbad_def
  have h_bad_measzero :
      Integration.Measure.Chart.chartLocalMeasure (I := BoundaryCondition.halfSpaceModel n) g α bad = 0 :=
    chartLocalMeasure_chart_boundary_zero (I := BoundaryCondition.halfSpaceModel n) g α
  refine MeasureTheory.ae_iff.mpr ?_
  apply MeasureTheory.measure_mono_null _ h_bad_measzero
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  rw [Classical.not_imp] at hx
  obtain ⟨hρne, hne⟩ := hx
  by_cases hx_chart : x ∈ (chartAt (EuclideanHalfSpace n) α).source
  · by_cases hx_int : x ∈ (BoundaryCondition.halfSpaceModel n).interior M
    · exfalso
      apply hne
      unfold divergenceGWithBoundaryPou
      have h_sum_collapse : ∑ β ∈ S,
            Integration.DivergenceTheorem.WithBoundary.Divergence.localDivergenceWithin (I := BoundaryCondition.halfSpaceModel n) g β X x *
              ((chartAtlasPOU (BoundaryCondition.halfSpaceModel n) M) β : M → ℝ) x =
            Integration.DivergenceTheorem.WithBoundary.Divergence.divergenceGWithBoundary (I := BoundaryCondition.halfSpaceModel n) g X x := by
        have h_each : ∀ β ∈ S,
            Integration.DivergenceTheorem.WithBoundary.Divergence.localDivergenceWithin (I := BoundaryCondition.halfSpaceModel n) g β X x *
              ((chartAtlasPOU (BoundaryCondition.halfSpaceModel n) M) β : M → ℝ) x =
            Integration.DivergenceTheorem.WithBoundary.Divergence.divergenceGWithBoundary (I := BoundaryCondition.halfSpaceModel n) g X x *
              ((chartAtlasPOU (BoundaryCondition.halfSpaceModel n) M) β : M → ℝ) x := by
          intro β _hβ
          set w : ℝ := ((chartAtlasPOU (BoundaryCondition.halfSpaceModel n) M) β : M → ℝ) x with hw
          by_cases hβ_support : w = 0
          · rw [hβ_support, mul_zero, mul_zero]
          · have hx_in_support : x ∈ tsupport ((ρ β : M → ℝ)) :=
              subset_tsupport _ hβ_support
            have hβsub : ρ.IsSubordinate
                (fun β : M => (chartAt (EuclideanHalfSpace n) β).source) :=
              chartAtlasPOU_isSubordinate (BoundaryCondition.halfSpaceModel n) M
            have hx_chart_β : x ∈ (chartAt (EuclideanHalfSpace n) β).source :=
              hβsub β hx_in_support
            have hd_eq :
                Integration.DivergenceTheorem.WithBoundary.Divergence.divergenceGWithBoundary (I := BoundaryCondition.halfSpaceModel n) g X x =
                  Integration.DivergenceTheorem.WithBoundary.Divergence.localDivergenceWithin (I := BoundaryCondition.halfSpaceModel n) g β X x :=
              Integration.DivergenceTheorem.WithBoundary.Divergence.voss_weyl_divergence_with_boundary_formula
                (I := BoundaryCondition.halfSpaceModel n) g β X hx_chart_β
            rw [hd_eq]
        rw [Finset.sum_congr rfl h_each]
        rw [← Finset.mul_sum]
        have h_support_subset :
            Function.support (fun β : M => (ρ β : M → ℝ) x) ⊆ (S : Set M) := by
          intro β hβ
          by_contra hβS
          have hzero :
              ((chartAtlasPOU (BoundaryCondition.halfSpaceModel n) M) β : M → ℝ) x = 0 :=
            Integration.Measure.Family.chartAtlasPOU_weight_zero_of_notMem
              (I := BoundaryCondition.halfSpaceModel n) (M := M) hβS x
          exact hβ hzero
        have h_finsum_eq_sum :
            (∑ᶠ β : M, (ρ β : M → ℝ) x) =
              ∑ β ∈ S, (ρ β : M → ℝ) x :=
          finsum_eq_sum_of_support_subset _ h_support_subset
        have h_sum_one : (∑ᶠ β : M, (ρ β : M → ℝ) x) = 1 :=
          ρ.sum_eq_one (Set.mem_univ x)
        rw [← h_finsum_eq_sum, h_sum_one, mul_one]
      exact h_sum_collapse.symm
    · refine ⟨hx_chart, ?_⟩
      rw [← (BoundaryCondition.halfSpaceModel n).compl_interior]
      exact hx_int
  · exfalso
    apply hρne
    have hx_nots : x ∉ tsupport ((ρ α : M → ℝ)) :=
      fun h => hx_chart (hsupp_each h)
    have hρ_zero : ((chartAtlasPOU (BoundaryCondition.halfSpaceModel n) M) α : M → ℝ) x = 0 := by
      by_contra hne'
      exact hx_nots (subset_tsupport _ hne')
    rw [hρ_zero]
    simp

noncomputable def UnrestrictedSmoothScalar.oneSubLapClassicalRep
    {g : SmoothRiemannianMetric (BoundaryCondition.halfSpaceModel n) M} (u : UnrestrictedSmoothScalar g) : M → ℝ :=
  fun x => u.toFun x -
    divergenceGWithBoundaryPou (n := n) (M := M) g
      (gradFunSection (M := M) (n := n) g u.smooth) x

lemma UnrestrictedSmoothScalar.oneSubLapClassicalRep_continuous
    {g : SmoothRiemannianMetric (BoundaryCondition.halfSpaceModel n) M} (u : UnrestrictedSmoothScalar g) :
    Continuous (u.oneSubLapClassicalRep) := by
  unfold UnrestrictedSmoothScalar.oneSubLapClassicalRep
  exact u.smooth.continuous.sub
    (divergence_g_with_boundary_pou_continuous (n := n) (M := M) g
      (gradFunSection (M := M) (n := n) g u.smooth))

lemma UnrestrictedSmoothScalar.oneSubLapClassicalRep_memLp
    {g : SmoothRiemannianMetric (BoundaryCondition.halfSpaceModel n) M} (u : UnrestrictedSmoothScalar g) :
    MemLp u.oneSubLapClassicalRep 2
      (riemannianVolumeMeasure (I := BoundaryCondition.halfSpaceModel n) (M := M) g) := by
  have : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (I := BoundaryCondition.halfSpaceModel n) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := BoundaryCondition.halfSpaceModel n) (M := M) g
  exact u.oneSubLapClassicalRep_continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

noncomputable def UnrestrictedSmoothScalar.oneSubLapClassicalLp
    {g : SmoothRiemannianMetric (BoundaryCondition.halfSpaceModel n) M} (u : UnrestrictedSmoothScalar g) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := BoundaryCondition.halfSpaceModel n) (M := M) g) :=
  u.oneSubLapClassicalRep_memLp.toLp _

lemma UnrestrictedSmoothScalar.coeFn_oneSubLapClassicalLp
    {g : SmoothRiemannianMetric (BoundaryCondition.halfSpaceModel n) M} (u : UnrestrictedSmoothScalar g) :
    (u.oneSubLapClassicalLp :
      Lp ℝ 2 (riemannianVolumeMeasure (I := BoundaryCondition.halfSpaceModel n) (M := M) g)) =ᵐ[
        riemannianVolumeMeasure (I := BoundaryCondition.halfSpaceModel n) (M := M) g]
      u.oneSubLapClassicalRep :=
  MemLp.coeFn_toLp u.oneSubLapClassicalRep_memLp

lemma UnrestrictedSmoothScalar.oneSubLapClassicalLp_ae_oneSubLap
    {g : SmoothRiemannianMetric (BoundaryCondition.halfSpaceModel n) M} (u : UnrestrictedSmoothScalar g) :
    (u.oneSubLapClassicalLp :
      Lp ℝ 2 (riemannianVolumeMeasure (I := BoundaryCondition.halfSpaceModel n) (M := M) g)) =ᵐ[
        riemannianVolumeMeasure (I := BoundaryCondition.halfSpaceModel n) (M := M) g]
      (fun x : M => u.toFun x - ΔGClassical (M := M) (n := n) g u.smooth x) := by
  have hcoe := u.coeFn_oneSubLapClassicalLp
  have hpou := divergence_g_with_boundary_ae_pou (n := n) (M := M) g
    (gradFunSection (M := M) (n := n) g u.smooth)
  filter_upwards [hcoe, hpou] with x hcoe_x hpou_x
  rw [hcoe_x]
  change u.toFun x -
      divergenceGWithBoundaryPou (n := n) (M := M) g
        (gradFunSection (M := M) (n := n) g u.smooth) x =
      u.toFun x - ΔGClassical (M := M) (n := n) g u.smooth x
  rw [show ΔGClassical (M := M) (n := n) g u.smooth x =
      Integration.DivergenceTheorem.WithBoundary.Divergence.divergenceGWithBoundary (I := BoundaryCondition.halfSpaceModel n) g
        (gradFunSection (M := M) (n := n) g u.smooth) x from rfl]
  rw [hpou_x]

theorem unrestrictedSmoothScalarH1Inner_eq_integral_oneSubLapClassical_mul_neumann
    {g : SmoothRiemannianMetric (BoundaryCondition.halfSpaceModel n) M}
    (u v : UnrestrictedSmoothScalar g)
    (h_neumann : ∀ x : (BoundaryCondition.halfSpaceModel n).boundary M,
      g.inner x.val
        (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal (I := BoundaryCondition.halfSpaceModel n) (M := M) g x :
          TangentSpace _ x.val)
        (gradFun (I := BoundaryCondition.halfSpaceModel n) g u.toFun x.val) = 0) :
    unrestrictedSmoothScalarH1Inner u v =
      ∫ x, (u.toFun x -
              ΔGClassical (M := M) (n := n) g u.smooth x) *
            v.toFun x
        ∂(riemannianVolumeMeasure (I := BoundaryCondition.halfSpaceModel n) (M := M) g) := by
  classical
  have : IsFiniteMeasure
      (riemannianVolumeMeasure (I := BoundaryCondition.halfSpaceModel n) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := BoundaryCondition.halfSpaceModel n) (M := M) g
  have h_green :=
    green_first_eq_boundary_surface_integral (M := M) (n := n) g v.smooth u.smooth
  have h_bdy_zero : ∀ x : (BoundaryCondition.halfSpaceModel n).boundary M,
      v.toFun x.val *
        g.inner x.val
          (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal (I := BoundaryCondition.halfSpaceModel n) (M := M) g x :
            TangentSpace _ x.val)
          (gradFun (I := BoundaryCondition.halfSpaceModel n) g u.toFun x.val) = 0 := by
    intro x
    rw [h_neumann x, mul_zero]
  have h_bdy_int_zero :
      ∫ x : (BoundaryCondition.halfSpaceModel n).boundary M,
          v.toFun x.val *
            g.inner x.val
              (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal (I := BoundaryCondition.halfSpaceModel n) (M := M) g x :
                TangentSpace _ x.val)
              (gradFun (I := BoundaryCondition.halfSpaceModel n) g u.toFun x.val)
        ∂(DifferentialGeometry.Geometry.Boundary.surfaceMeasure (I := BoundaryCondition.halfSpaceModel n) (M := M) g) = 0 := by
    rw [show (fun x : (BoundaryCondition.halfSpaceModel n).boundary M =>
        v.toFun x.val *
          g.inner x.val
            (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal (I := BoundaryCondition.halfSpaceModel n) (M := M) g x :
              TangentSpace _ x.val)
            (gradFun (I := BoundaryCondition.halfSpaceModel n) g u.toFun x.val)) =
        (fun _ : (BoundaryCondition.halfSpaceModel n).boundary M => (0 : ℝ)) from funext h_bdy_zero]
    exact integral_zero _ _
  rw [h_bdy_int_zero] at h_green
  have h_symm : ∀ x : M,
      g.inner x (gradFun (I := BoundaryCondition.halfSpaceModel n) g v.toFun x)
        (gradFun (I := BoundaryCondition.halfSpaceModel n) g u.toFun x) =
        g.inner x (gradFun (I := BoundaryCondition.halfSpaceModel n) g u.toFun x)
          (gradFun (I := BoundaryCondition.halfSpaceModel n) g v.toFun x) := by
    intro x; exact g.symm x _ _
  have h_int_symm :
      ∫ x, g.inner x (gradFun (I := BoundaryCondition.halfSpaceModel n) g v.toFun x)
            (gradFun (I := BoundaryCondition.halfSpaceModel n) g u.toFun x)
          ∂(riemannianVolumeMeasure (I := BoundaryCondition.halfSpaceModel n) (M := M) g) =
        ∫ x, g.inner x (gradFun (I := BoundaryCondition.halfSpaceModel n) g u.toFun x)
              (gradFun (I := BoundaryCondition.halfSpaceModel n) g v.toFun x)
          ∂(riemannianVolumeMeasure (I := BoundaryCondition.halfSpaceModel n) (M := M) g) :=
    integral_congr_ae (Filter.Eventually.of_forall h_symm)
  rw [h_int_symm] at h_green
  have h_green' := h_green
  have h_grad_eq :
      ∫ x, g.inner x (gradFun (I := BoundaryCondition.halfSpaceModel n) g u.toFun x)
            (gradFun (I := BoundaryCondition.halfSpaceModel n) g v.toFun x)
          ∂(riemannianVolumeMeasure (I := BoundaryCondition.halfSpaceModel n) (M := M) g) =
        -∫ x, v.toFun x *
              ΔGClassical (M := M) (n := n) g u.smooth x
            ∂(riemannianVolumeMeasure (I := BoundaryCondition.halfSpaceModel n) (M := M) g) := by
    linarith [h_green']
  unfold unrestrictedSmoothScalarH1Inner
  have hu_cont : Continuous u.toFun := u.smooth.continuous
  have hv_cont : Continuous v.toFun := v.smooth.continuous
  have h_uv_int : Integrable (fun x : M => u.toFun x * v.toFun x)
      (riemannianVolumeMeasure (I := BoundaryCondition.halfSpaceModel n) (M := M) g) :=
    (hu_cont.mul hv_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hΔu_pou_cont : Continuous
      (divergenceGWithBoundaryPou (n := n) (M := M) g
        (gradFunSection (M := M) (n := n) g u.smooth)) :=
    divergence_g_with_boundary_pou_continuous (n := n) (M := M) g _
  have hvΔu_pou_int : Integrable
      (fun x : M => v.toFun x *
        divergenceGWithBoundaryPou (n := n) (M := M) g
          (gradFunSection (M := M) (n := n) g u.smooth) x)
      (riemannianVolumeMeasure (I := BoundaryCondition.halfSpaceModel n) (M := M) g) :=
    (hv_cont.mul hΔu_pou_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpou_ae :
      (fun x : M => ΔGClassical (M := M) (n := n) g u.smooth x)
        =ᵐ[riemannianVolumeMeasure (I := BoundaryCondition.halfSpaceModel n) (M := M) g]
      divergenceGWithBoundaryPou (n := n) (M := M) g
        (gradFunSection (M := M) (n := n) g u.smooth) :=
    divergence_g_with_boundary_ae_pou (n := n) (M := M) g _
  have hvΔu_int : Integrable
      (fun x : M => v.toFun x *
        ΔGClassical (M := M) (n := n) g u.smooth x)
      (riemannianVolumeMeasure (I := BoundaryCondition.halfSpaceModel n) (M := M) g) := by
    refine hvΔu_pou_int.congr ?_
    filter_upwards [hpou_ae] with x hx
    rw [hx]
  have hpt : ∀ x : M,
      (u.toFun x -
          ΔGClassical (M := M) (n := n) g u.smooth x) *
          v.toFun x =
        u.toFun x * v.toFun x -
          v.toFun x *
            ΔGClassical (M := M) (n := n) g u.smooth x := by
    intro x; ring
  rw [show (fun x : M =>
        (u.toFun x -
          ΔGClassical (M := M) (n := n) g u.smooth x) *
          v.toFun x) =
      (fun x : M =>
          u.toFun x * v.toFun x -
            v.toFun x *
              ΔGClassical (M := M) (n := n) g u.smooth x)
      from funext hpt]
  rw [integral_sub h_uv_int hvΔu_int]
  rw [h_grad_eq]
  ring

theorem unrestrictedSmoothScalarH1Inner_eq_lpInner_oneSubLapClassical_neumann
    {g : SmoothRiemannianMetric (BoundaryCondition.halfSpaceModel n) M}
    (u v : UnrestrictedSmoothScalar g)
    (h_neumann : ∀ x : (BoundaryCondition.halfSpaceModel n).boundary M,
      g.inner x.val
        (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal (I := BoundaryCondition.halfSpaceModel n) (M := M) g x :
          TangentSpace _ x.val)
        (gradFun (I := BoundaryCondition.halfSpaceModel n) g u.toFun x.val) = 0) :
    unrestrictedSmoothScalarH1Inner u v =
      ⟪u.oneSubLapClassicalLp, smoothToLpUnrestricted g v⟫_ℝ := by
  rw [unrestrictedSmoothScalarH1Inner_eq_integral_oneSubLapClassical_mul_neumann
    (u := u) (v := v) h_neumann]
  rw [MeasureTheory.L2.inner_def (𝕜 := ℝ)]
  have hae_lhs := u.oneSubLapClassicalLp_ae_oneSubLap
  have hae_rhs : (smoothToLpUnrestricted g v :
        Lp ℝ 2 (riemannianVolumeMeasure (I := BoundaryCondition.halfSpaceModel n) (M := M) g)) =ᵐ[
        riemannianVolumeMeasure (I := BoundaryCondition.halfSpaceModel n) (M := M) g]
        v.toFun :=
    MemLp.coeFn_toLp v.memLp_two
  refine integral_congr_ae ?_
  filter_upwards [hae_lhs, hae_rhs] with x hl hr
  rw [hl, hr]
  show (u.toFun x -
        ΔGClassical (M := M) (n := n) g u.smooth x) * v.toFun x = _
  rw [show @inner ℝ _ _
        (u.toFun x -
            ΔGClassical (M := M) (n := n) g u.smooth x)
        (v.toFun x) =
      v.toFun x *
        (u.toFun x -
            ΔGClassical (M := M) (n := n) g u.smooth x)
      from RCLike.inner_apply _ _]
  ring

theorem unrestrictedSmoothScalar_bilin_eq_lpFunctional_smooth_neumann
    {g : SmoothRiemannianMetric (BoundaryCondition.halfSpaceModel n) M}
    (u v : UnrestrictedSmoothScalar g)
    (h_neumann : ∀ x : (BoundaryCondition.halfSpaceModel n).boundary M,
      g.inner x.val
        (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal (I := BoundaryCondition.halfSpaceModel n) (M := M) g x :
          TangentSpace _ x.val)
        (gradFun (I := BoundaryCondition.halfSpaceModel n) g u.toFun x.val) = 0) :
    unrestrictedH1ComplBilin g
        (smoothToUnrestrictedH1Compl g u)
        (smoothToUnrestrictedH1Compl g v) =
      lpFunctionalCLMUnrestricted g u.oneSubLapClassicalLp
        (smoothToUnrestrictedH1Compl g v) := by
  rw [unrestrictedH1ComplBilin_smoothToUnrestrictedH1Compl_smoothToUnrestrictedH1Compl,
    unrestrictedSmoothScalarH1Inner_eq_lpInner_oneSubLapClassical_neumann
      (u := u) (v := v) h_neumann]
  rw [lpFunctionalCLMUnrestricted_apply,
    unrestrictedH1ComplToLp_smoothToUnrestrictedH1Compl]
  exact real_inner_comm _ _

theorem smoothToUnrestrictedH1Compl_bilin_eq_lpFunctional_neumann
    {g : SmoothRiemannianMetric (BoundaryCondition.halfSpaceModel n) M}
    (u : UnrestrictedSmoothScalar g)
    (h_neumann : ∀ x : (BoundaryCondition.halfSpaceModel n).boundary M,
      g.inner x.val
        (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal (I := BoundaryCondition.halfSpaceModel n) (M := M) g x :
          TangentSpace _ x.val)
        (gradFun (I := BoundaryCondition.halfSpaceModel n) g u.toFun x.val) = 0)
    (w : UnrestrictedH1Compl g) :
    unrestrictedH1ComplBilin g (smoothToUnrestrictedH1Compl g u) w =
      lpFunctionalCLMUnrestricted g u.oneSubLapClassicalLp w := by
  let L : UnrestrictedH1Compl g → ℝ := fun w =>
    unrestrictedH1ComplBilin g (smoothToUnrestrictedH1Compl g u) w
  let R : UnrestrictedH1Compl g → ℝ := fun w =>
    lpFunctionalCLMUnrestricted g u.oneSubLapClassicalLp w
  change L w = R w
  have hL_cont : Continuous L :=
    (unrestrictedH1ComplBilin g (smoothToUnrestrictedH1Compl g u)).continuous
  have hR_cont : Continuous R :=
    (lpFunctionalCLMUnrestricted g u.oneSubLapClassicalLp).continuous
  have hLR_smooth :
      L ∘ (smoothToUnrestrictedH1Compl g) = R ∘ (smoothToUnrestrictedH1Compl g) := by
    funext v
    exact unrestrictedSmoothScalar_bilin_eq_lpFunctional_smooth_neumann
      u v h_neumann
  exact congrFun
    ((denseRange_smoothToUnrestrictedH1Compl g).equalizer hL_cont hR_cont
      hLR_smooth) w

theorem smoothToUnrestrictedH1Compl_eq_unrestrictedNeumannResolvent_oneSubLap_neumann
    {g : SmoothRiemannianMetric (BoundaryCondition.halfSpaceModel n) M}
    (u : UnrestrictedSmoothScalar g)
    (h_neumann : ∀ x : (BoundaryCondition.halfSpaceModel n).boundary M,
      g.inner x.val
        (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal (I := BoundaryCondition.halfSpaceModel n) (M := M) g x :
          TangentSpace _ x.val)
        (gradFun (I := BoundaryCondition.halfSpaceModel n) g u.toFun x.val) = 0) :
    smoothToUnrestrictedH1Compl g u =
      unrestrictedNeumannResolvent g u.oneSubLapClassicalLp := by
  apply ext_inner_right ℝ
  intro w
  rw [show ⟪smoothToUnrestrictedH1Compl g u, w⟫_ℝ =
        unrestrictedH1ComplBilin g (smoothToUnrestrictedH1Compl g u) w from rfl]
  rw [smoothToUnrestrictedH1Compl_bilin_eq_lpFunctional_neumann
    u h_neumann w]
  rw [unrestrictedNeumannResolvent_inner_eq_lpFunctional]
  rw [lpFunctionalCLMUnrestricted_apply]





end DifferentialGeometry.Analysis.Elliptic.WithBoundary.Neumann.Unrestricted

end

section H1ComplSource

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Elliptic.WithBoundary.Neumann.Unrestricted





variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]

abbrev BoundaryCondition.H1Compl.halfSpaceModel (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

variable [T2Space M] [CompactSpace M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

abbrev SmoothScalarNeumann (g : SmoothRiemannianMetric (BoundaryCondition.H1Compl.halfSpaceModel n) M) :=
  InteriorSmoothScalar g

abbrev H1ComplNeumann (g : SmoothRiemannianMetric (BoundaryCondition.H1Compl.halfSpaceModel n) M) :=
  H1ComplInterior g

noncomputable def smoothToH1ComplNeumann
    (g : SmoothRiemannianMetric (BoundaryCondition.H1Compl.halfSpaceModel n) M) :
    SmoothScalarNeumann g →L[ℝ] H1ComplNeumann g :=
  smoothToH1ComplInterior g

noncomputable def smoothToLpNeumann (g : SmoothRiemannianMetric (BoundaryCondition.H1Compl.halfSpaceModel n) M) :
    SmoothScalarNeumann g →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := BoundaryCondition.H1Compl.halfSpaceModel n) (M := M) g) :=
  smoothToLpInterior g

noncomputable def H1ComplNeumannToLp (g : SmoothRiemannianMetric (BoundaryCondition.H1Compl.halfSpaceModel n) M) :
    H1ComplNeumann g →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := BoundaryCondition.H1Compl.halfSpaceModel n) (M := M) g) :=
  H1ComplInteriorToLp g

@[simp] lemma H1ComplNeumannToLp_smoothToH1ComplNeumann
    (g : SmoothRiemannianMetric (BoundaryCondition.H1Compl.halfSpaceModel n) M)
    (f : SmoothScalarNeumann g) :
    H1ComplNeumannToLp g (smoothToH1ComplNeumann g f) = smoothToLpNeumann g f :=
  H1ComplInteriorToLp_smoothToH1ComplInterior g f

noncomputable def resolventNeumann
    (g : SmoothRiemannianMetric (BoundaryCondition.H1Compl.halfSpaceModel n) M) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := BoundaryCondition.H1Compl.halfSpaceModel n) (M := M) g) →L[ℝ]
      H1ComplNeumann g :=
  resolventInterior g

theorem resolventNeumann_inner_eq_lpFunctional
    (g : SmoothRiemannianMetric (BoundaryCondition.H1Compl.halfSpaceModel n) M)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := BoundaryCondition.H1Compl.halfSpaceModel n) (M := M) g))
    (v : H1ComplNeumann g) :
    ⟪resolventNeumann g f, v⟫_ℝ = ⟪H1ComplNeumannToLp g v, f⟫_ℝ :=
  resolventInterior_inner_eq_lpFunctional g f v

theorem smoothToH1ComplNeumann_eq_resolventNeumann_oneSubLap
    {g : SmoothRiemannianMetric (BoundaryCondition.H1Compl.halfSpaceModel n) M}
    (u : SmoothScalarNeumann g) :
    smoothToH1ComplNeumann g u = resolventNeumann g u.oneSubLapClassicalLp :=
  smoothToH1ComplInterior_eq_resolventInterior_oneSubLap u





end DifferentialGeometry.Analysis.Elliptic.WithBoundary.Neumann.Unrestricted

end

end H1ComplSource

section ReillySource

open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Elliptic.WithBoundary.Neumann.Unrestricted





variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.BoundaryContribution
open DifferentialGeometry.Geometry.Operator.WithBoundary
open DifferentialGeometry.Geometry.Curvature

private local instance instMeasurableSpaceM : MeasurableSpace M := borel M

private local instance instBorelSpaceM :
    @BorelSpace M _ (borel M) := letI : MeasurableSpace M := borel M; ⟨rfl⟩

private local instance instMeasurableSpaceModel :
    MeasurableSpace (EuclideanSpace ℝ (Fin n)) := borel _

private local instance instBorelSpaceModel :
    @BorelSpace (EuclideanSpace ℝ (Fin n)) _ (borel _) := ⟨rfl⟩

abbrev BoundaryCondition.Reilly.halfSpaceModel (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

variable [T2Space M] [CompactSpace M]

theorem reilly_identity_of_bochner_green_boundary_decomposition
    (g : SmoothRiemannianMetric (BoundaryCondition.Reilly.halfSpaceModel n) M)
    {f : M → ℝ} (hf : ContMDiff (BoundaryCondition.Reilly.halfSpaceModel n) 𝓘(ℝ, ℝ) ∞ f)
    (h_normGradSq_smooth :
      ContMDiff (BoundaryCondition.Reilly.halfSpaceModel n) 𝓘(ℝ, ℝ) ∞
        (normGradSqFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f))
    (νChart : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (bdryGrad :
      DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (BoundaryCondition.Reilly.halfSpaceModel n) M →
        DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryE
          (E := EuclideanSpace ℝ (Fin n)) (H := EuclideanHalfSpace n)
          (I := BoundaryCondition.Reilly.halfSpaceModel n))
    (bdryLap : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (BoundaryCondition.Reilly.halfSpaceModel n) M → ℝ)
    (boundaryNormalDeriv : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (BoundaryCondition.Reilly.halfSpaceModel n) M → ℝ)
    (h_bochner : ∀ x : M,
      ΔGClassical (M := M) (n := n) g h_normGradSq_smooth x =
        2 * frobeniusSqFun (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M)
              (hessFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f) x +
          2 * ricciFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g x
                (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f x)
                (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f x) +
          2 * g.inner x
                (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f x)
                (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g
                  (ΔGClassical (M := M) (n := n) g hf) x))
    (h_div_thm_normGradSq :
      ∫ x, ΔGClassical (M := M) (n := n) g h_normGradSq_smooth x
          ∂(riemannianVolumeMeasure (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g) =
        ∫ x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (BoundaryCondition.Reilly.halfSpaceModel n) M,
          g.inner x.val
            (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g x :
              TangentSpace _ x.val)
            (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g
              (normGradSqFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f) x.val)
          ∂(DifferentialGeometry.Geometry.Boundary.surfaceMeasure (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g))
    (h_green_lap :
      ∫ x, (ΔGClassical (M := M) (n := n) g hf x)^2
          ∂(riemannianVolumeMeasure (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g) +
        ∫ x, g.inner x
              (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g
                (ΔGClassical (M := M) (n := n) g hf) x)
              (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f x)
          ∂(riemannianVolumeMeasure (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g) =
        ∫ x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (BoundaryCondition.Reilly.halfSpaceModel n) M,
          (ΔGClassical (M := M) (n := n) g hf) x.val *
            g.inner x.val
              (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g x :
                TangentSpace _ x.val)
              (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f x.val)
          ∂(DifferentialGeometry.Geometry.Boundary.surfaceMeasure (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g))
    (h_normalDeriv :
      ∀ x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (BoundaryCondition.Reilly.halfSpaceModel n) M,
        boundaryNormalDeriv x =
          g.inner x.val
            (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g x :
              TangentSpace _ x.val)
            (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f x.val))
    (h_codazzi_boundary :
      ∫ x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (BoundaryCondition.Reilly.halfSpaceModel n) M,
        g.inner x.val
          (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g x :
            TangentSpace _ x.val)
          (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g
            (normGradSqFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f) x.val)
        ∂(DifferentialGeometry.Geometry.Boundary.surfaceMeasure (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g) =
      2 * (∫ x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (BoundaryCondition.Reilly.halfSpaceModel n) M,
              (ΔGClassical (M := M) (n := n) g hf) x.val *
                boundaryNormalDeriv x
              ∂(DifferentialGeometry.Geometry.Boundary.surfaceMeasure (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g)) -
      2 * (∫ x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (BoundaryCondition.Reilly.halfSpaceModel n) M,
              DifferentialGeometry.Geometry.Boundary.secondFundamentalFormBoundary (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g x νChart
                (bdryGrad x) (bdryGrad x)
              ∂(DifferentialGeometry.Geometry.Boundary.surfaceMeasure (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g)) +
      4 * (∫ x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (BoundaryCondition.Reilly.halfSpaceModel n) M,
              boundaryNormalDeriv x * bdryLap x
              ∂(DifferentialGeometry.Geometry.Boundary.surfaceMeasure (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g)))
    (h_int_hess :
      Integrable (fun x : M =>
        frobeniusSqFun (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M)
          (hessFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f) x)
        (riemannianVolumeMeasure (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g))
    (h_int_ric :
      Integrable (fun x : M =>
        ricciFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g x
          (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f x)
          (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f x))
        (riemannianVolumeMeasure (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g))
    (h_int_innerGradΔ :
      Integrable (fun x : M =>
        g.inner x
          (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f x)
          (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g
            (ΔGClassical (M := M) (n := n) g hf) x))
        (riemannianVolumeMeasure (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g))
    (h_int_lap_sq :
      Integrable (fun x : M =>
        (ΔGClassical (M := M) (n := n) g hf x)^2)
        (riemannianVolumeMeasure (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g)) :
    ∫ x, ((ΔGClassical (M := M) (n := n) g hf x)^2 -
            frobeniusSqFun (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M)
              (hessFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f) x)
        ∂(riemannianVolumeMeasure (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g) =
      ∫ x, ricciFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g x
              (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f x)
              (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f x)
          ∂(riemannianVolumeMeasure (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g) +
        (∫ x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (BoundaryCondition.Reilly.halfSpaceModel n) M,
            DifferentialGeometry.Geometry.Boundary.secondFundamentalFormBoundary (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g x νChart
              (bdryGrad x) (bdryGrad x)
            ∂(DifferentialGeometry.Geometry.Boundary.surfaceMeasure (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g)) -
        2 * (∫ x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (BoundaryCondition.Reilly.halfSpaceModel n) M,
              boundaryNormalDeriv x * bdryLap x
              ∂(DifferentialGeometry.Geometry.Boundary.surfaceMeasure (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g)) := by
  classical
  set μ : Measure M := riemannianVolumeMeasure (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g with hμ_def
  set σ : Measure (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (BoundaryCondition.Reilly.halfSpaceModel n) M) :=
    DifferentialGeometry.Geometry.Boundary.surfaceMeasure (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g with hσ_def
  set HessSq : M → ℝ :=
    fun x => frobeniusSqFun (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M)
      (hessFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f) x with hHessSq_def
  set Ric : M → ℝ :=
    fun x => ricciFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g x
      (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f x)
      (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f x) with hRic_def
  set GfGdf : M → ℝ :=
    fun x => g.inner x
      (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f x)
      (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g
        (ΔGClassical (M := M) (n := n) g hf) x) with hGfGdf_def
  set DivNGS : M → ℝ :=
    ΔGClassical (M := M) (n := n) g h_normGradSq_smooth with hDivNGS_def
  set LapSq : M → ℝ :=
    fun x => (ΔGClassical (M := M) (n := n) g hf x)^2 with hLapSq_def
  set BdryNGS : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (BoundaryCondition.Reilly.halfSpaceModel n) M → ℝ :=
    fun x =>
      g.inner x.val
        (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g x :
          TangentSpace _ x.val)
        (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g
          (normGradSqFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f) x.val) with hBdryNGS_def
  set BdryLapNorm : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (BoundaryCondition.Reilly.halfSpaceModel n) M → ℝ :=
    fun x =>
      (ΔGClassical (M := M) (n := n) g hf) x.val * boundaryNormalDeriv x
      with hBdryLapNorm_def
  set BdryLapNu : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (BoundaryCondition.Reilly.halfSpaceModel n) M → ℝ :=
    fun x =>
      (ΔGClassical (M := M) (n := n) g hf) x.val *
        g.inner x.val
          (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g x :
            TangentSpace _ x.val)
          (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f x.val) with hBdryLapNu_def
  set BdryII : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (BoundaryCondition.Reilly.halfSpaceModel n) M → ℝ :=
    fun x =>
      DifferentialGeometry.Geometry.Boundary.secondFundamentalFormBoundary (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g x νChart
        (bdryGrad x) (bdryGrad x) with hBdryII_def
  set BdryNormLap : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (BoundaryCondition.Reilly.halfSpaceModel n) M → ℝ :=
    fun x => boundaryNormalDeriv x * bdryLap x with hBdryNormLap_def
  set IH : ℝ := ∫ x, HessSq x ∂μ with hIH_def
  set IR : ℝ := ∫ x, Ric x ∂μ with hIR_def
  set IG : ℝ := ∫ x, GfGdf x ∂μ with hIG_def
  set ID : ℝ := ∫ x, DivNGS x ∂μ with hID_def
  set IL : ℝ := ∫ x, LapSq x ∂μ with hIL_def
  set JN : ℝ := ∫ x, BdryNGS x ∂σ with hJN_def
  set JL : ℝ := ∫ x, BdryLapNu x ∂σ with hJL_def
  set JLn : ℝ := ∫ x, BdryLapNorm x ∂σ with hJLn_def
  set JII : ℝ := ∫ x, BdryII x ∂σ with hJII_def
  set JM : ℝ := ∫ x, BdryNormLap x ∂σ with hJM_def
  have h_bochner_int : ID = 2 * IH + 2 * IR + 2 * IG := by
    have h_eq : ∀ x : M, DivNGS x = 2 * HessSq x + 2 * Ric x + 2 * GfGdf x := by
      intro x
      exact h_bochner x
    have h_int_eq :
        ∫ x, DivNGS x ∂μ =
          ∫ x, (2 * HessSq x + 2 * Ric x + 2 * GfGdf x) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall h_eq)
    have h_int_2H : Integrable (fun x => 2 * HessSq x) μ :=
      h_int_hess.const_mul 2
    have h_int_2R : Integrable (fun x => 2 * Ric x) μ :=
      h_int_ric.const_mul 2
    have h_int_2G : Integrable (fun x => 2 * GfGdf x) μ :=
      h_int_innerGradΔ.const_mul 2
    have h_int_2H2R : Integrable (fun x => 2 * HessSq x + 2 * Ric x) μ :=
      h_int_2H.add h_int_2R
    have h_split :
        ∫ x, (2 * HessSq x + 2 * Ric x + 2 * GfGdf x) ∂μ =
          (∫ x, 2 * HessSq x ∂μ) + (∫ x, 2 * Ric x ∂μ) +
            (∫ x, 2 * GfGdf x ∂μ) := by
      rw [integral_add h_int_2H2R h_int_2G,
          integral_add h_int_2H h_int_2R]
    have hp1 : ∫ x, 2 * HessSq x ∂μ = 2 * IH := by
      rw [hIH_def]; exact integral_const_mul _ _
    have hp2 : ∫ x, 2 * Ric x ∂μ = 2 * IR := by
      rw [hIR_def]; exact integral_const_mul _ _
    have hp3 : ∫ x, 2 * GfGdf x ∂μ = 2 * IG := by
      rw [hIG_def]; exact integral_const_mul _ _
    calc ID
        = ∫ x, DivNGS x ∂μ := hID_def
      _ = ∫ x, (2 * HessSq x + 2 * Ric x + 2 * GfGdf x) ∂μ := h_int_eq
      _ = (∫ x, 2 * HessSq x ∂μ) + (∫ x, 2 * Ric x ∂μ) +
            (∫ x, 2 * GfGdf x ∂μ) := h_split
      _ = 2 * IH + 2 * IR + 2 * IG := by rw [hp1, hp2, hp3]
  have h_divthm : ID = JN := by
    rw [hID_def, hJN_def]
    exact h_div_thm_normGradSq
  have h_green : IL + IG = JL := by
    rw [hIL_def, hIG_def, hJL_def]
    have h_swap : ∀ x : M,
        g.inner x
          (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g
            (ΔGClassical (M := M) (n := n) g hf) x)
          (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f x) =
        g.inner x
          (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f x)
          (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g
            (ΔGClassical (M := M) (n := n) g hf) x) := by
      intro x; exact g.symm x _ _
    have h_swap_int :
        ∫ x, g.inner x
              (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g
                (ΔGClassical (M := M) (n := n) g hf) x)
              (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f x) ∂μ =
          ∫ x, g.inner x
                (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f x)
                (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g
                  (ΔGClassical (M := M) (n := n) g hf) x) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall h_swap)
    have h_green_full := h_green_lap
    rw [h_swap_int] at h_green_full
    exact h_green_full
  have h_lap_nu_eq : JL = JLn := by
    rw [hJL_def, hJLn_def]
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro x
    change (ΔGClassical (M := M) (n := n) g hf) x.val *
        g.inner x.val
          (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g x :
            TangentSpace _ x.val)
          (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f x.val) =
      (ΔGClassical (M := M) (n := n) g hf) x.val * boundaryNormalDeriv x
    rw [h_normalDeriv x]
  have h_codazzi_packed : JN = 2 * JLn - 2 * JII + 4 * JM := by
    rw [hJN_def, hJLn_def, hJII_def, hJM_def]
    exact h_codazzi_boundary
  have h_main : IL - IH = IR + JII - 2 * JM := by
    have h_IG_eq : IG = JLn - IL := by linarith [h_green, h_lap_nu_eq]
    have h_combined : ID = 2 * IH + 2 * IR + 2 * (JLn - IL) := by
      rw [h_bochner_int, h_IG_eq]
    have h_JN_eq : JN = 2 * IH + 2 * IR + 2 * (JLn - IL) := by
      rw [← h_divthm]; exact h_combined
    linarith [h_codazzi_packed, h_JN_eq]
  have h_lhs : ∫ x, ((ΔGClassical (M := M) (n := n) g hf x)^2 -
              frobeniusSqFun (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M)
                (hessFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f) x) ∂μ = IL - IH := by
    rw [integral_sub h_int_lap_sq h_int_hess]
  rw [h_lhs]
  have h_rhs :
      (∫ x, ricciFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g x
              (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f x)
              (gradFun (I := BoundaryCondition.Reilly.halfSpaceModel n) g f x) ∂μ +
        (∫ x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (BoundaryCondition.Reilly.halfSpaceModel n) M,
            DifferentialGeometry.Geometry.Boundary.secondFundamentalFormBoundary (I := BoundaryCondition.Reilly.halfSpaceModel n) (M := M) g x νChart
              (bdryGrad x) (bdryGrad x) ∂σ) -
        2 * (∫ x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (BoundaryCondition.Reilly.halfSpaceModel n) M,
              boundaryNormalDeriv x * bdryLap x ∂σ)) =
      IR + JII - 2 * JM := by
    rw [hIR_def, hJII_def, hJM_def]
  rw [h_rhs]
  exact h_main





end DifferentialGeometry.Analysis.Elliptic.WithBoundary.Neumann.Unrestricted

end

end ReillySource

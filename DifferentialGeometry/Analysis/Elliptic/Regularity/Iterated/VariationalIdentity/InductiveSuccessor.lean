module

public import DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.VariationalIdentity.SuccessorSource
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.VariationalStep
public import DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.VariationalIdentity.DifferentiatedData
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.MeasureTheory.OuterMeasure.Defs
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.VariationalIdentity




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

open DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear
open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.Differentiated
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.Differentiated
open DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.NirenbergInterior
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartPushed_u_h_ae_zero_off_chartImagePOUTsupport
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) :
    chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ)
      =ᵐ[(volume : Measure EuclN).restrict
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α \
          Sobolev.Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α)]
      (fun _ : EuclN => (0 : ℝ)) := by
  have h_diff_open : IsOpen
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α \
        Sobolev.Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α) :=
    (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α).sdiff
      (Sobolev.Approximation.Density.chartImagePOUTsupport_isCompact (I := I) (M := M) α).isClosed
  refine (ae_restrict_iff' h_diff_open.measurableSet).mpr ?_
  refine Filter.Eventually.of_forall ?_
  intro y hy
  exact Sobolev.Approximation.Density.chartPushed_eq_zero_off_chartImagePOUTsupport
    (I := I) (M := M) α _ hy.1 hy.2

omit [NeZero (Module.finrank ℝ E)] in
private lemma chosenMthMixedPartialChartPushedU_ae_zero_off_chartImagePOUTsupport
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (m : ℕ) :
    ∀ (_h_parent : MemWkp (d := Module.finrank ℝ E) m 2
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (idx : Fin m → Fin (Module.finrank ℝ E)),
      chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m idx
        =ᵐ[(volume : Measure EuclN).restrict
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α \
            Sobolev.Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α)]
        (fun _ : EuclN => (0 : ℝ)) := by
  induction m with
  | zero =>
      intro _h_parent _idx
      simpa [chosenMthMixedPartialChartPushedU_zero] using
        chartPushed_u_h_ae_zero_off_chartImagePOUTsupport
          (I := I) (M := M) g α u_h
  | succ m ih =>
      intro h_parent idx
      have h_parent_m : MemWkp (d := Module.finrank ℝ E) m 2
          (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
            ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := h_parent.le_succ
      have h_inner_ae := ih h_parent_m (Fin.init idx)
      have h_inner_memWkp : MemWkp (d := Module.finrank ℝ E) 1 2
          (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m
            (Fin.init idx))
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
        have h_parent_m_plus_1 : MemWkp (d := Module.finrank ℝ E) (1 + m) 2
            (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
              ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
            (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
          rw [Nat.add_comm]
          exact h_parent
        exact chosenMthMixedPartialChartPushedU_memWkp_of_chartPushed_memWkp
          (I := I) (M := M) g α u_h m 1 h_parent_m_plus_1 (Fin.init idx)
      have h_inner_memW1p : DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
          (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m
            (Fin.init idx))
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
        rw [MemWkp.one_iff_memW1p] at h_inner_memWkp
        exact h_inner_memWkp
      have h_diff_open : IsOpen
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α \
            Sobolev.Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α) :=
        (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α).sdiff
          (Sobolev.Approximation.Density.chartImagePOUTsupport_isCompact (I := I) (M := M) α).isClosed
      have h_diff_subset : Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α \
          Sobolev.Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α ⊆
            Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α := fun _ hy => hy.1
      have h_step :=
        DiffChart.TwiceDifferentiated.chosenWeakPartialOrZero_ae_zero_of_ae_eq_zero_on_open
          (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
          (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α)
          h_diff_open h_diff_subset
          h_inner_memW1p h_inner_ae (idx (Fin.last m))
      rw [chosenMthMixedPartialChartPushedU_succ]
      exact h_step

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
private theorem ibp_density_fChartEffectivePrev
    (g : SmoothRiemannianMetric I M) (α : M)
    {fChartEffectivePrev : EuclN → ℝ}
    (h_fChartEffectivePrev_memW1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 fChartEffectivePrev
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (l : Fin (Module.finrank ℝ E))
    {ψ : EuclN → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
      densityOnEuclid (I := I) g α y * fChartEffectivePrev y *
        (fderiv ℝ ψ y) (EuclideanSpace.single l 1)
      ∂(volume : Measure EuclN))
    = -((∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          (fderiv ℝ (densityOnEuclid (I := I) g α) y)
              (EuclideanSpace.single l 1) *
            fChartEffectivePrev y * ψ y
          ∂(volume : Measure EuclN))
      + (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l fChartEffectivePrev
              (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) y *
            ψ y
          ∂(volume : Measure EuclN))) := by
  classical
  set Ω : Set EuclN := Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have hΩ_open : IsOpen Ω := Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
  set v : EuclN → ℝ := fChartEffectivePrev with hv_def
  set w : Fin (Module.finrank ℝ E) → EuclN → ℝ := fun j =>
    chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 j v Ω with hw_def
  have h_v_memLp : MemLp v 2 ((volume : Measure EuclN).restrict Ω) :=
    h_fChartEffectivePrev_memW1p.1
  have hv_localMemLp : ∀ K' : Set EuclN, IsCompact K' → K' ⊆ Ω →
      MemLp v 2 ((volume : Measure EuclN).restrict K') := by
    intro K' hK'_compact hK'_in
    have hK'_meas : MeasurableSet K' := hK'_compact.isClosed.measurableSet
    have h_eq : ((volume : Measure EuclN).restrict Ω).restrict K' =
        (volume : Measure EuclN).restrict K' := by
      rw [Measure.restrict_restrict hK'_meas]
      congr 1
      exact Set.inter_eq_self_of_subset_left hK'_in
    rw [← h_eq]
    exact h_v_memLp.restrict K'
  have hw_global : ∀ j : Fin (Module.finrank ℝ E),
      MemLp (w j) 2 ((volume : Measure EuclN).restrict Ω) := fun j =>
    chosenWeakPartialOrZero_memLp_of_mem h_fChartEffectivePrev_memW1p j
  have hw_localMemLp : ∀ (j : Fin (Module.finrank ℝ E)) (K' : Set EuclN),
      IsCompact K' → K' ⊆ Ω →
      MemLp (w j) 2 ((volume : Measure EuclN).restrict K') := by
    intro j K' hK'_compact hK'_in
    have hK'_meas : MeasurableSet K' := hK'_compact.isClosed.measurableSet
    have h_eq : ((volume : Measure EuclN).restrict Ω).restrict K' =
        (volume : Measure EuclN).restrict K' := by
      rw [Measure.restrict_restrict hK'_meas]
      congr 1
      exact Set.inter_eq_self_of_subset_left hK'_in
    rw [← h_eq]
    exact (hw_global j).restrict K'
  have hw_isWeakPartial : ∀ j : Fin (Module.finrank ℝ E),
      DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) j (w j) v Ω :=
    fun j => chosenWeakPartialOrZero_isWeakPartial_of_mem h_fChartEffectivePrev_memW1p j
  have h_dens_chart : ContDiffOn ℝ (⊤ : ℕ∞)
      (densityOnEuclid (I := I) g α) Ω :=
    densityOnEuclid_contDiffOn (I := I) g α
  set K : Set EuclN := tsupport ψ with hK_def
  have hK_compact : IsCompact K := hψ_cs
  have hK_in : K ⊆ Ω := hψ_support
  obtain ⟨δ, dExt, hδ_pos, hδ_subset, hdExt_smooth, hdExt_eq⟩ :=
    exists_smooth_global_extension (I := I) (M := M)
      (φ := densityOnEuclid (I := I) g α) α h_dens_chart hK_compact hK_in
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  have h_thick : Metric.cthickening δ K ⊆ Ω := hδ_subset
  have hK_in_thick : K ⊆ Metric.cthickening δ K := Metric.self_subset_cthickening _
  have h_fderiv_ψ_zero : ∀ x ∉ K, fderiv ℝ ψ x = 0 := by
    intro x hx
    have h_compl_open : IsOpen (Kᶜ) := (isClosed_tsupport _).isOpen_compl
    have hx_in_compl : x ∈ Kᶜ := hx
    have hψ_zero_neighborhood : ∀ᶠ y in 𝓝 x, ψ y = 0 := by
      filter_upwards [h_compl_open.mem_nhds hx_in_compl] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hψ_const_zero : fderiv ℝ ψ x = fderiv ℝ (fun _ : EuclN => (0 : ℝ)) x := by
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [hψ_zero_neighborhood] with y hy
      rw [hy]
    rw [hψ_const_zero]; simp
  have h_ibp_ext :=
    integral_smul_weak_partial_eq (d := Module.finrank ℝ E) (Ω := Ω) hΩ_open
      (φ := dExt) hdExt_smooth (v := v) (w := w)
      hv_localMemLp hw_localMemLp hw_isWeakPartial l
      (ψ := ψ) hψ_smooth hψ_cs hψ_support
  have hLHS_eq :
      ∫ y in Ω, dExt y * v y *
          (fderiv ℝ ψ y) (EuclideanSpace.single l 1) ∂(volume : Measure EuclN) =
      ∫ y in Ω, densityOnEuclid (I := I) g α y * v y *
          (fderiv ℝ ψ y) (EuclideanSpace.single l 1) ∂(volume : Measure EuclN) := by
    refine setIntegral_congr_fun hΩ_meas (fun y hy => ?_)
    by_cases hy_K : y ∈ K
    · rw [hdExt_eq y (hK_in_thick hy_K)]
    · rw [h_fderiv_ψ_zero y hy_K]
      simp
  have h_fderiv_dExt_eq_dens : ∀ y ∈ K, ∀ j' : Fin (Module.finrank ℝ E),
      (fderiv ℝ dExt y) (EuclideanSpace.single j' 1) =
      (fderiv ℝ (densityOnEuclid (I := I) g α) y) (EuclideanSpace.single j' 1) := by
    intro y hy_K j'
    have hy_thick_open : y ∈ Metric.thickening δ K := by
      rw [Metric.mem_thickening_iff]
      refine ⟨y, hy_K, ?_⟩
      simp [hδ_pos]
    have h_thick_open : IsOpen (Metric.thickening δ K) := Metric.isOpen_thickening
    have h_neighborhood : Metric.thickening δ K ∈ 𝓝 y := h_thick_open.mem_nhds hy_thick_open
    have h_thick_sub : Metric.thickening δ K ⊆ Metric.cthickening δ K :=
      Metric.thickening_subset_cthickening _ _
    have h_eq_neighborhood : dExt =ᶠ[𝓝 y] densityOnEuclid (I := I) g α := by
      filter_upwards [h_neighborhood] with z hz
      exact hdExt_eq z (h_thick_sub hz)
    have h_fderiv_eq : fderiv ℝ dExt y = fderiv ℝ (densityOnEuclid (I := I) g α) y :=
      Filter.EventuallyEq.fderiv_eq h_eq_neighborhood
    rw [h_fderiv_eq]
  have hLeib1_eq :
      ∫ y in Ω, (fderiv ℝ dExt y) (EuclideanSpace.single l 1) * v y * ψ y
        ∂(volume : Measure EuclN) =
      ∫ y in Ω, (fderiv ℝ (densityOnEuclid (I := I) g α) y)
          (EuclideanSpace.single l 1) * v y * ψ y
        ∂(volume : Measure EuclN) := by
    refine setIntegral_congr_fun hΩ_meas (fun y hy => ?_)
    by_cases hy_K : y ∈ K
    · rw [h_fderiv_dExt_eq_dens y hy_K l]
    · have hψy : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy_K
      rw [hψy]; ring
  have hLeib2_eq :
      ∫ y in Ω, dExt y * w l y * ψ y ∂(volume : Measure EuclN) =
      ∫ y in Ω, densityOnEuclid (I := I) g α y * w l y * ψ y
        ∂(volume : Measure EuclN) := by
    refine setIntegral_congr_fun hΩ_meas (fun y hy => ?_)
    by_cases hy_K : y ∈ K
    · rw [hdExt_eq y (hK_in_thick hy_K)]
    · have hψy : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy_K
      rw [hψy]; ring
  rw [← hLHS_eq, ← hLeib1_eq, ← hLeib2_eq]
  exact h_ibp_ext

omit [NeZero (Module.finrank ℝ E)] in
private theorem ibp_principal_pair
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g} (m : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (h_chart_H_m_plus_2 :
      MemWkp (d := Module.finrank ℝ E) (m + 2) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (l : Fin (Module.finrank ℝ E))
    (i j : Fin (Module.finrank ℝ E))
    {ψ : EuclN → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
        weightedInvGramOnEuclid (I := I) g α i j y *
          chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
            (m + 1) (Fin.cons i dirs) y *
          (fderiv ℝ (fun z : EuclN =>
            (fderiv ℝ ψ z) (EuclideanSpace.single l 1)) y)
              (EuclideanSpace.single j 1)
        ∂(volume : Measure EuclN))
    = -((∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          (fderiv ℝ (weightedInvGramOnEuclid (I := I) g α i j) y)
              (EuclideanSpace.single l 1) *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
              (m + 1) (Fin.cons i dirs) y *
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1)
          ∂(volume : Measure EuclN))
      + (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          weightedInvGramOnEuclid (I := I) g α i j y *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
              (m + 2) (Fin.cons i (Fin.snoc dirs l)) y *
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1)
          ∂(volume : Measure EuclN))) := by
  classical
  set ψ_j : EuclN → ℝ := fun y => (fderiv ℝ ψ y) (EuclideanSpace.single j 1)
    with hψ_j_def
  have hψ_j_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ_j :=
    Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.VariationalIdentity.contDiff_fderiv_apply_single (ψ := ψ) hψ_smooth j
  have hψ_j_cs : HasCompactSupport ψ_j :=
    hψ_cs.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)
  have hψ_j_support : tsupport ψ_j ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α :=
    (Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.VariationalIdentity.tsupport_fderiv_apply_single_subset ψ j).trans hψ_support
  have h_schwarz : ∀ y : EuclN,
      (fderiv ℝ (fun z : EuclN =>
        (fderiv ℝ ψ z) (EuclideanSpace.single l 1)) y)
          (EuclideanSpace.single j 1) =
      (fderiv ℝ ψ_j y) (EuclideanSpace.single l 1) := by
    intro y
    change (fderiv ℝ
        (fun z : EuclN => (fderiv ℝ ψ z) (EuclideanSpace.single l 1)) y)
          (EuclideanSpace.single j 1) =
      (fderiv ℝ
        (fun z : EuclN => (fderiv ℝ ψ z) (EuclideanSpace.single j 1)) y)
          (EuclideanSpace.single l 1)
    exact Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.VariationalIdentity.fderiv_apply_single_swap (ψ := ψ) hψ_smooth y j l
  have h_lhs_schwarz :
      (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          weightedInvGramOnEuclid (I := I) g α i j y *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
              (m + 1) (Fin.cons i dirs) y *
            (fderiv ℝ (fun z : EuclN =>
              (fderiv ℝ ψ z) (EuclideanSpace.single l 1)) y)
                (EuclideanSpace.single j 1)
          ∂(volume : Measure EuclN)) =
      (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          weightedInvGramOnEuclid (I := I) g α i j y *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
              (m + 1) (Fin.cons i dirs) y *
            (fderiv ℝ ψ_j y) (EuclideanSpace.single l 1)
          ∂(volume : Measure EuclN)) := by
    refine setIntegral_congr_fun
      (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
      (fun y _ => ?_)
    rw [h_schwarz y]
  rw [h_lhs_schwarz]
  have h_ibp := per_pair_ibp_chosenMthMixed
    (I := I) (M := M) g α (m + 1) (Fin.cons i dirs)
    h_chart_H_m_plus_2
    (weightedInvGramOnEuclid_contDiffOn (I := I) g α i j)
    hψ_j_smooth hψ_j_cs hψ_j_support l
  have h_snoc_cons :
      Fin.snoc (α := fun _ => Fin (Module.finrank ℝ E)) (Fin.cons i dirs) l =
        Fin.cons i (Fin.snoc dirs l) :=
    Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.snoc_cons_eq_cons_snoc (β := Fin (Module.finrank ℝ E)) i dirs l
  rw [h_snoc_cons] at h_ibp
  exact h_ibp

omit [NeZero (Module.finrank ℝ E)] in
private theorem ibp_mass
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g} (m : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (h_chart_H_m_plus_1 :
      MemWkp (d := Module.finrank ℝ E) (m + 1) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (l : Fin (Module.finrank ℝ E))
    {ψ : EuclN → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m dirs y *
          (fderiv ℝ ψ y) (EuclideanSpace.single l 1)
        ∂(volume : Measure EuclN))
    = -((∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          (fderiv ℝ (densityOnEuclid (I := I) g α) y)
              (EuclideanSpace.single l 1) *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m dirs y *
            ψ y
          ∂(volume : Measure EuclN))
      + (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
              (m + 1) (Fin.snoc dirs l) y *
            ψ y
          ∂(volume : Measure EuclN))) :=
  per_pair_ibp_chosenMthMixed (I := I) (M := M) g α m dirs
    h_chart_H_m_plus_1
    (densityOnEuclid_contDiffOn (I := I) g α)
    hψ_smooth hψ_cs hψ_support l

omit [NeZero (Module.finrank ℝ E)] in
private theorem ibp_inner_j
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g} (m : ℕ)
    (dirs : Fin m → Fin (Module.finrank ℝ E))
    (h_chart_H_m_plus_2 :
      MemWkp (d := Module.finrank ℝ E) (m + 2) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (l : Fin (Module.finrank ℝ E))
    (i j : Fin (Module.finrank ℝ E))
    {ψ : EuclN → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
        weightedInvGramDerivOnEuclid (I := I) g α i j l y *
          chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
            (m + 1) (Fin.cons i dirs) y *
          (fderiv ℝ ψ y) (EuclideanSpace.single j 1)
        ∂(volume : Measure EuclN))
    = -((∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
              (EuclideanSpace.single j 1) *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
              (m + 1) (Fin.cons i dirs) y *
            ψ y
          ∂(volume : Measure EuclN))
      + (∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          weightedInvGramDerivOnEuclid (I := I) g α i j l y *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
              (m + 2) (Fin.cons i (Fin.snoc dirs j)) y *
            ψ y
          ∂(volume : Measure EuclN))) := by
  classical
  have h_ibp := per_pair_ibp_chosenMthMixed
    (I := I) (M := M) g α (m + 1) (Fin.cons i dirs)
    h_chart_H_m_plus_2
    (weightedInvGramDerivOnEuclid_contDiffOn (I := I) g α i j l)
    hψ_smooth hψ_cs hψ_support j
  have h_snoc_cons :
      Fin.snoc (α := fun _ => Fin (Module.finrank ℝ E)) (Fin.cons i dirs) j =
        Fin.cons i (Fin.snoc dirs j) :=
    Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.snoc_cons_eq_cons_snoc (β := Fin (Module.finrank ℝ E)) i dirs j
  rw [h_snoc_cons] at h_ibp
  exact h_ibp

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma integrable_triple_helper
    {α : M} {K : Set EuclN}
    (hK_compact : IsCompact K)
    (hK_meas : MeasurableSet K)
    (hK_in : K ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
    {a : EuclN → ℝ}
    (ha : ContinuousOn a (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    {u : EuclN → ℝ} (hu : IntegrableOn u K (volume : Measure EuclN))
    {h : EuclN → ℝ} (hh_cont : Continuous h) (hh_support : tsupport h ⊆ K) :
    Integrable (fun y => a y * u y * h y)
      ((volume : Measure EuclN).restrict
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  set Ω : Set EuclN := Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α
  have hΩ_open : IsOpen Ω := Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
  have hK_closed : IsClosed K := hK_compact.isClosed
  set h_prod : EuclN → ℝ := fun y => a y * h y
  have hh_prod_support : tsupport h_prod ⊆ K := by
    refine closure_minimal (fun y hy => ?_) hK_closed
    by_contra hy_notin
    have hh_y : h y = 0 := image_eq_zero_of_notMem_tsupport
      (fun h_in => hy_notin (hh_support h_in))
    have h_eq_zero : a y * h y = 0 := by rw [hh_y, mul_zero]
    exact hy h_eq_zero
  have hh_prod_cont : Continuous h_prod := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ K
    · exact (ha.continuousAt (hΩ_open.mem_nhds (hK_in hy))).mul hh_cont.continuousAt
    · have h_compl_open : IsOpen (Kᶜ) := hK_closed.isOpen_compl
      have h_eq_zero : ∀ᶠ z in 𝓝 y, h_prod z = 0 := by
        filter_upwards [h_compl_open.mem_nhds hy] with z hz
        have hh_z : h z = 0 := image_eq_zero_of_notMem_tsupport
          (fun h_in => hz (hh_support h_in))
        change a z * h z = 0; rw [hh_z, mul_zero]
      rw [continuousAt_congr h_eq_zero]; exact continuousAt_const
  have hh_prod_contOn_K : ContinuousOn h_prod K := hh_prod_cont.continuousOn
  have hu_h_int_K : IntegrableOn (fun y => u y * h_prod y) K
      (volume : Measure EuclN) :=
    hu.mul_continuousOn hh_prod_contOn_K hK_compact
  have h_vanish : ∀ y, y ∉ K → u y * h_prod y = 0 := by
    intro y hy
    have hp : h_prod y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hy_support => hy (hh_prod_support hy_support))
    simp [hp]
  have h_eq_ind :
      (fun y => u y * h_prod y) = K.indicator (fun y => u y * h_prod y) := by
    funext y
    by_cases hy : y ∈ K
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy, h_vanish y hy]
  have ind_int : Integrable (K.indicator (fun y => u y * h_prod y))
      (volume : Measure EuclN) :=
    (integrable_indicator_iff hK_meas).mpr hu_h_int_K
  have full_int : Integrable (fun y => u y * h_prod y) (volume : Measure EuclN) := by
    rw [h_eq_ind]; exact ind_int
  have h_reassoc : (fun y => u y * h_prod y) = (fun y => a y * u y * h y) := by
    funext y; change u y * (a y * h y) = _; ring
  rw [h_reassoc] at full_int
  exact full_int.restrict

private theorem integral_double_sum_add_sub_mul
    {X : Type*} [MeasurableSpace X] {ι : Type*} [Fintype ι]
    (μ : Measure X) (A B : ι → ι → X → ℝ) (C D F ψ : X → ℝ)
    (hA : ∀ i j, Integrable (fun x => A i j x * ψ x) μ)
    (hB : ∀ i j, Integrable (fun x => B i j x * ψ x) μ)
    (hC : Integrable (fun x => C x * ψ x) μ)
    (hD : Integrable (fun x => D x * ψ x) μ)
    (hF : Integrable (fun x => F x * ψ x) μ) :
    (∫ x, ((∑ i, ∑ j, A i j x) + (∑ i, ∑ j, B i j x) - C x + D x + F x) * ψ x ∂μ) =
      (∑ i, ∑ j, ∫ x, A i j x * ψ x ∂μ) +
        (∑ i, ∑ j, ∫ x, B i j x * ψ x ∂μ) -
        (∫ x, C x * ψ x ∂μ) + (∫ x, D x * ψ x ∂μ) + (∫ x, F x * ψ x ∂μ) := by
  classical
  have hA_sum := integrable_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ => hA i j))
  have hB_sum := integrable_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ => hB i j))
  have hAB : Integrable
      (fun x => (∑ i, ∑ j, A i j x * ψ x) + (∑ i, ∑ j, B i j x * ψ x)) μ :=
    hA_sum.add hB_sum
  have hABC : Integrable
      (fun x => (∑ i, ∑ j, A i j x * ψ x) + (∑ i, ∑ j, B i j x * ψ x) - C x * ψ x) μ :=
    hAB.sub hC
  have hABCD : Integrable
      (fun x => (∑ i, ∑ j, A i j x * ψ x) + (∑ i, ∑ j, B i j x * ψ x) -
        C x * ψ x + D x * ψ x) μ := hABC.add hD
  simp only [add_mul, sub_mul, Finset.sum_mul]
  rw [integral_add hABCD hF, integral_add hABC hD,
    integral_sub hAB hC, integral_add hA_sum hB_sum]
  have hA_eq :
      (∫ x, (∑ i, ∑ j, A i j x * ψ x) ∂μ) =
        ∑ i, ∑ j, ∫ x, A i j x * ψ x ∂μ := by
    rw [integral_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => hA i j))]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact integral_finsetSum _ (fun j _ => hA i j)
  have hB_eq :
      (∫ x, (∑ i, ∑ j, B i j x * ψ x) ∂μ) =
        ∑ i, ∑ j, ∫ x, B i j x * ψ x ∂μ := by
    rw [integral_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => hB i j))]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact integral_finsetSum _ (fun j _ => hB i j)
  rw [hA_eq, hB_eq]

noncomputable def iteratedDiffChartBilinearDataStep
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g} (m : ℕ)
    (D_m : IteratedDiffChartBilinearData (I := I) (M := M) g α u_h m)
    (l : Fin (Module.finrank ℝ E))
    (h_chart_H_m_plus_1 :
      MemWkp (d := Module.finrank ℝ E) (m + 1) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (h_chart_H_m_plus_2 :
      MemWkp (d := Module.finrank ℝ E) (m + 2) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (h_fChartEffective_memW1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 D_m.diffChartForcing
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (h_fChartEffective_ae_zero_off_K :
      D_m.diffChartForcing =ᵐ[(volume : Measure EuclN).restrict
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α \
          Sobolev.Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α)]
        (fun _ : EuclN => (0 : ℝ))) :
    IteratedDiffChartBilinearData (I := I) (M := M) g α u_h (m + 1) :=
  IteratedDiffChartBilinearData.mkFromHypotheses
    (Fin.snoc D_m.directions l)
    (fChartEffectiveStep (I := I) (M := M) g α u_h m D_m.directions D_m.diffChartForcing l)
    (fChartEffectiveStep_memLp_two_weighted (I := I) (M := M)
      (g := g) (α := α) (u_h := u_h) (m := m) (dirs := D_m.directions)
      h_chart_H_m_plus_1 h_chart_H_m_plus_2
      (fChartEffectivePrev := D_m.diffChartForcing)
      D_m.fChartEffective_memLp_weighted (l := l))
    (by
      classical
      intro ψ hψ_smooth hψ_cs hψ_support
      let Ω : Set EuclN := Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α
      have hΩ_open : IsOpen Ω := Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
      have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
      let Kα : Set EuclN := Sobolev.Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α
      have hKα_compact : IsCompact Kα :=
        Sobolev.Approximation.Density.chartImagePOUTsupport_isCompact (I := I) (M := M) α
      have hKα_meas : MeasurableSet Kα := hKα_compact.isClosed.measurableSet
      have hKα_in : Kα ⊆ Ω := Sobolev.Approximation.Density.chartImagePOUTsupport_subset_target (I := I) (M := M) α
      have hΩ_diff_Kα_open : IsOpen (Ω \ Kα) := hΩ_open.sdiff hKα_compact.isClosed
      have hΩ_diff_Kα_meas : MeasurableSet (Ω \ Kα) := hΩ_diff_Kα_open.measurableSet
      let ψ_l : EuclN → ℝ := fun y =>
        (fderiv ℝ ψ y) (EuclideanSpace.single l 1)
      have hψ_l_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ_l :=
        Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.VariationalIdentity.contDiff_fderiv_apply_single (ψ := ψ) hψ_smooth l
      have hψ_l_cs : HasCompactSupport ψ_l :=
        hψ_cs.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single l 1)
      have hψ_l_support : tsupport ψ_l ⊆ Ω :=
        (Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.VariationalIdentity.tsupport_fderiv_apply_single_subset ψ l).trans hψ_support
      have h_level_m :=
        D_m.m_diff_variational_identity ψ_l hψ_l_smooth hψ_l_cs hψ_l_support
      let A_pair : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
        fun i j =>
          ∫ y in Ω,
            (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
                (EuclideanSpace.single j 1) *
              chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                (m + 1) (Fin.cons i D_m.directions) y *
              ψ y
            ∂(volume : Measure EuclN)
      let B_pair : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
        fun i j =>
          ∫ y in Ω,
            weightedInvGramDerivOnEuclid (I := I) g α i j l y *
              chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                (m + 2) (Fin.cons i (Fin.snoc D_m.directions j)) y *
              ψ y
            ∂(volume : Measure EuclN)
      let PR_pair : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
        fun i j =>
          ∫ y in Ω,
            weightedInvGramOnEuclid (I := I) g α i j y *
              chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                (m + 2) (Fin.cons i (Fin.snoc D_m.directions l)) y *
              (fderiv ℝ ψ y) (EuclideanSpace.single j 1)
            ∂(volume : Measure EuclN)
      let INT_LHS_m_pair : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
        fun i j =>
          ∫ y in Ω,
            weightedInvGramOnEuclid (I := I) g α i j y *
              chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                (m + 1) (Fin.cons i D_m.directions) y *
              (fderiv ℝ ψ_l y) (EuclideanSpace.single j 1)
            ∂(volume : Measure EuclN)
      have h_principal_pair : ∀ i j : Fin (Module.finrank ℝ E),
          INT_LHS_m_pair i j = A_pair i j + B_pair i j - PR_pair i j := by
        intro i j
        have h_pp := ibp_principal_pair (I := I) (M := M) g α m D_m.directions
          h_chart_H_m_plus_2 l i j hψ_smooth hψ_cs hψ_support
        have h_inner := ibp_inner_j (I := I) (M := M) g α m D_m.directions
          h_chart_H_m_plus_2 l i j hψ_smooth hψ_cs hψ_support
        have h_pp' : INT_LHS_m_pair i j =
            -((∫ y in Ω,
                weightedInvGramDerivOnEuclid (I := I) g α i j l y *
                  chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                    (m + 1) (Fin.cons i D_m.directions) y *
                  (fderiv ℝ ψ y) (EuclideanSpace.single j 1)
                ∂(volume : Measure EuclN))
              + PR_pair i j) := h_pp
        rw [h_pp', h_inner]
        change -(-(A_pair i j + B_pair i j) + PR_pair i j) =
          A_pair i j + B_pair i j - PR_pair i j
        simp only [neg_add, neg_neg, sub_eq_add_neg]
      let K : Set EuclN := tsupport ψ
      have hK_compact : IsCompact K := hψ_cs
      have hK_meas : MeasurableSet K := (isClosed_tsupport ψ).measurableSet
      have hK_in : K ⊆ Ω := hψ_support
      have h_aij_cont : ∀ i j : Fin (Module.finrank ℝ E),
          ContinuousOn (weightedInvGramOnEuclid (I := I) g α i j) Ω :=
        fun i j => (weightedInvGramOnEuclid_contDiffOn (I := I) g α i j).continuousOn
      have h_daij_cont : ∀ i j : Fin (Module.finrank ℝ E),
          ContinuousOn (weightedInvGramDerivOnEuclid (I := I) g α i j l) Ω :=
        fun i j =>
          (weightedInvGramDerivOnEuclid_contDiffOn (I := I) g α i j l).continuousOn
      have h_dens_cont : ContinuousOn (densityOnEuclid (I := I) g α) Ω :=
        densityOnEuclid_continuousOn (I := I) g α
      have h_dens_deriv_cont : ContinuousOn
          (densityDerivOnEuclid (I := I) g α l) Ω :=
        (densityDerivOnEuclid_contDiffOn (I := I) g α l).continuousOn
      have h_aij_fderiv_cont : ∀ i j : Fin (Module.finrank ℝ E),
          ContinuousOn (fun y : EuclN =>
            (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
              (EuclideanSpace.single j 1)) Ω := by
        intro i j
        have h_diffOn :
            ContDiffOn ℝ (⊤ : ℕ∞) (weightedInvGramDerivOnEuclid (I := I) g α i j l) Ω :=
          weightedInvGramDerivOnEuclid_contDiffOn (I := I) g α i j l
        have h_fderiv_diff :
            ContDiffOn ℝ (⊤ : ℕ∞)
              (fun y => fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y) Ω :=
          ((contDiffOn_infty_iff_fderiv_of_isOpen hΩ_open).1 h_diffOn).2
        have h_eval : ContDiff ℝ (⊤ : ℕ∞)
            (fun (L : EuclN →L[ℝ] ℝ) => L (EuclideanSpace.single j 1)) :=
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff
        exact (h_eval.contDiffOn.comp h_fderiv_diff (mapsTo_univ _ _)).continuousOn
      have h_dens_fderiv_cont : ContinuousOn (fun y : EuclN =>
            (fderiv ℝ (densityOnEuclid (I := I) g α) y)
              (EuclideanSpace.single l 1)) Ω := by
        change ContinuousOn (densityDerivOnEuclid (I := I) g α l) Ω
        exact h_dens_deriv_cont
      have hψ_cont : Continuous ψ := hψ_smooth.continuous
      have hψ_support_K : tsupport ψ ⊆ K := le_refl _
      have hψ_partial_cont : ∀ j : Fin (Module.finrank ℝ E),
          Continuous (fun y : EuclN => (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) :=
        fun j => (hψ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
      have hψ_partial_support : ∀ j : Fin (Module.finrank ℝ E),
          tsupport (fun y : EuclN => (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) ⊆ K :=
        fun j => Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.VariationalIdentity.tsupport_fderiv_apply_single_subset ψ j
      have hψ_l_partial_cont : ∀ j : Fin (Module.finrank ℝ E),
          Continuous (fun y : EuclN => (fderiv ℝ ψ_l y) (EuclideanSpace.single j 1)) :=
        fun j => (hψ_l_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
      have hψ_l_partial_support : ∀ j : Fin (Module.finrank ℝ E),
          tsupport (fun y : EuclN => (fderiv ℝ ψ_l y) (EuclideanSpace.single j 1)) ⊆ K :=
        fun j =>
          (Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.VariationalIdentity.tsupport_fderiv_apply_single_subset ψ_l j).trans
            (Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.VariationalIdentity.tsupport_fderiv_apply_single_subset ψ l)
      have hvolK_finite : (volume : Measure EuclN) K < (⊤ : ℝ≥0∞) :=
        hK_compact.measure_lt_top
      have hvolK_finite' : (volume.restrict K : Measure EuclN) Set.univ < (⊤ : ℝ≥0∞) := by
        rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        exact hvolK_finite
      have : IsFiniteMeasure ((volume : Measure EuclN).restrict K) := ⟨hvolK_finite'⟩
      have h_M_m_int : IntegrableOn
          (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m
            D_m.directions) K (volume : Measure EuclN) := by
        have h_parent_m : MemWkp (d := Module.finrank ℝ E) m 2
            (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
              ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
            (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
          h_chart_H_m_plus_1.le_succ
        exact (chosenMthMixedPartialChartPushedU_locally_memLp
          (I := I) (M := M) g α u_h m h_parent_m D_m.directions
          hK_compact hK_in).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have h_M_m1_int : ∀ idx : Fin (m + 1) → Fin (Module.finrank ℝ E),
          IntegrableOn
            (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h (m + 1) idx)
            K (volume : Measure EuclN) :=
        fun idx =>
          (chosenMthMixedPartialChartPushedU_locally_memLp (I := I) (M := M) g α u_h
            (m + 1) h_chart_H_m_plus_1 idx
            hK_compact hK_in).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have h_M_m2_int : ∀ idx : Fin (m + 2) → Fin (Module.finrank ℝ E),
          IntegrableOn
            (chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h (m + 2) idx)
            K (volume : Measure EuclN) :=
        fun idx =>
          (chosenMthMixedPartialChartPushedU_locally_memLp (I := I) (M := M) g α u_h
            (m + 2) h_chart_H_m_plus_2 idx
            hK_compact hK_in).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have h_fChartEffective_int : IntegrableOn D_m.diffChartForcing K (volume : Measure EuclN) := by
        have h_global : MemLp D_m.diffChartForcing 2
            ((volume : Measure EuclN).restrict Ω) := h_fChartEffective_memW1p.1
        have h_eq : ((volume : Measure EuclN).restrict Ω).restrict K =
            (volume : Measure EuclN).restrict K := by
          rw [Measure.restrict_restrict hK_meas]; congr 1
          exact Set.inter_eq_self_of_subset_left hK_in
        have h_K : MemLp D_m.diffChartForcing 2 ((volume : Measure EuclN).restrict K) := by
          rw [← h_eq]; exact h_global.restrict K
        exact h_K.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have h_fChartEffective_wp_int : IntegrableOn
          (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l D_m.diffChartForcing Ω)
          K (volume : Measure EuclN) := by
        have h_global := chosenWeakPartialOrZero_memLp_of_mem h_fChartEffective_memW1p l
        have h_eq : ((volume : Measure EuclN).restrict Ω).restrict K =
            (volume : Measure EuclN).restrict K := by
          rw [Measure.restrict_restrict hK_meas]; congr 1
          exact Set.inter_eq_self_of_subset_left hK_in
        have h_K : MemLp (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l
            D_m.diffChartForcing Ω) 2
            ((volume : Measure EuclN).restrict K) := by
          rw [← h_eq]; exact h_global.restrict K
        exact h_K.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have h_int_LHS_m_pair : ∀ i j : Fin (Module.finrank ℝ E),
          Integrable (fun y => weightedInvGramOnEuclid (I := I) g α i j y *
              chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                (m + 1) (Fin.cons i D_m.directions) y *
              (fderiv ℝ ψ_l y) (EuclideanSpace.single j 1))
            ((volume : Measure EuclN).restrict Ω) := fun i j =>
        integrable_triple_helper (α := α) hK_compact hK_meas hK_in
          (h_aij_cont i j) (h_M_m1_int (Fin.cons i D_m.directions))
          (hψ_l_partial_cont j) (hψ_l_partial_support j)
      have h_int_A_pair : ∀ i j,
          Integrable (fun y =>
            (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
              (EuclideanSpace.single j 1) *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
              (m + 1) (Fin.cons i D_m.directions) y * ψ y)
            ((volume : Measure EuclN).restrict Ω) := fun i j =>
        integrable_triple_helper (α := α) hK_compact hK_meas hK_in
          (h_aij_fderiv_cont i j)
          (h_M_m1_int (Fin.cons i D_m.directions)) hψ_cont hψ_support_K
      have h_int_B_pair : ∀ i j,
          Integrable (fun y =>
            weightedInvGramDerivOnEuclid (I := I) g α i j l y *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
              (m + 2) (Fin.cons i (Fin.snoc D_m.directions j)) y * ψ y)
            ((volume : Measure EuclN).restrict Ω) := fun i j =>
        integrable_triple_helper (α := α) hK_compact hK_meas hK_in
          (h_daij_cont i j)
          (h_M_m2_int (Fin.cons i (Fin.snoc D_m.directions j))) hψ_cont hψ_support_K
      have h_int_PR_pair : ∀ i j,
          Integrable (fun y =>
            weightedInvGramOnEuclid (I := I) g α i j y *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
              (m + 2) (Fin.cons i (Fin.snoc D_m.directions l)) y *
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
            ((volume : Measure EuclN).restrict Ω) := fun i j =>
        integrable_triple_helper (α := α) hK_compact hK_meas hK_in
          (h_aij_cont i j)
          (h_M_m2_int (Fin.cons i (Fin.snoc D_m.directions l)))
          (hψ_partial_cont j) (hψ_partial_support j)
      let INT_LHS_principal_m_l : ℝ :=
        ∫ y in Ω,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                  (m + 1) (Fin.cons i D_m.directions) y *
                (fderiv ℝ ψ_l y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN)
      let INT_LHS_mass_m_l : ℝ :=
        ∫ y in Ω,
          densityOnEuclid (I := I) g α y *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m
              D_m.directions y * ψ_l y
          ∂(volume : Measure EuclN)
      let INT_RHS_m_l : ℝ :=
        ∫ y in Ω,
          densityOnEuclid (I := I) g α y * D_m.diffChartForcing y * ψ_l y
          ∂(volume : Measure EuclN)
      have h_level_m' :
          INT_LHS_principal_m_l + INT_LHS_mass_m_l = INT_RHS_m_l := h_level_m
      have h_swap_LHS_principal :
          INT_LHS_principal_m_l = ∑ i, ∑ j, INT_LHS_m_pair i j := by
        change (∫ y in Ω,
            (∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                weightedInvGramOnEuclid (I := I) g α i j y *
                  chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                    (m + 1) (Fin.cons i D_m.directions) y *
                  (fderiv ℝ ψ_l y) (EuclideanSpace.single j 1))
            ∂(volume : Measure EuclN)) = _
        rw [integral_finsetSum _ (fun i _ =>
          (integrable_finsetSum _ (fun j _ => h_int_LHS_m_pair i j)))]
        refine Finset.sum_congr rfl ?_; intro i _
        rw [integral_finsetSum _ (fun j _ => h_int_LHS_m_pair i j)]
      have h_sum_principal :
          ∑ i, ∑ j, INT_LHS_m_pair i j =
          (∑ i, ∑ j, A_pair i j) + (∑ i, ∑ j, B_pair i j) - (∑ i, ∑ j, PR_pair i j) := by
        calc
          ∑ i, ∑ j, INT_LHS_m_pair i j =
              ∑ i, ∑ j, (A_pair i j + B_pair i j - PR_pair i j) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            refine Finset.sum_congr rfl ?_
            intro j _
            exact h_principal_pair i j
          _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h_dens_fderiv_eq : ∀ y : EuclN,
          (fderiv ℝ (densityOnEuclid (I := I) g α) y) (EuclideanSpace.single l 1) =
            densityDerivOnEuclid (I := I) g α l y := fun _ => rfl
      let N_C : ℝ :=
        ∫ y in Ω, densityDerivOnEuclid (I := I) g α l y *
          chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m
            D_m.directions y * ψ y
          ∂(volume : Measure EuclN)
      let N_mass_new : ℝ :=
        ∫ y in Ω,
          densityOnEuclid (I := I) g α y *
          chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
            (m + 1) (Fin.snoc D_m.directions l) y * ψ y
          ∂(volume : Measure EuclN)
      have h_mass_ibp : INT_LHS_mass_m_l = -(N_C + N_mass_new) := by
        have hb := ibp_mass (I := I) (M := M) g α m D_m.directions
          h_chart_H_m_plus_1 l hψ_smooth hψ_cs hψ_support
        change (∫ y in Ω,
            densityOnEuclid (I := I) g α y *
              chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m
                D_m.directions y * ψ_l y
            ∂(volume : Measure EuclN)) = _
        rw [hb]
        rfl
      let N_D : ℝ :=
        ∫ y in Ω, densityDerivOnEuclid (I := I) g α l y *
          D_m.diffChartForcing y * ψ y
          ∂(volume : Measure EuclN)
      let N_E : ℝ :=
        ∫ y in Ω, densityOnEuclid (I := I) g α y *
          chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l D_m.diffChartForcing Ω y * ψ y
          ∂(volume : Measure EuclN)
      have h_rhs_ibp : INT_RHS_m_l = -(N_D + N_E) := by
        have hb := ibp_density_fChartEffectivePrev (I := I) (M := M) g α
          h_fChartEffective_memW1p l hψ_smooth hψ_cs hψ_support
        change (∫ y in Ω,
            densityOnEuclid (I := I) g α y * D_m.diffChartForcing y * ψ_l y
            ∂(volume : Measure EuclN)) = _
        rw [hb]
        rfl
      have h_combine : (∑ i, ∑ j, PR_pair i j) + N_mass_new =
          (∑ i, ∑ j, A_pair i j) + (∑ i, ∑ j, B_pair i j) +
            (-N_C) + N_D + N_E := by
        have h := h_level_m'
        rw [h_swap_LHS_principal, h_sum_principal, h_mass_ibp, h_rhs_ibp] at h
        linarith only [h]
      let I_step_RHS : ℝ :=
        ∫ y in Ω,
          densityOnEuclid (I := I) g α y *
            fChartEffectiveStep (I := I) (M := M) g α u_h m D_m.directions
              D_m.diffChartForcing l y * ψ y
          ∂(volume : Measure EuclN)
      let LHS_principal_new : ℝ :=
        ∫ y in Ω,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                  (m + 2) (Fin.cons i (Fin.snoc D_m.directions l)) y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN)
      have h_LHS_principal_new_eq : LHS_principal_new = ∑ i, ∑ j, PR_pair i j := by
        change (∫ y in Ω,
            (∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                weightedInvGramOnEuclid (I := I) g α i j y *
                  chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                    (m + 2) (Fin.cons i (Fin.snoc D_m.directions l)) y *
                  (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
            ∂(volume : Measure EuclN)) = _
        rw [integral_finsetSum _ (fun i _ =>
          (integrable_finsetSum _ (fun j _ => h_int_PR_pair i j)))]
        refine Finset.sum_congr rfl ?_; intro i _
        rw [integral_finsetSum _ (fun j _ => h_int_PR_pair i j)]
      have h_M_m_ae :
          chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m D_m.directions
            =ᵐ[(volume : Measure EuclN).restrict (Ω \ Kα)]
            (fun _ : EuclN => (0 : ℝ)) :=
        chosenMthMixedPartialChartPushedU_ae_zero_off_chartImagePOUTsupport
          (I := I) (M := M) g α u_h m h_chart_H_m_plus_1.le_succ D_m.directions
      have h_M_m1_ae : ∀ idx : Fin (m + 1) → Fin (Module.finrank ℝ E),
          chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h (m + 1) idx
            =ᵐ[(volume : Measure EuclN).restrict (Ω \ Kα)]
            (fun _ : EuclN => (0 : ℝ)) := fun idx =>
        chosenMthMixedPartialChartPushedU_ae_zero_off_chartImagePOUTsupport
          (I := I) (M := M) g α u_h (m + 1) h_chart_H_m_plus_1 idx
      have h_M_m2_ae : ∀ idx : Fin (m + 2) → Fin (Module.finrank ℝ E),
          chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h (m + 2) idx
            =ᵐ[(volume : Measure EuclN).restrict (Ω \ Kα)]
            (fun _ : EuclN => (0 : ℝ)) := fun idx =>
        chosenMthMixedPartialChartPushedU_ae_zero_off_chartImagePOUTsupport
          (I := I) (M := M) g α u_h (m + 2) h_chart_H_m_plus_2 idx
      have h_fChartEffective_wp_ae :
          chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l D_m.diffChartForcing Ω
            =ᵐ[(volume : Measure EuclN).restrict (Ω \ Kα)]
            (fun _ : EuclN => (0 : ℝ)) := by
        exact
          DiffChart.TwiceDifferentiated.chosenWeakPartialOrZero_ae_zero_of_ae_eq_zero_on_open
            (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
            hΩ_open hΩ_diff_Kα_open (fun _ hy => hy.1)
            h_fChartEffective_memW1p h_fChartEffective_ae_zero_off_K l
      have h_numer_ae_zero :
          ∀ᵐ y ∂((volume : Measure EuclN).restrict (Ω \ Kα)),
            fChartEffectiveStepNumerator (I := I) (M := M) g α u_h m D_m.directions
              D_m.diffChartForcing l y = 0 := by
        have h_M_m1_each : ∀ i : Fin (Module.finrank ℝ E),
            ∀ᵐ y ∂((volume : Measure EuclN).restrict (Ω \ Kα)),
              chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h (m + 1)
                (Fin.cons i D_m.directions) y = 0 :=
          fun i => h_M_m1_ae (Fin.cons i D_m.directions)
        have h_M_m2_j_each : ∀ i j : Fin (Module.finrank ℝ E),
            ∀ᵐ y ∂((volume : Measure EuclN).restrict (Ω \ Kα)),
              chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h (m + 2)
                (Fin.cons i (Fin.snoc D_m.directions j)) y = 0 :=
          fun i j => h_M_m2_ae (Fin.cons i (Fin.snoc D_m.directions j))
        have h_M_m1_all : ∀ᵐ y ∂((volume : Measure EuclN).restrict (Ω \ Kα)),
            ∀ i : Fin (Module.finrank ℝ E),
              chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h (m + 1)
                (Fin.cons i D_m.directions) y = 0 := by
          rw [ae_all_iff]; exact h_M_m1_each
        have h_M_m2_j_all : ∀ᵐ y ∂((volume : Measure EuclN).restrict (Ω \ Kα)),
            ∀ i j : Fin (Module.finrank ℝ E),
              chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h (m + 2)
                (Fin.cons i (Fin.snoc D_m.directions j)) y = 0 := by
          rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact h_M_m2_j_each i
        filter_upwards [h_M_m_ae, h_M_m1_all, h_M_m2_j_all,
          h_fChartEffective_ae_zero_off_K, h_fChartEffective_wp_ae] with y h_M_m_y h_M_m1_y
          h_M_m2_j_y h_fE_y h_fE_wp_y
        unfold fChartEffectiveStepNumerator
        have h_A_zero :
            (∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
                    (EuclideanSpace.single j 1) *
                  chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h (m + 1)
                    (Fin.cons i D_m.directions) y) = 0 := by
          refine Finset.sum_eq_zero ?_; intro i _
          refine Finset.sum_eq_zero ?_; intro _ _
          rw [h_M_m1_y i, mul_zero]
        have h_B_zero :
            (∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                weightedInvGramDerivOnEuclid (I := I) g α i j l y *
                  chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h (m + 2)
                    (Fin.cons i (Fin.snoc D_m.directions j)) y) = 0 := by
          refine Finset.sum_eq_zero ?_; intro i _
          refine Finset.sum_eq_zero ?_; intro j _
          rw [h_M_m2_j_y i j, mul_zero]
        rw [h_A_zero, h_B_zero, h_M_m_y, h_fE_y, h_fE_wp_y]
        simp only [mul_zero, add_zero, sub_zero]
      have h_step_RHS_eq_indicator :
          I_step_RHS =
          ∫ y in Ω,
            Set.indicator Kα
              (fun z => fChartEffectiveStepNumerator (I := I) (M := M) g α u_h m
                D_m.directions D_m.diffChartForcing l z) y * ψ y
            ∂(volume : Measure EuclN) := by
        change (∫ y in Ω,
            densityOnEuclid (I := I) g α y *
              fChartEffectiveStep (I := I) (M := M) g α u_h m D_m.directions
                D_m.diffChartForcing l y * ψ y
            ∂(volume : Measure EuclN)) = _
        refine setIntegral_congr_fun hΩ_meas (fun y hy => ?_)
        have h_pt := density_mul_fChartEffectiveStep_eq_indicator_numerator
          (I := I) (M := M) g α u_h m D_m.directions D_m.diffChartForcing l y hy
        rw [show densityOnEuclid (I := I) g α y *
            fChartEffectiveStep (I := I) (M := M) g α u_h m D_m.directions
              D_m.diffChartForcing l y * ψ y =
            (densityOnEuclid (I := I) g α y *
              fChartEffectiveStep (I := I) (M := M) g α u_h m D_m.directions
                D_m.diffChartForcing l y) * ψ y from rfl]
        rw [h_pt]
      have h_indicator_eq_numerator :
          ∫ y in Ω,
            Set.indicator Kα
              (fun z => fChartEffectiveStepNumerator (I := I) (M := M) g α u_h m
                D_m.directions D_m.diffChartForcing l z) y * ψ y
            ∂(volume : Measure EuclN) =
          ∫ y in Ω,
            fChartEffectiveStepNumerator (I := I) (M := M) g α u_h m D_m.directions
              D_m.diffChartForcing l y * ψ y
            ∂(volume : Measure EuclN) := by
        refine MeasureTheory.integral_congr_ae ?_
        refine (ae_restrict_iff' hΩ_meas).mpr ?_
        have h_off : ∀ᵐ y ∂(volume : Measure EuclN),
            y ∈ Ω \ Kα →
            fChartEffectiveStepNumerator (I := I) (M := M) g α u_h m D_m.directions
              D_m.diffChartForcing l y = 0 := by
          rw [← ae_restrict_iff' hΩ_diff_Kα_meas]
          exact h_numer_ae_zero
        filter_upwards [h_off] with y hy hy_Ω
        by_cases hy_Kα : y ∈ Kα
        · rw [Set.indicator_of_mem hy_Kα]
        · rw [Set.indicator_of_notMem hy_Kα]
          have hy_diff : y ∈ Ω \ Kα := ⟨hy_Ω, hy_Kα⟩
          rw [hy hy_diff]
      have h_step_RHS_eq_num : I_step_RHS =
          ∫ y in Ω,
            fChartEffectiveStepNumerator (I := I) (M := M) g α u_h m D_m.directions
              D_m.diffChartForcing l y * ψ y
            ∂(volume : Measure EuclN) := by
        rw [h_step_RHS_eq_indicator]; exact h_indicator_eq_numerator
      have h_int_C : Integrable (fun y =>
          densityDerivOnEuclid (I := I) g α l y *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m
              D_m.directions y * ψ y)
          ((volume : Measure EuclN).restrict Ω) :=
        integrable_triple_helper (α := α) hK_compact hK_meas hK_in
          h_dens_deriv_cont h_M_m_int hψ_cont hψ_support_K
      have h_int_D : Integrable (fun y =>
          densityDerivOnEuclid (I := I) g α l y * D_m.diffChartForcing y * ψ y)
          ((volume : Measure EuclN).restrict Ω) :=
        integrable_triple_helper (α := α) hK_compact hK_meas hK_in
          h_dens_deriv_cont h_fChartEffective_int hψ_cont hψ_support_K
      have h_int_E : Integrable (fun y =>
          densityOnEuclid (I := I) g α y *
          chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l D_m.diffChartForcing Ω y * ψ y)
          ((volume : Measure EuclN).restrict Ω) :=
        integrable_triple_helper (α := α) hK_compact hK_meas hK_in
          h_dens_cont h_fChartEffective_wp_int hψ_cont hψ_support_K
      have h_numer_decomp :
          (∫ y in Ω,
            fChartEffectiveStepNumerator (I := I) (M := M) g α u_h m D_m.directions
              D_m.diffChartForcing l y * ψ y
            ∂(volume : Measure EuclN)) =
          (∑ i, ∑ j, A_pair i j) + (∑ i, ∑ j, B_pair i j) - N_C + N_D + N_E := by
        exact integral_double_sum_add_sub_mul ((volume : Measure EuclN).restrict Ω)
          (fun i j y =>
            (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
                (EuclideanSpace.single j 1) *
              chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                (m + 1) (Fin.cons i D_m.directions) y)
          (fun i j y =>
            weightedInvGramDerivOnEuclid (I := I) g α i j l y *
              chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h
                (m + 2) (Fin.cons i (Fin.snoc D_m.directions j)) y)
          (fun y => densityDerivOnEuclid (I := I) g α l y *
            chosenMthMixedPartialChartPushedU (I := I) (M := M) g α u_h m D_m.directions y)
          (fun y => densityDerivOnEuclid (I := I) g α l y * D_m.diffChartForcing y)
          (fun y => densityOnEuclid (I := I) g α y *
            chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l D_m.diffChartForcing Ω y)
          ψ h_int_A_pair h_int_B_pair h_int_C h_int_D h_int_E
      change LHS_principal_new + N_mass_new = I_step_RHS
      rw [h_LHS_principal_new_eq, h_step_RHS_eq_num, h_numer_decomp]
      simpa only [sub_eq_add_neg] using h_combine)




end DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.VariationalIdentity

section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.VariationalIdentity




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

open DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear
open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart
open DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.NirenbergInterior
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

def dirsOf (dirs_seq : ℕ → Fin (Module.finrank ℝ E)) (m : ℕ) :
    Fin m → Fin (Module.finrank ℝ E) :=
  fun i => dirs_seq i.val

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
@[simp] private lemma dirsOf_zero (dirs_seq : ℕ → Fin (Module.finrank ℝ E)) :
    dirsOf dirs_seq 0 = Fin.elim0 := by
  funext i; exact i.elim0

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma dirsOf_succ (dirs_seq : ℕ → Fin (Module.finrank ℝ E)) (m : ℕ) :
    dirsOf dirs_seq (m + 1) = Fin.snoc (dirsOf dirs_seq m) (dirs_seq m) := by
  funext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, hj⟩ | hlast
  · subst hj
    rw [Fin.snoc_castSucc]
    rfl
  · subst hlast
    rw [Fin.snoc_last]
    rfl

structure CanonicalIteratedDataBundle
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g)
    (dirs_seq : ℕ → Fin (Module.finrank ℝ E)) (m : ℕ) where
  data : IteratedDiffChartBilinearData (I := I) (M := M) g α u_h m
  directions_eq : data.directions = dirsOf dirs_seq m
  fChartEffective_memW1p :
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 data.diffChartForcing
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
  fChartEffective_ae_zero_off_K :
    data.diffChartForcing =ᵐ[(volume : Measure EuclN).restrict
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α \
        Sobolev.Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α)]
      (fun _ : EuclN => (0 : ℝ))

namespace CanonicalIteratedDataBundle

def ofBase
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (dirs_seq : ℕ → Fin (Module.finrank ℝ E))
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_base_f_chart_memW1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (h_base_f_chart_ae_zero :
      (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart =ᵐ[(volume : Measure EuclN).restrict
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α \
            Sobolev.Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α)]
        (fun _ : EuclN => (0 : ℝ))) :
    CanonicalIteratedDataBundle (I := I) (M := M) g α u_h dirs_seq 0 where
  data := IteratedDiffChartBilinearData.ofBase
    (I := I) (M := M) g α hu_h
  directions_eq := by
    funext i; exact i.elim0
  fChartEffective_memW1p := h_base_f_chart_memW1p
  fChartEffective_ae_zero_off_K := h_base_f_chart_ae_zero

def step
    {g : SmoothRiemannianMetric I M} {α : M}
    {u_h : H1Compl (I := I) (M := M) g}
    {dirs_seq : ℕ → Fin (Module.finrank ℝ E)} {m : ℕ}
    (B_m : CanonicalIteratedDataBundle (I := I) (M := M) g α u_h dirs_seq m)
    (h_chart_H_m_plus_1 :
      MemWkp (d := Module.finrank ℝ E) (m + 1) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (h_chart_H_m_plus_2 :
      MemWkp (d := Module.finrank ℝ E) (m + 2) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (h_next_fChartEffective_memW1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
        (fChartEffectiveStep (I := I) (M := M) g α u_h m B_m.data.directions
          B_m.data.diffChartForcing (dirs_seq m))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) :
    CanonicalIteratedDataBundle (I := I) (M := M) g α u_h dirs_seq (m + 1) where
  data := iteratedDiffChartBilinearDataStep (I := I) (M := M) g α
    (u_h := u_h) m B_m.data (dirs_seq m)
    h_chart_H_m_plus_1 h_chart_H_m_plus_2
    B_m.fChartEffective_memW1p B_m.fChartEffective_ae_zero_off_K
  directions_eq := by
    change Fin.snoc B_m.data.directions (dirs_seq m) = dirsOf dirs_seq (m + 1)
    rw [B_m.directions_eq, dirsOf_succ]
  fChartEffective_memW1p := h_next_fChartEffective_memW1p
  fChartEffective_ae_zero_off_K := by
    change fChartEffectiveStep (I := I) (M := M) g α u_h m B_m.data.directions
        B_m.data.diffChartForcing (dirs_seq m) =ᵐ[
      (volume : Measure EuclN).restrict
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α \
          Sobolev.Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α)]
        (fun _ : EuclN => (0 : ℝ))
    have h_diff_open : IsOpen
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α \
          Sobolev.Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α) :=
      (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α).sdiff
        (Sobolev.Approximation.Density.chartImagePOUTsupport_isCompact (I := I) (M := M) α).isClosed
    refine (ae_restrict_iff' h_diff_open.measurableSet).mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro y hy
    unfold fChartEffectiveStep
    exact Set.indicator_of_notMem hy.2 _

end CanonicalIteratedDataBundle

def ChartHRegularityHypothesis
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) (M_max : ℕ) : Prop :=
  ∀ k ≤ M_max,
    MemWkp (d := Module.finrank ℝ E) k 2
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)

def fChartEffectiveStepMemW1p
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g)
    (dirs_seq : ℕ → Fin (Module.finrank ℝ E)) (M_max : ℕ) : Prop :=
  ∀ m < M_max,
    ∀ (D_m : IteratedDiffChartBilinearData (I := I) (M := M) g α u_h m),
    D_m.directions = dirsOf dirs_seq m →
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 D_m.diffChartForcing
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) →
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (fChartEffectiveStep (I := I) (M := M) g α u_h m D_m.directions
        D_m.diffChartForcing (dirs_seq m))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)

def canonicalBundle
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (dirs_seq : ℕ → Fin (Module.finrank ℝ E))
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_base_f_chart_memW1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (h_base_f_chart_ae_zero :
      (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart =ᵐ[(volume : Measure EuclN).restrict
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α \
            Sobolev.Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α)]
        (fun _ : EuclN => (0 : ℝ)))
    (m : ℕ)
    (h_chart_H_seq : ChartHRegularityHypothesis (I := I) (M := M) g α u_h (m + 2))
    (h_step_propagator :
      fChartEffectiveStepMemW1p (I := I) (M := M) g α u_h dirs_seq m) :
    CanonicalIteratedDataBundle (I := I) (M := M) g α u_h dirs_seq m := by
  induction m with
  | zero =>
      exact CanonicalIteratedDataBundle.ofBase (I := I) (M := M) g α
        dirs_seq hu_h h_base_f_chart_memW1p h_base_f_chart_ae_zero
  | succ m ih =>
      have h_chart_H_seq_m : ChartHRegularityHypothesis (I := I) (M := M) g α u_h (m + 2) := by
        intro k hk
        exact h_chart_H_seq k (hk.trans (by omega))
      have h_step_propagator_m : fChartEffectiveStepMemW1p
          (I := I) (M := M) g α u_h dirs_seq m := by
        intro k hk D_k h_dirs h_W1p
        exact h_step_propagator k (hk.trans (Nat.lt_succ_self _)) D_k h_dirs h_W1p
      let B_m := ih h_chart_H_seq_m h_step_propagator_m
      have h_chart_H_m_plus_1 := h_chart_H_seq (m + 1) (by omega)
      have h_chart_H_m_plus_2 := h_chart_H_seq (m + 2) (by omega)
      have h_next_W1p := h_step_propagator m (Nat.lt_succ_self _) B_m.data
        B_m.directions_eq B_m.fChartEffective_memW1p
      exact CanonicalIteratedDataBundle.step (I := I) (M := M)
        (g := g) (α := α) (u_h := u_h) (dirs_seq := dirs_seq) (m := m)
        B_m h_chart_H_m_plus_1 h_chart_H_m_plus_2 h_next_W1p

def iteratedDiffChartBilinearDataCanonical
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (dirs_seq : ℕ → Fin (Module.finrank ℝ E))
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_base_f_chart_memW1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (h_base_f_chart_ae_zero :
      (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart =ᵐ[(volume : Measure EuclN).restrict
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α \
            Sobolev.Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α)]
        (fun _ : EuclN => (0 : ℝ)))
    (m : ℕ)
    (h_chart_H_seq : ChartHRegularityHypothesis (I := I) (M := M) g α u_h (m + 2))
    (h_step_propagator :
      fChartEffectiveStepMemW1p (I := I) (M := M) g α u_h dirs_seq m) :
    IteratedDiffChartBilinearData (I := I) (M := M) g α u_h m :=
  (canonicalBundle (I := I) (M := M) g α dirs_seq hu_h h_base_f_chart_memW1p
    h_base_f_chart_ae_zero m h_chart_H_seq h_step_propagator).data

theorem fChartEffective_at_level_ae_zero_off_K_alpha
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (dirs_seq : ℕ → Fin (Module.finrank ℝ E))
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_base_f_chart_memW1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (h_base_f_chart_ae_zero :
      (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart =ᵐ[(volume : Measure EuclN).restrict
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α \
            Sobolev.Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α)]
        (fun _ : EuclN => (0 : ℝ)))
    (m : ℕ)
    (h_chart_H_seq : ChartHRegularityHypothesis (I := I) (M := M) g α u_h (m + 2))
    (h_step_propagator :
      fChartEffectiveStepMemW1p (I := I) (M := M) g α u_h dirs_seq m) :
    (iteratedDiffChartBilinearDataCanonical (I := I) (M := M) g α
        dirs_seq hu_h h_base_f_chart_memW1p h_base_f_chart_ae_zero m
        h_chart_H_seq h_step_propagator).diffChartForcing =ᵐ[
      (volume : Measure EuclN).restrict
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α \
          Sobolev.Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α)]
      (fun _ : EuclN => (0 : ℝ)) :=
  (canonicalBundle (I := I) (M := M) g α dirs_seq hu_h h_base_f_chart_memW1p
    h_base_f_chart_ae_zero m h_chart_H_seq h_step_propagator).fChartEffective_ae_zero_off_K

def FChartEffectiveStepMemWkpHypothesis
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g)
    (dirs_seq : ℕ → Fin (Module.finrank ℝ E)) (M_max K : ℕ) : Prop :=
  ∀ (m : ℕ), m < M_max →
    ∀ (D_m : IteratedDiffChartBilinearData (I := I) (M := M) g α u_h m),
    D_m.directions = dirsOf dirs_seq m →
    MemWkp (d := Module.finrank ℝ E) ((K + (M_max - 1 - m)) + 1) 2
      D_m.diffChartForcing (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) →
    MemWkp (d := Module.finrank ℝ E) (K + (M_max - 1 - m)) 2
      (fChartEffectiveStep (I := I) (M := M) g α u_h m D_m.directions
        D_m.diffChartForcing (dirs_seq m))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)

structure CanonicalBundleWithMemWkp
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g)
    (dirs_seq : ℕ → Fin (Module.finrank ℝ E)) (M_max K m : ℕ) extends
    CanonicalIteratedDataBundle (I := I) (M := M) g α u_h dirs_seq m where
  fChartEffective_memWkp :
    MemWkp (d := Module.finrank ℝ E) (K + (M_max - m)) 2 data.diffChartForcing
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)

namespace CanonicalBundleWithMemWkp

def ofBase
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (dirs_seq : ℕ → Fin (Module.finrank ℝ E))
    (M_max K : ℕ)
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_base_f_chart_memW1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (h_base_f_chart_ae_zero :
      (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart =ᵐ[(volume : Measure EuclN).restrict
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α \
            Sobolev.Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α)]
        (fun _ : EuclN => (0 : ℝ)))
    (h_base_f_chart_memWkp :
      MemWkp (d := Module.finrank ℝ E) (K + M_max) 2
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) :
    CanonicalBundleWithMemWkp (I := I) (M := M) g α u_h dirs_seq M_max K 0 :=
  { toCanonicalIteratedDataBundle :=
      CanonicalIteratedDataBundle.ofBase (I := I) (M := M) g α dirs_seq hu_h
        h_base_f_chart_memW1p h_base_f_chart_ae_zero
    fChartEffective_memWkp := by
      change MemWkp (d := Module.finrank ℝ E) (K + (M_max - 0)) 2
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
      have h_eq : M_max - 0 = M_max := Nat.sub_zero _
      rw [h_eq]
      exact h_base_f_chart_memWkp }

def step
    {g : SmoothRiemannianMetric I M} {α : M}
    {u_h : H1Compl (I := I) (M := M) g}
    {dirs_seq : ℕ → Fin (Module.finrank ℝ E)}
    {M_max K m : ℕ}
    (B_m : CanonicalBundleWithMemWkp (I := I) (M := M) g α u_h dirs_seq
      M_max K m)
    (h_chart_H_m_plus_1 :
      MemWkp (d := Module.finrank ℝ E) (m + 1) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (h_chart_H_m_plus_2 :
      MemWkp (d := Module.finrank ℝ E) (m + 2) 2
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (h_step_W1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
        (fChartEffectiveStep (I := I) (M := M) g α u_h m B_m.data.directions
          B_m.data.diffChartForcing (dirs_seq m))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (h_step_memWkp :
      MemWkp (d := Module.finrank ℝ E) (K + (M_max - (m + 1))) 2
        (fChartEffectiveStep (I := I) (M := M) g α u_h m B_m.data.directions
          B_m.data.diffChartForcing (dirs_seq m))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) :
    CanonicalBundleWithMemWkp (I := I) (M := M) g α u_h dirs_seq
      M_max K (m + 1) :=
  { toCanonicalIteratedDataBundle :=
      CanonicalIteratedDataBundle.step (I := I) (M := M)
        (g := g) (α := α) (u_h := u_h) (dirs_seq := dirs_seq) (m := m)
        B_m.toCanonicalIteratedDataBundle h_chart_H_m_plus_1 h_chart_H_m_plus_2
        h_step_W1p
    fChartEffective_memWkp := h_step_memWkp }

end CanonicalBundleWithMemWkp

def canonicalBundleWithMemWkp
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (dirs_seq : ℕ → Fin (Module.finrank ℝ E))
    (M_max K : ℕ)
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_base_f_chart_memW1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (h_base_f_chart_ae_zero :
      (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart =ᵐ[(volume : Measure EuclN).restrict
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α \
            Sobolev.Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α)]
        (fun _ : EuclN => (0 : ℝ)))
    (h_base_f_chart_memWkp :
      MemWkp (d := Module.finrank ℝ E) (K + M_max) 2
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (h_chart_H_seq : ChartHRegularityHypothesis (I := I) (M := M) g α u_h (M_max + 2))
    (h_step_W1p : fChartEffectiveStepMemW1p (I := I) (M := M) g α u_h dirs_seq M_max)
    (h_step_memWkp :
      FChartEffectiveStepMemWkpHypothesis (I := I) (M := M) g α u_h dirs_seq M_max K)
    (m : ℕ) (hm : m ≤ M_max) :
    CanonicalBundleWithMemWkp (I := I) (M := M) g α u_h dirs_seq
      M_max K m := by
  induction m with
  | zero =>
      exact CanonicalBundleWithMemWkp.ofBase (I := I) (M := M) g α dirs_seq
        M_max K hu_h h_base_f_chart_memW1p h_base_f_chart_ae_zero
        h_base_f_chart_memWkp
  | succ m ih =>
      have hm_le : m ≤ M_max := (Nat.le_succ _).trans hm
      let B_m := ih hm_le
      have h_chart_H_m_plus_1 := h_chart_H_seq (m + 1) (by omega)
      have h_chart_H_m_plus_2 := h_chart_H_seq (m + 2) (by omega)
      have h_step_w1p_m :=
        h_step_W1p m hm B_m.data B_m.directions_eq B_m.fChartEffective_memW1p
      have h_idx_eq : M_max - 1 - m = M_max - (m + 1) := by omega
      have h_idx_eq_2 : K + (M_max - m) = (K + (M_max - 1 - m)) + 1 := by
        omega
      have h_Bm_memWkp := B_m.fChartEffective_memWkp
      have h_Bm_memWkp' :
          MemWkp (d := Module.finrank ℝ E) ((K + (M_max - 1 - m)) + 1) 2
            B_m.data.diffChartForcing
            (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
        rw [← h_idx_eq_2]; exact h_Bm_memWkp
      have h_step_memWkp_m :=
        h_step_memWkp m hm B_m.data B_m.directions_eq h_Bm_memWkp'
      rw [h_idx_eq] at h_step_memWkp_m
      exact CanonicalBundleWithMemWkp.step (I := I) (M := M)
        (g := g) (α := α) (u_h := u_h) (dirs_seq := dirs_seq)
        (M_max := M_max) (K := K) (m := m) B_m
        h_chart_H_m_plus_1 h_chart_H_m_plus_2 h_step_w1p_m h_step_memWkp_m

def iteratedDiffChartBilinearDataCanonicalMemWkp
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (dirs_seq : ℕ → Fin (Module.finrank ℝ E))
    (m K : ℕ)
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_base_f_chart_memW1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (h_base_f_chart_ae_zero :
      (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart =ᵐ[(volume : Measure EuclN).restrict
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α \
            Sobolev.Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α)]
        (fun _ : EuclN => (0 : ℝ)))
    (h_base_f_chart_memWkp :
      MemWkp (d := Module.finrank ℝ E) (K + m) 2
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (h_chart_H_seq : ChartHRegularityHypothesis (I := I) (M := M) g α u_h (m + 2))
    (h_step_propagator :
      fChartEffectiveStepMemW1p (I := I) (M := M) g α u_h dirs_seq m)
    (h_step_memWkp :
      FChartEffectiveStepMemWkpHypothesis (I := I) (M := M) g α u_h dirs_seq m K) :
    IteratedDiffChartBilinearData (I := I) (M := M) g α u_h m :=
  (canonicalBundleWithMemWkp (I := I) (M := M) g α dirs_seq m K
    hu_h h_base_f_chart_memW1p h_base_f_chart_ae_zero h_base_f_chart_memWkp
    h_chart_H_seq h_step_propagator h_step_memWkp m (le_refl _)).data

theorem fChartEffective_at_level_memWkp_K
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (dirs_seq : ℕ → Fin (Module.finrank ℝ E))
    (m K : ℕ)
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_base_f_chart_memW1p :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (h_base_f_chart_ae_zero :
      (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart =ᵐ[(volume : Measure EuclN).restrict
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α \
            Sobolev.Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α)]
        (fun _ : EuclN => (0 : ℝ)))
    (h_base_f_chart_memWkp :
      MemWkp (d := Module.finrank ℝ E) (K + m) 2
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (h_chart_H_seq : ChartHRegularityHypothesis (I := I) (M := M) g α u_h (m + 2))
    (h_step_propagator :
      fChartEffectiveStepMemW1p (I := I) (M := M) g α u_h dirs_seq m)
    (h_step_memWkp :
      FChartEffectiveStepMemWkpHypothesis (I := I) (M := M) g α u_h dirs_seq m K) :
    MemWkp (d := Module.finrank ℝ E) K 2
      (iteratedDiffChartBilinearDataCanonicalMemWkp (I := I) (M := M) g α
        dirs_seq m K hu_h h_base_f_chart_memW1p h_base_f_chart_ae_zero
        h_base_f_chart_memWkp h_chart_H_seq h_step_propagator
        h_step_memWkp).diffChartForcing
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h_mem := (canonicalBundleWithMemWkp (I := I) (M := M) g α dirs_seq
    m K hu_h h_base_f_chart_memW1p h_base_f_chart_ae_zero h_base_f_chart_memWkp
    h_chart_H_seq h_step_propagator h_step_memWkp m (le_refl _)).fChartEffective_memWkp
  have h_idx_eq : K + (m - m) = K := by
    rw [Nat.sub_self, Nat.add_zero]
  rw [h_idx_eq] at h_mem
  exact h_mem




end DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.VariationalIdentity

end

end

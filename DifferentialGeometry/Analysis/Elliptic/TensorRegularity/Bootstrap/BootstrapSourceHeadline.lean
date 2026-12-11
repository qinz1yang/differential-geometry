module

public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.Bootstrap.BootstrapSource
public import DifferentialGeometry.Geometry.Coordinates.EuclidPartial
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Monoid.Canonical.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section


noncomputable section

open Bundle Manifold Set Filter MeasureTheory Topology Function
open scoped Manifold Topology ContDiff BigOperators Matrix InnerProductSpace
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry.Analysis.Elliptic.TensorRegularity.Bootstrap




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev.Euclidean


private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

section Headline

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

local notation "dimE" => Module.finrank ℝ E

omit [T2Space M] in
omit [NeZero dimE] in
private lemma exists_densityMul_sourcePairingCoeff_wkpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) {K : Set EuclN}
    (hK : IsCompact K) (hK_target : K ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
    (m : ℕ) (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {F : SmoothCcTensor g r s},
      tsupport F.toFun ⊆ (chartAt H α).source →
      (∀ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
        tsupport (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s F α P) ⊆ K) →
      ∀ {Ω'' : Set EuclN}, IsOpen Ω'' →
      Ω'' ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α →
      MemWkp (d := dimE) m 2
          (fun y => densityOnEuclid (I := I) g α y *
            WeakSolution.sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y) Ω'' ∧
        iteratedWeakSobolevNorm (d := dimE) m 2
            (fun y => densityOnEuclid (I := I) g α y *
              WeakSolution.sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y) Ω'' ≤
          ENNReal.ofReal Kc *
            ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
              iteratedWeakSobolevNorm (d := dimE) m 2
                (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s F α P) Ω'' := by
  classical
  set cF : DirichletForm.CovChartMetricGramInv.CompIdx E r s × DirichletForm.CovChartMetricGramInv.CompIdx E r s → EuclN → ℝ :=
    fun a y => densityOnEuclid (I := I) g α y *
      DirichletForm.gramInvEntry (I := I) (M := M) g r s α a.1 P₀ y *
      CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α a.2 a.1 y with hcF_def
  have hcF_cd : ∀ a ∈ (Finset.univ : Finset (DirichletForm.CovChartMetricGramInv.CompIdx E r s × DirichletForm.CovChartMetricGramInv.CompIdx E r s)),
      ContDiffOn ℝ ∞ (cF a) (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    intro a _
    exact ((densityOnEuclid_contDiffOn (I := I) g α).mul
      (DirichletForm.gramInvEntry_contDiffOn (I := I) (M := M) g r s α a.1 P₀)).mul
      (CovDeriv.covChartMetricGram_contDiffOn (I := I) (M := M) g r s α a.2 a.1)
  obtain ⟨Kc, hKc_nn, hKc⟩ :=
    exists_wkpNorm_chartCoeffSum_bddBy (I := I) (M := M) α hK hK_target m
      Finset.univ cF hcF_cd
  refine ⟨Kc, hKc_nn, ?_⟩
  intro F hF_support hF_K Ω'' hΩ''_open hΩ''_target
  set vF : DirichletForm.CovChartMetricGramInv.CompIdx E r s × DirichletForm.CovChartMetricGramInv.CompIdx E r s → EuclN → ℝ :=
    fun a => WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s F α a.2 with hvF_def
  have hvF_cd : ∀ a ∈ (Finset.univ : Finset (DirichletForm.CovChartMetricGramInv.CompIdx E r s × DirichletForm.CovChartMetricGramInv.CompIdx E r s)),
      ContDiff ℝ ∞ (vF a) := fun a _ =>
    WeakSolution.tensorComponentEuclid_contDiff (I := I) (M := M) g r s F α a.2 hF_support
  have hvF_compact : ∀ a ∈ (Finset.univ : Finset (DirichletForm.CovChartMetricGramInv.CompIdx E r s × DirichletForm.CovChartMetricGramInv.CompIdx E r s)),
      HasCompactSupport (vF a) := fun a _ =>
    WeakSolution.tensorComponentEuclid_hasCompactSupport (I := I) (M := M) g r s F α a.2 hF_support
  have hvF_K : ∀ a ∈ (Finset.univ : Finset (DirichletForm.CovChartMetricGramInv.CompIdx E r s × DirichletForm.CovChartMetricGramInv.CompIdx E r s)),
      tsupport (vF a) ⊆ K := fun a _ => hF_K a.2
  have hvF_bd : ∀ a ∈ (Finset.univ : Finset (DirichletForm.CovChartMetricGramInv.CompIdx E r s × DirichletForm.CovChartMetricGramInv.CompIdx E r s)),
      iteratedWeakSobolevNorm (d := dimE) m 2 (vF a) Ω'' ≤
        ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s, iteratedWeakSobolevNorm (d := dimE) m 2
          (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s F α P) Ω'' := by
    intro a _
    exact Finset.single_le_sum
      (f := fun P => iteratedWeakSobolevNorm (d := dimE) m 2
        (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s F α P) Ω'')
      (fun P _ => zero_le) (Finset.mem_univ a.2)
  obtain ⟨h_sum_mem, h_sum_le⟩ :=
    hKc hvF_cd hvF_compact hvF_K hΩ''_open hΩ''_target hvF_bd
  have h_eqOn : Set.EqOn
      (fun y => densityOnEuclid (I := I) g α y *
        WeakSolution.sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y)
      (fun y => ∑ a ∈ Finset.univ, cF a y * vF a y)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    intro y _
    change densityOnEuclid (I := I) g α y *
        WeakSolution.sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y =
      ∑ a : DirichletForm.CovChartMetricGramInv.CompIdx E r s × DirichletForm.CovChartMetricGramInv.CompIdx E r s, cF a y * vF a y
    have h_rhs : (∑ a : DirichletForm.CovChartMetricGramInv.CompIdx E r s × DirichletForm.CovChartMetricGramInv.CompIdx E r s, cF a y * vF a y) =
        ∑ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s, ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
          cF (Q, P) y * vF (Q, P) y :=
      Fintype.sum_prod_type _
    rw [h_rhs]
    simp only [hcF_def, hvF_def, WeakSolution.sourcePairingCoeff, DirichletForm.gramInvEntry,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ => Finset.sum_congr rfl fun P _ => ?_
    ring
  have h_ae : (fun y => densityOnEuclid (I := I) g α y *
      WeakSolution.sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y)
      =ᵐ[volume.restrict Ω''] (fun y => ∑ a ∈ Finset.univ, cF a y * vF a y) :=
    eqOn_open_imp_ae_restrict (E := E) hΩ''_open
      (h_eqOn.mono hΩ''_target)
  refine ⟨(MemWkp_congr_ae (d := dimE) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hΩ''_open h_ae).mpr h_sum_mem, ?_⟩
  rw [wkpNorm_congr_ae (d := dimE) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hΩ''_open h_ae]
  exact h_sum_le

omit [T2Space M] in
omit [NeZero dimE] in
private lemma exists_densityMul_covPrincipalRotationCoeff_wkpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) {K : Set EuclN}
    (hK : IsCompact K) (hK_target : K ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
    (m : ℕ) (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {T : SmoothCcTensor g r s},
      tsupport T.toFun ⊆ (chartAt H α).source →
      (∀ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
        tsupport (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) ⊆ K) →
      ∀ {Ω'' : Set EuclN}, IsOpen Ω'' →
      Ω'' ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α →
      MemWkp (d := dimE) m 2
          (fun y => densityOnEuclid (I := I) g α y *
            WeakSolution.covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y) Ω'' ∧
        iteratedWeakSobolevNorm (d := dimE) m 2
            (fun y => densityOnEuclid (I := I) g α y *
              WeakSolution.covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y) Ω'' ≤
          ENNReal.ofReal Kc *
            ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
              iteratedWeakSobolevNorm (d := dimE) (m + 1) 2
                (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) Ω'' := by
  classical
  set Idx := DirichletForm.CovChartMetricGramInv.CompIdx E r s × DirichletForm.CovChartMetricGramInv.CompIdx E r s × Fin dimE × Fin dimE
  set cT : Idx → EuclN → ℝ :=
    fun a y => densityOnEuclid (I := I) g α y *
      CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α a.1 a.2.1 y *
      DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α a.2.2.1 a.2.2.2 y *
      DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) a.2.2.2
        (DirichletForm.gramInvEntry (I := I) (M := M) g r s α a.2.1 P₀) y with hcT_def
  have hcT_cd : ∀ a ∈ (Finset.univ : Finset Idx),
      ContDiffOn ℝ ∞ (cT a) (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    intro a _
    refine (((densityOnEuclid_contDiffOn (I := I) g α).mul
      (CovDeriv.covChartMetricGram_contDiffOn (I := I) (M := M) g r s α a.1 a.2.1)).mul
      (DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid_contDiffOn (I := I) g α a.2.2.1 a.2.2.2)).mul ?_
    exact WeakSolution.euclidPartial_contDiffOn_target (I := I) (M := M) α a.2.2.2
      (DirichletForm.gramInvEntry_contDiffOn (I := I) (M := M) g r s α a.2.1 P₀)
  obtain ⟨Kc, hKc_nn, hKc⟩ :=
    exists_wkpNorm_chartCoeffSum_bddBy (I := I) (M := M) α hK hK_target m
      Finset.univ cT hcT_cd
  refine ⟨Kc, hKc_nn, ?_⟩
  intro T hT_support hT_K Ω'' hΩ''_open hΩ''_target
  set vT : Idx → EuclN → ℝ :=
    fun a => DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) a.2.2.1
      (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α a.1) with hvT_def
  have hT_comp_cd : ∀ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
      ContDiff ℝ ∞ (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) :=
    fun P => WeakSolution.tensorComponentEuclid_contDiff (I := I) (M := M) g r s T α P hT_support
  have hvT_cd : ∀ a ∈ (Finset.univ : Finset Idx), ContDiff ℝ ∞ (vT a) :=
    fun a _ => DifferentialGeometry.Geometry.Coordinates.euclidPartial_contDiff (E := E) (hT_comp_cd a.1) a.2.2.1
  have hvT_compact : ∀ a ∈ (Finset.univ : Finset Idx), HasCompactSupport (vT a) :=
    fun a _ => HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport _).trans ((euclidPartial_tsupport_subset (E := E) a.2.2.1).trans (hT_K a.1)))
  have hvT_K : ∀ a ∈ (Finset.univ : Finset Idx), tsupport (vT a) ⊆ K :=
    fun a _ => (euclidPartial_tsupport_subset (E := E) a.2.2.1).trans (hT_K a.1)
  have hvT_bd : ∀ a ∈ (Finset.univ : Finset Idx),
      iteratedWeakSobolevNorm (d := dimE) m 2 (vT a) Ω'' ≤
        ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s, iteratedWeakSobolevNorm (d := dimE) (m + 1) 2
          (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) Ω'' := by
    intro a _
    have h_mem_succ : MemWkp (d := dimE) (m + 1) 2
        (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α a.1) Ω'' :=
      memWkp_of_smooth_compactSupport_anyOpen (d := dimE) hΩ''_open
        (by simpa using hT_comp_cd a.1)
        (WeakSolution.tensorComponentEuclid_hasCompactSupport (I := I) (M := M)
          g r s T α a.1 hT_support) (by norm_num : (1 : ℝ≥0∞) ≤ 2) (m + 1)
    refine (wkpNorm_euclidPartial_le (E := E) hΩ''_open
      (hT_comp_cd a.1) h_mem_succ a.2.2.1).trans ?_
    exact Finset.single_le_sum
      (f := fun P => iteratedWeakSobolevNorm (d := dimE) (m + 1) 2
        (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) Ω'')
      (fun P _ => zero_le) (Finset.mem_univ a.1)
  obtain ⟨h_sum_mem, h_sum_le⟩ :=
    hKc hvT_cd hvT_compact hvT_K hΩ''_open hΩ''_target hvT_bd
  have h_eqOn : Set.EqOn
      (fun y => densityOnEuclid (I := I) g α y *
        WeakSolution.covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y)
      (fun y => ∑ a ∈ Finset.univ, cT a y * vT a y)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    intro y _
    change densityOnEuclid (I := I) g α y *
        WeakSolution.covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y =
      ∑ a : Idx, cT a y * vT a y
    have h_rhs : (∑ a : Idx, cT a y * vT a y) =
        ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s, ∑ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
          ∑ k : Fin dimE, ∑ l : Fin dimE,
            cT (P, Q, k, l) y * vT (P, Q, k, l) y :=
      (Fintype.sum_prod_type _).trans
        (Fintype.sum_congr _ _ fun _ => (Fintype.sum_prod_type _).trans
          (Fintype.sum_congr _ _ fun _ => Fintype.sum_prod_type _))
    rw [h_rhs]
    simp only [WeakSolution.covPrincipalRotationCoeff_def, hcT_def, hvT_def,
      WeakSolution.tensorComponentEuclid_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have h_ae : (fun y => densityOnEuclid (I := I) g α y *
      WeakSolution.covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y)
      =ᵐ[volume.restrict Ω''] (fun y => ∑ a ∈ Finset.univ, cT a y * vT a y) :=
    eqOn_open_imp_ae_restrict (E := E) hΩ''_open
      (h_eqOn.mono hΩ''_target)
  refine ⟨(MemWkp_congr_ae (d := dimE) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hΩ''_open h_ae).mpr h_sum_mem, ?_⟩
  rw [wkpNorm_congr_ae (d := dimE) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hΩ''_open h_ae]
  exact h_sum_le

omit [T2Space M] in
omit [NeZero dimE] in
private lemma exists_densityMul_covLowerOrderRotationValueCoeff_wkpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) {K : Set EuclN}
    (hK : IsCompact K) (hK_target : K ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
    (m : ℕ) (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {T : SmoothCcTensor g r s},
      tsupport T.toFun ⊆ (chartAt H α).source →
      (∀ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
        tsupport (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) ⊆ K) →
      ∀ {Ω'' : Set EuclN}, IsOpen Ω'' →
      Ω'' ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α →
      MemWkp (d := dimE) m 2
          (fun y => densityOnEuclid (I := I) g α y *
            WeakSolution.covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y)
          Ω'' ∧
        iteratedWeakSobolevNorm (d := dimE) m 2
            (fun y => densityOnEuclid (I := I) g α y *
              WeakSolution.covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y)
            Ω'' ≤
          ENNReal.ofReal Kc *
            ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
              iteratedWeakSobolevNorm (d := dimE) (m + 1) 2
                (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) Ω'' := by
  classical
  set IdxA := DirichletForm.CovChartMetricGramInv.CompIdx E r s × DirichletForm.CovChartMetricGramInv.CompIdx E r s × Fin dimE × Fin dimE
  set IdxBC := DirichletForm.CovChartMetricGramInv.CompIdx E r s × DirichletForm.CovChartMetricGramInv.CompIdx E r s × Fin dimE × Fin dimE × DirichletForm.CovChartMetricGramInv.CompIdx E r s
  set cA : IdxA → EuclN → ℝ :=
    fun a y => densityOnEuclid (I := I) g α y *
      CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α a.1 a.2.1 y *
      DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α a.2.2.1 a.2.2.2 y *
      WeakSolution.lowerOrderRotationCoeff (I := I) (M := M) g r s α P₀ a.2.2.2 a.2.1 y
      with hcA_def
  set cBC : IdxBC → EuclN → ℝ :=
    fun a y => densityOnEuclid (I := I) g α y *
      CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α a.1 a.2.1 y *
      DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α a.2.2.1 a.2.2.2.1 y *
      CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α a.2.2.1
        a.1.1 a.2.2.2.2.1 a.1.2 a.2.2.2.2.2 y *
      (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) a.2.2.2.1
          (DirichletForm.gramInvEntry (I := I) (M := M) g r s α a.2.1 P₀) y +
        WeakSolution.lowerOrderRotationCoeff (I := I) (M := M) g r s α P₀
          a.2.2.2.1 a.2.1 y) with hcBC_def
  have hcA_cd : ∀ a ∈ (Finset.univ : Finset IdxA),
      ContDiffOn ℝ ∞ (cA a) (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    intro a _
    exact (((densityOnEuclid_contDiffOn (I := I) g α).mul
      (CovDeriv.covChartMetricGram_contDiffOn (I := I) (M := M) g r s α a.1 a.2.1)).mul
      (DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid_contDiffOn (I := I) g α a.2.2.1 a.2.2.2)).mul
      (WeakSolution.lowerOrderRotationCoeff_contDiffOn (I := I) (M := M)
        g r s α P₀ a.2.2.2 a.2.1)
  have hcBC_cd : ∀ a ∈ (Finset.univ : Finset IdxBC),
      ContDiffOn ℝ ∞ (cBC a) (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    intro a _
    refine ((((densityOnEuclid_contDiffOn (I := I) g α).mul
      (CovDeriv.covChartMetricGram_contDiffOn (I := I) (M := M) g r s α a.1 a.2.1)).mul
      (DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid_contDiffOn (I := I) g α a.2.2.1 a.2.2.2.1)).mul
      (CovDeriv.covDerivLowerOrderCoeff_contDiffOn (I := I) (M := M) g r s α a.2.2.1
        a.1.1 a.2.2.2.2.1 a.1.2 a.2.2.2.2.2)).mul ?_
    exact (WeakSolution.euclidPartial_contDiffOn_target (I := I) (M := M) α a.2.2.2.1
      (DirichletForm.gramInvEntry_contDiffOn (I := I) (M := M) g r s α a.2.1 P₀)).add
      (WeakSolution.lowerOrderRotationCoeff_contDiffOn (I := I) (M := M)
        g r s α P₀ a.2.2.2.1 a.2.1)
  obtain ⟨KcA, hKcA_nn, hKcA⟩ :=
    exists_wkpNorm_chartCoeffSum_bddBy (I := I) (M := M) α hK hK_target m
      Finset.univ cA hcA_cd
  obtain ⟨KcBC, hKcBC_nn, hKcBC⟩ :=
    exists_wkpNorm_chartCoeffSum_bddBy (I := I) (M := M) α hK hK_target m
      Finset.univ cBC hcBC_cd
  refine ⟨KcA + KcBC, by positivity, ?_⟩
  intro T hT_support hT_K Ω'' hΩ''_open hΩ''_target
  have hT_comp_cd : ∀ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
      ContDiff ℝ ∞ (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) :=
    fun P => WeakSolution.tensorComponentEuclid_contDiff (I := I) (M := M) g r s T α P hT_support
  have hT_comp_succ : ∀ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s, MemWkp (d := dimE) (m + 1) 2
      (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) Ω'' :=
    fun P => memWkp_of_smooth_compactSupport_anyOpen (d := dimE) hΩ''_open
      (by simpa using hT_comp_cd P)
      (WeakSolution.tensorComponentEuclid_hasCompactSupport (I := I) (M := M)
        g r s T α P hT_support) (by norm_num : (1 : ℝ≥0∞) ≤ 2) (m + 1)
  set vA : IdxA → EuclN → ℝ :=
    fun a => DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) a.2.2.1
      (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α a.1) with hvA_def
  have hvA_cd : ∀ a ∈ (Finset.univ : Finset IdxA), ContDiff ℝ ∞ (vA a) :=
    fun a _ => DifferentialGeometry.Geometry.Coordinates.euclidPartial_contDiff (E := E) (hT_comp_cd a.1) a.2.2.1
  have hvA_compact : ∀ a ∈ (Finset.univ : Finset IdxA), HasCompactSupport (vA a) :=
    fun a _ => HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport _).trans ((euclidPartial_tsupport_subset (E := E) a.2.2.1).trans (hT_K a.1)))
  have hvA_K : ∀ a ∈ (Finset.univ : Finset IdxA), tsupport (vA a) ⊆ K :=
    fun a _ => (euclidPartial_tsupport_subset (E := E) a.2.2.1).trans (hT_K a.1)
  have hvA_bd : ∀ a ∈ (Finset.univ : Finset IdxA),
      iteratedWeakSobolevNorm (d := dimE) m 2 (vA a) Ω'' ≤
        ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s, iteratedWeakSobolevNorm (d := dimE) (m + 1) 2
          (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) Ω'' := by
    intro a _
    refine (wkpNorm_euclidPartial_le (E := E) hΩ''_open
      (hT_comp_cd a.1) (hT_comp_succ a.1) a.2.2.1).trans ?_
    exact Finset.single_le_sum
      (f := fun P => iteratedWeakSobolevNorm (d := dimE) (m + 1) 2
        (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) Ω'')
      (fun P _ => zero_le) (Finset.mem_univ a.1)
  set vBC : IdxBC → EuclN → ℝ :=
    fun a => WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α a.2.2.2.2
      with hvBC_def
  have hvBC_cd : ∀ a ∈ (Finset.univ : Finset IdxBC), ContDiff ℝ ∞ (vBC a) :=
    fun a _ => hT_comp_cd a.2.2.2.2
  have hvBC_compact : ∀ a ∈ (Finset.univ : Finset IdxBC),
      HasCompactSupport (vBC a) := fun a _ =>
    WeakSolution.tensorComponentEuclid_hasCompactSupport (I := I) (M := M)
      g r s T α a.2.2.2.2 hT_support
  have hvBC_K : ∀ a ∈ (Finset.univ : Finset IdxBC),
      tsupport (vBC a) ⊆ K := fun a _ => hT_K a.2.2.2.2
  have hvBC_bd : ∀ a ∈ (Finset.univ : Finset IdxBC),
      iteratedWeakSobolevNorm (d := dimE) m 2 (vBC a) Ω'' ≤
        ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s, iteratedWeakSobolevNorm (d := dimE) (m + 1) 2
          (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) Ω'' := by
    intro a _
    refine (wkpNorm_mono_order (d := dimE) (Nat.le_succ m) (vBC a) Ω'').trans ?_
    exact Finset.single_le_sum
      (f := fun P => iteratedWeakSobolevNorm (d := dimE) (m + 1) 2
        (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) Ω'')
      (fun P _ => zero_le) (Finset.mem_univ a.2.2.2.2)
  obtain ⟨hA_mem, hA_le⟩ :=
    hKcA hvA_cd hvA_compact hvA_K hΩ''_open hΩ''_target hvA_bd
  obtain ⟨hBC_mem, hBC_le⟩ :=
    hKcBC hvBC_cd hvBC_compact hvBC_K hΩ''_open hΩ''_target hvBC_bd
  have h_eqOn : Set.EqOn
      (fun y => densityOnEuclid (I := I) g α y *
        WeakSolution.covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y)
      (fun y => (∑ a : IdxA, cA a y * vA a y) +
        ∑ a : IdxBC, cBC a y * vBC a y)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    intro y hy
    change densityOnEuclid (I := I) g α y *
        WeakSolution.covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y =
      (∑ a : IdxA, cA a y * vA a y) + ∑ a : IdxBC, cBC a y * vBC a y
    have hA_rhs : (∑ a : IdxA, cA a y * vA a y) =
        ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s, ∑ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
          ∑ k : Fin dimE, ∑ l : Fin dimE,
            cA (P, Q, k, l) y * vA (P, Q, k, l) y :=
      (Fintype.sum_prod_type _).trans
        (Fintype.sum_congr _ _ fun _ => (Fintype.sum_prod_type _).trans
          (Fintype.sum_congr _ _ fun _ => Fintype.sum_prod_type _))
    have hBC_rhs : (∑ a : IdxBC, cBC a y * vBC a y) =
        ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s, ∑ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
          ∑ k : Fin dimE, ∑ l : Fin dimE, ∑ p : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
            cBC (P, Q, k, l, p) y * vBC (P, Q, k, l, p) y :=
      (Fintype.sum_prod_type _).trans
        (Fintype.sum_congr _ _ fun _ => (Fintype.sum_prod_type _).trans
          (Fintype.sum_congr _ _ fun _ => (Fintype.sum_prod_type _).trans
            (Fintype.sum_congr _ _ fun _ => Fintype.sum_prod_type _)))
    rw [hA_rhs, hBC_rhs, WeakSolution.covLowerOrderRotationValueCoeff_def]
    simp only [hcA_def, hcBC_def, hvA_def, hvBC_def,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [covDerivLowerOrderTerm_eq_sum_componentEuclid (I := I) (M := M)
      g r s T α k P.1 P.2 hy,
      ← WeakSolution.tensorComponentEuclid_def (I := I) (M := M) g r s T α P]
    rw [show densityOnEuclid (I := I) g α y *
        (CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
          (DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
            (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) y *
              WeakSolution.lowerOrderRotationCoeff (I := I) (M := M) g r s α P₀ l Q y +
            (∑ p : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
              CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α k P.1 p.1
                P.2 p.2 y *
                WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α p y) *
              DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                (DirichletForm.gramInvEntry (I := I) (M := M) g r s α Q P₀) y +
            (∑ p : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
              CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α k P.1 p.1
                P.2 p.2 y *
                WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α p y) *
              WeakSolution.lowerOrderRotationCoeff (I := I) (M := M)
                g r s α P₀ l Q y))) =
        densityOnEuclid (I := I) g α y *
            CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
            DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
            WeakSolution.lowerOrderRotationCoeff (I := I) (M := M) g r s α P₀ l Q y *
            DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
              (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) y +
          densityOnEuclid (I := I) g α y *
            CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
            DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
            ((∑ p : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
              CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α k P.1 p.1
                P.2 p.2 y *
                WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α p y) *
              (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                  (DirichletForm.gramInvEntry (I := I) (M := M) g r s α Q P₀) y +
                WeakSolution.lowerOrderRotationCoeff (I := I) (M := M)
                  g r s α P₀ l Q y)) from by ring]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun p _ => by ring)
  have h_ae : (fun y => densityOnEuclid (I := I) g α y *
      WeakSolution.covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y)
      =ᵐ[volume.restrict Ω''] (fun y => (∑ a : IdxA, cA a y * vA a y) +
        ∑ a : IdxBC, cBC a y * vBC a y) :=
    eqOn_open_imp_ae_restrict (E := E) hΩ''_open (h_eqOn.mono hΩ''_target)
  have h_sum_mem : MemWkp (d := dimE) m 2
      (fun y => (∑ a : IdxA, cA a y * vA a y) +
        ∑ a : IdxBC, cBC a y * vBC a y) Ω'' :=
    MemWkp.add (d := dimE) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ''_open
      hA_mem hBC_mem
  refine ⟨(MemWkp_congr_ae (d := dimE) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hΩ''_open h_ae).mpr h_sum_mem, ?_⟩
  rw [wkpNorm_congr_ae (d := dimE) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hΩ''_open h_ae]
  refine (wkpNorm_add_le (d := dimE) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hΩ''_open hA_mem hBC_mem).trans ?_
  rw [ENNReal.ofReal_add hKcA_nn hKcBC_nn, add_mul]
  exact add_le_add hA_le hBC_le

private noncomputable def weightedGradChartCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    (l : Fin dimE)
    (a : DirichletForm.CovChartMetricGramInv.CompIdx E r s × DirichletForm.CovChartMetricGramInv.CompIdx E r s × Fin dimE × DirichletForm.CovChartMetricGramInv.CompIdx E r s) :
    EuclN → ℝ :=
  fun y => densityOnEuclid (I := I) g α y *
    CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α a.1 a.2.1 y *
    DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α a.2.2.1 l y *
    CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α a.2.2.1
      a.1.1 a.2.2.2.1 a.1.2 a.2.2.2.2 y *
    DirichletForm.CovChartMetricGramInv.covChartMetricGramInv (I := I) (M := M) g r s α y a.2.1 P₀

omit [T2Space M] [CompactSpace M] in
omit [NeZero dimE] in
private lemma weightedGradChartCoeff_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    (l : Fin dimE)
    (a : DirichletForm.CovChartMetricGramInv.CompIdx E r s × DirichletForm.CovChartMetricGramInv.CompIdx E r s × Fin dimE × DirichletForm.CovChartMetricGramInv.CompIdx E r s) :
    ContDiffOn ℝ ∞ (weightedGradChartCoeff (I := I) (M := M) g r s α P₀ l a)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  unfold weightedGradChartCoeff
  exact ((((densityOnEuclid_contDiffOn (I := I) g α).mul
    (CovDeriv.covChartMetricGram_contDiffOn (I := I) (M := M) g r s α a.1 a.2.1)).mul
    (DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid_contDiffOn (I := I) g α a.2.2.1 l)).mul
    (CovDeriv.covDerivLowerOrderCoeff_contDiffOn (I := I) (M := M) g r s α a.2.2.1
      a.1.1 a.2.2.2.1 a.1.2 a.2.2.2.2)).mul
    (DirichletForm.covChartMetricGramInv_entry_contDiffOn (I := I) (M := M)
      g r s α a.2.1 P₀)

omit [NeZero dimE] [I.Boundaryless] [T2Space M] [CompactSpace M] in
private lemma weightedGradCoeff_eq_chartCoeffSum
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M) (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    (l : Fin dimE) {y : EuclN}
    (hy : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    WeakSolution.weightedGradCoeff (I := I) (M := M) g r s T α P₀ l y =
      ∑ a : DirichletForm.CovChartMetricGramInv.CompIdx E r s × DirichletForm.CovChartMetricGramInv.CompIdx E r s × Fin dimE × DirichletForm.CovChartMetricGramInv.CompIdx E r s,
        weightedGradChartCoeff (I := I) (M := M) g r s α P₀ l a y *
          WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α a.2.2.2 y := by
  classical
  have h_rhs : (∑ a : DirichletForm.CovChartMetricGramInv.CompIdx E r s × DirichletForm.CovChartMetricGramInv.CompIdx E r s × Fin dimE × DirichletForm.CovChartMetricGramInv.CompIdx E r s,
      weightedGradChartCoeff (I := I) (M := M) g r s α P₀ l a y *
        WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α a.2.2.2 y) =
      ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s, ∑ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s, ∑ k : Fin dimE,
        ∑ p : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
          weightedGradChartCoeff (I := I) (M := M) g r s α P₀ l (P, Q, k, p) y *
            WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α p y :=
    (Fintype.sum_prod_type _).trans
      (Fintype.sum_congr _ _ fun _ => (Fintype.sum_prod_type _).trans
        (Fintype.sum_congr _ _ fun _ => Fintype.sum_prod_type _))
  rw [show WeakSolution.weightedGradCoeff (I := I) (M := M) g r s T α P₀ l y =
      densityOnEuclid (I := I) g α y *
        WeakSolution.covLowerOrderRotationGradCoeff (I := I) (M := M) g r s T α P₀ l y
    from rfl, WeakSolution.covLowerOrderRotationGradCoeff_def, h_rhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [covDerivLowerOrderTerm_eq_sum_componentEuclid (I := I) (M := M)
    g r s T α k P.1 P.2 hy, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold weightedGradChartCoeff
  ring

omit [T2Space M] in
omit [NeZero dimE] in
private lemma exists_gradientGroup_wkpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) {K : Set EuclN}
    (hK : IsCompact K) (hK_target : K ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
    (m : ℕ) (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {T : SmoothCcTensor g r s},
      tsupport T.toFun ⊆ (chartAt H α).source →
      (∀ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
        tsupport (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) ⊆ K) →
      ∀ {Ω'' : Set EuclN}, IsOpen Ω'' →
      Ω'' ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α →
      MemWkp (d := dimE) m 2
          (fun y => ∑ l : Fin dimE, DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
            (WeakSolution.weightedGradCoeff (I := I) (M := M) g r s T α P₀ l) y) Ω'' ∧
        iteratedWeakSobolevNorm (d := dimE) m 2
            (fun y => ∑ l : Fin dimE, DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
              (WeakSolution.weightedGradCoeff (I := I) (M := M) g r s T α P₀ l) y) Ω'' ≤
          ENNReal.ofReal Kc *
            ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
              iteratedWeakSobolevNorm (d := dimE) (m + 1) 2
                (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) Ω'' := by
  classical
  have hper : ∀ l : Fin dimE, ∃ Kl : ℝ, 0 ≤ Kl ∧ ∀ {v : (DirichletForm.CovChartMetricGramInv.CompIdx E r s ×
      DirichletForm.CovChartMetricGramInv.CompIdx E r s × Fin dimE × DirichletForm.CovChartMetricGramInv.CompIdx E r s) → EuclN → ℝ},
      (∀ a ∈ (Finset.univ : Finset _), ContDiff ℝ ∞ (v a)) →
      (∀ a ∈ (Finset.univ : Finset _), HasCompactSupport (v a)) →
      (∀ a ∈ (Finset.univ : Finset _), tsupport (v a) ⊆ K) →
      ∀ {Ω'' : Set EuclN}, IsOpen Ω'' →
      Ω'' ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α → ∀ {G : ℝ≥0∞},
      (∀ a ∈ (Finset.univ : Finset _),
        iteratedWeakSobolevNorm (d := dimE) (m + 1) 2 (v a) Ω'' ≤ G) →
      MemWkp (d := dimE) (m + 1) 2
        (fun y => ∑ a ∈ Finset.univ,
          weightedGradChartCoeff (I := I) (M := M) g r s α P₀ l a y *
            v a y) Ω'' ∧
        iteratedWeakSobolevNorm (d := dimE) (m + 1) 2
          (fun y => ∑ a ∈ Finset.univ,
            weightedGradChartCoeff (I := I) (M := M) g r s α P₀ l a y *
              v a y) Ω'' ≤ ENNReal.ofReal Kl * G :=
    fun l => exists_wkpNorm_chartCoeffSum_bddBy (I := I) (M := M)
      α hK hK_target (m + 1) Finset.univ
      (weightedGradChartCoeff (I := I) (M := M) g r s α P₀ l)
      (fun a _ => weightedGradChartCoeff_contDiffOn (I := I) (M := M)
        g r s α P₀ l a)
  choose Kl hKl_nn hKl using hper
  refine ⟨∑ l : Fin dimE, Kl l, Finset.sum_nonneg (fun l _ => hKl_nn l), ?_⟩
  intro T hT_support hT_K Ω'' hΩ''_open hΩ''_target
  have hT_comp_cd : ∀ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
      ContDiff ℝ ∞ (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) :=
    fun P => WeakSolution.tensorComponentEuclid_contDiff (I := I) (M := M) g r s T α P hT_support
  have hT_comp_compact : ∀ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
      HasCompactSupport (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) :=
    fun P => WeakSolution.tensorComponentEuclid_hasCompactSupport (I := I) (M := M)
      g r s T α P hT_support
  set Wext : Fin dimE → EuclN → ℝ :=
    fun l y => ∑ a : DirichletForm.CovChartMetricGramInv.CompIdx E r s × DirichletForm.CovChartMetricGramInv.CompIdx E r s × Fin dimE × DirichletForm.CovChartMetricGramInv.CompIdx E r s,
      weightedGradChartCoeff (I := I) (M := M) g r s α P₀ l a y *
        WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α a.2.2.2 y
    with hWext_def
  have h_comp_cd : ∀ (l : Fin dimE) (a : DirichletForm.CovChartMetricGramInv.CompIdx E r s × DirichletForm.CovChartMetricGramInv.CompIdx E r s ×
      Fin dimE × DirichletForm.CovChartMetricGramInv.CompIdx E r s) (_ : a ∈ (Finset.univ : Finset _)),
      ContDiff ℝ ∞ (fun y => WeakSolution.tensorComponentEuclid (I := I) (M := M)
        g r s T α a.2.2.2 y) := fun l a _ => hT_comp_cd a.2.2.2
  have h_comp_compact : ∀ (l : Fin dimE) (a : DirichletForm.CovChartMetricGramInv.CompIdx E r s × DirichletForm.CovChartMetricGramInv.CompIdx E r s ×
      Fin dimE × DirichletForm.CovChartMetricGramInv.CompIdx E r s) (_ : a ∈ (Finset.univ : Finset _)),
      HasCompactSupport (fun y => WeakSolution.tensorComponentEuclid (I := I) (M := M)
        g r s T α a.2.2.2 y) := fun l a _ => hT_comp_compact a.2.2.2
  have h_comp_K : ∀ (l : Fin dimE) (a : DirichletForm.CovChartMetricGramInv.CompIdx E r s × DirichletForm.CovChartMetricGramInv.CompIdx E r s ×
      Fin dimE × DirichletForm.CovChartMetricGramInv.CompIdx E r s) (_ : a ∈ (Finset.univ : Finset _)),
      tsupport (fun y => WeakSolution.tensorComponentEuclid (I := I) (M := M)
        g r s T α a.2.2.2 y) ⊆ K := fun l a _ => hT_K a.2.2.2
  have hWext_cd : ∀ l : Fin dimE, ContDiff ℝ ∞ (Wext l) := by
    intro l
    rw [hWext_def]
    exact chartCoeffSum_contDiff (I := I) (M := M) α hK hK_target Finset.univ
      (weightedGradChartCoeff (I := I) (M := M) g r s α P₀ l) _
      (fun a _ => weightedGradChartCoeff_contDiffOn (I := I) (M := M)
        g r s α P₀ l a)
      (h_comp_cd l) (h_comp_K l)
  have hWext_compact : ∀ l : Fin dimE, HasCompactSupport (Wext l) := by
    intro l
    rw [hWext_def]
    exact chartCoeffSum_hasCompactSupport hK Finset.univ
      (weightedGradChartCoeff (I := I) (M := M) g r s α P₀ l) _ (h_comp_K l)
  have hWext_mem : ∀ l : Fin dimE,
      MemWkp (d := dimE) (m + 1) 2 (Wext l) Ω'' := fun l =>
    memWkp_of_smooth_compactSupport_anyOpen (d := dimE) hΩ''_open
      (by simpa using hWext_cd l) (hWext_compact l)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (m + 1)
  have h_comp_bd : ∀ (l : Fin dimE) (a : DirichletForm.CovChartMetricGramInv.CompIdx E r s × DirichletForm.CovChartMetricGramInv.CompIdx E r s ×
      Fin dimE × DirichletForm.CovChartMetricGramInv.CompIdx E r s) (_ : a ∈ (Finset.univ : Finset _)),
      iteratedWeakSobolevNorm (d := dimE) (m + 1) 2
        (fun y => WeakSolution.tensorComponentEuclid (I := I) (M := M)
          g r s T α a.2.2.2 y) Ω'' ≤
        ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s, iteratedWeakSobolevNorm (d := dimE) (m + 1) 2
          (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) Ω'' :=
    fun l a _ => Finset.single_le_sum
      (f := fun P => iteratedWeakSobolevNorm (d := dimE) (m + 1) 2
        (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) Ω'')
      (fun P _ => zero_le) (Finset.mem_univ a.2.2.2)
  have hWext_bd : ∀ l : Fin dimE,
      iteratedWeakSobolevNorm (d := dimE) (m + 1) 2 (Wext l) Ω'' ≤
        ENNReal.ofReal (Kl l) *
          ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s, iteratedWeakSobolevNorm (d := dimE) (m + 1) 2
            (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) Ω'' :=
    fun l => (hKl l (h_comp_cd l) (h_comp_compact l) (h_comp_K l)
      hΩ''_open hΩ''_target (h_comp_bd l)).2
  have h_partial_eqOn : ∀ l : Fin dimE, Set.EqOn
      (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
        (WeakSolution.weightedGradCoeff (I := I) (M := M) g r s T α P₀ l))
      (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l (Wext l)) Ω'' := by
    intro l y hy
    refine euclidPartial_congr_of_eqOn_open (E := E) hΩ''_open ?_ l hy
    intro z hz
    exact (weightedGradCoeff_eq_chartCoeffSum (I := I) (M := M)
      g r s T α P₀ l (hΩ''_target hz)).trans (by rw [hWext_def])
  have h_eqOn : Set.EqOn
      (fun y => ∑ l : Fin dimE, DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
        (WeakSolution.weightedGradCoeff (I := I) (M := M) g r s T α P₀ l) y)
      (fun y => ∑ l : Fin dimE, DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l (Wext l) y) Ω'' := by
    intro y hy
    exact Finset.sum_congr rfl fun l _ => h_partial_eqOn l hy
  have h_ae : (fun y => ∑ l : Fin dimE, DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
        (WeakSolution.weightedGradCoeff (I := I) (M := M) g r s T α P₀ l) y)
      =ᵐ[volume.restrict Ω'']
      (fun y => ∑ l : Fin dimE, DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l (Wext l) y) :=
    eqOn_open_imp_ae_restrict (E := E) hΩ''_open h_eqOn
  have h_partial_mem : ∀ l : Fin dimE,
      MemWkp (d := dimE) m 2 (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l (Wext l)) Ω'' :=
    fun l => memWkp_euclidPartial (E := E) hΩ''_open (hWext_cd l)
      (hWext_mem l) l
  have h_partial_le : ∀ l ∈ (Finset.univ : Finset (Fin dimE)),
      iteratedWeakSobolevNorm (d := dimE) m 2 (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l (Wext l)) Ω'' ≤
        ENNReal.ofReal (Kl l) *
          ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s, iteratedWeakSobolevNorm (d := dimE) (m + 1) 2
            (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) Ω'' :=
    fun l _ => (wkpNorm_euclidPartial_le (E := E) hΩ''_open (hWext_cd l)
      (hWext_mem l) l).trans (hWext_bd l)
  have h_sum_mem : MemWkp (d := dimE) m 2
      (fun y => ∑ l : Fin dimE, DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l (Wext l) y) Ω'' :=
    memWkp_finset_sum (d := dimE) hΩ''_open Finset.univ _
      (fun l _ => h_partial_mem l)
  refine ⟨(MemWkp_congr_ae (d := dimE) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hΩ''_open h_ae).mpr h_sum_mem, ?_⟩
  rw [wkpNorm_congr_ae (d := dimE) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hΩ''_open h_ae]
  refine (wkpNorm_finset_sum_le (d := dimE) hΩ''_open Finset.univ _
    (fun l _ => h_partial_mem l) Kl (fun l _ => hKl_nn l)
    (∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s, iteratedWeakSobolevNorm (d := dimE) (m + 1) 2
      (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) Ω'')
    h_partial_le).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun l _ => hKl_nn l)]

omit [T2Space M] in
omit [NeZero dimE] in
theorem tensorComponentWeakRHS_wkpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) {K : Set EuclN}
    (hK : IsCompact K) (hK_target : K ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
    (m : ℕ) (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ (T F : SmoothCcTensor g r s),
      tsupport T.toFun ⊆ (chartAt H α).source →
      tsupport F.toFun ⊆ (chartAt H α).source →
      (∀ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
        tsupport (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) ⊆ K) →
      (∀ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
        tsupport (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s F α Q) ⊆ K) →
      ∀ {Ω'' : Set EuclN}, IsOpen Ω'' →
      Ω'' ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α →
      iteratedWeakSobolevNorm (d := dimE) m 2
          (WeakSolution.tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀)
          Ω'' ≤
        ENNReal.ofReal Kc *
          ((∑ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
              iteratedWeakSobolevNorm (d := dimE) m 2
                (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s F α Q) Ω'') +
            ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
              iteratedWeakSobolevNorm (d := dimE) (m + 1) 2
                (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) Ω'') := by
  classical
  obtain ⟨Kc1, hKc1_nn, hKc1⟩ :=
    exists_densityMul_sourcePairingCoeff_wkpNorm_le (I := I) (M := M)
      g r s α hK hK_target m P₀
  obtain ⟨Kc2, hKc2_nn, hKc2⟩ :=
    exists_densityMul_covPrincipalRotationCoeff_wkpNorm_le (I := I) (M := M)
      g r s α hK hK_target m P₀
  obtain ⟨Kc3, hKc3_nn, hKc3⟩ :=
    exists_densityMul_covLowerOrderRotationValueCoeff_wkpNorm_le (I := I)
      (M := M) g r s α hK hK_target m P₀
  obtain ⟨Kc4, hKc4_nn, hKc4⟩ :=
    exists_gradientGroup_wkpNorm_le (I := I) (M := M)
      g r s α hK hK_target m P₀
  refine ⟨Kc1 + Kc2 + Kc3 + Kc4, by positivity, ?_⟩
  intro T F hT_support hF_support hT_K hF_K Ω'' hΩ''_open hΩ''_target
  set G1 : EuclN → ℝ := fun y => densityOnEuclid (I := I) g α y *
    WeakSolution.sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y with hG1_def
  set G2 : EuclN → ℝ := fun y => densityOnEuclid (I := I) g α y *
    WeakSolution.covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y with hG2_def
  set G3 : EuclN → ℝ := fun y => densityOnEuclid (I := I) g α y *
    WeakSolution.covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y
    with hG3_def
  set G4 : EuclN → ℝ := fun y => ∑ l : Fin dimE, DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
    (WeakSolution.weightedGradCoeff (I := I) (M := M) g r s T α P₀ l) y with hG4_def
  obtain ⟨hG1_mem, hG1_le⟩ := hKc1 hF_support hF_K hΩ''_open hΩ''_target
  obtain ⟨hG2_mem, hG2_le⟩ := hKc2 hT_support hT_K hΩ''_open hΩ''_target
  obtain ⟨hG3_mem, hG3_le⟩ := hKc3 hT_support hT_K hΩ''_open hΩ''_target
  obtain ⟨hG4_mem, hG4_le⟩ := hKc4 hT_support hT_K hΩ''_open hΩ''_target
  have h_eqOn : Set.EqOn
      (WeakSolution.tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀)
      (fun y => G1 y + (-G2 y) + (-G3 y) + G4 y)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    intro y hy
    rw [WeakSolution.tensorComponentWeakRHS_apply_of_mem (I := I) (M := M)
      g r s T F α P₀ hy]
    simp only [hG1_def, hG2_def, hG3_def, hG4_def]
    ring
  have h_ae : WeakSolution.tensorComponentWeakRHS (I := I) (M := M)
        g r s T F α P₀
      =ᵐ[volume.restrict Ω'']
      (fun y => G1 y + (-G2 y) + (-G3 y) + G4 y) :=
    eqOn_open_imp_ae_restrict (E := E) hΩ''_open (h_eqOn.mono hΩ''_target)
  have hnG2_mem : MemWkp (d := dimE) m 2 (fun y => -G2 y) Ω'' :=
    MemWkp.neg (d := dimE) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ''_open hG2_mem
  have hnG3_mem : MemWkp (d := dimE) m 2 (fun y => -G3 y) Ω'' :=
    MemWkp.neg (d := dimE) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ''_open hG3_mem
  have h12_mem : MemWkp (d := dimE) m 2
      (fun y => G1 y + (-G2 y)) Ω'' :=
    MemWkp.add (d := dimE) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ''_open
      hG1_mem hnG2_mem
  have h123_mem : MemWkp (d := dimE) m 2
      (fun y => G1 y + (-G2 y) + (-G3 y)) Ω'' :=
    MemWkp.add (d := dimE) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ''_open
      h12_mem hnG3_mem
  have h_enorm_negOne : ‖(-1 : ℝ)‖ₑ = 1 := by
    rw [show (-1 : ℝ) = -(1 : ℝ) from rfl, eNorm_neg, eNorm_one]
  have hnG2_norm : iteratedWeakSobolevNorm (d := dimE) m 2 (fun y => -G2 y) Ω'' =
      iteratedWeakSobolevNorm (d := dimE) m 2 G2 Ω'' := by
    rw [show (fun y => -G2 y) = (fun y => (-1 : ℝ) * G2 y) by funext y; ring,
      wkpNorm_const_smul (d := dimE) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        hΩ''_open hG2_mem (-1), h_enorm_negOne, one_mul]
  have hnG3_norm : iteratedWeakSobolevNorm (d := dimE) m 2 (fun y => -G3 y) Ω'' =
      iteratedWeakSobolevNorm (d := dimE) m 2 G3 Ω'' := by
    rw [show (fun y => -G3 y) = (fun y => (-1 : ℝ) * G3 y) by funext y; ring,
      wkpNorm_const_smul (d := dimE) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        hΩ''_open hG3_mem (-1), h_enorm_negOne, one_mul]
  rw [wkpNorm_congr_ae (d := dimE) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hΩ''_open h_ae]
  have h_tri :
      iteratedWeakSobolevNorm (d := dimE) m 2
          (fun y => G1 y + (-G2 y) + (-G3 y) + G4 y) Ω'' ≤
        iteratedWeakSobolevNorm (d := dimE) m 2 G1 Ω'' + iteratedWeakSobolevNorm (d := dimE) m 2 G2
          Ω'' +
          iteratedWeakSobolevNorm (d := dimE) m 2 G3 Ω'' + iteratedWeakSobolevNorm (d := dimE) m 2
            G4 Ω'' := by
    refine (wkpNorm_add_le (d := dimE) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      hΩ''_open h123_mem hG4_mem).trans ?_
    refine add_le_add ?_ le_rfl
    refine (wkpNorm_add_le (d := dimE) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      hΩ''_open h12_mem hnG3_mem).trans ?_
    rw [hnG3_norm]
    refine add_le_add ?_ le_rfl
    refine (wkpNorm_add_le (d := dimE) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      hΩ''_open hG1_mem hnG2_mem).trans ?_
    rw [hnG2_norm]
  refine h_tri.trans ?_
  set SF : ℝ≥0∞ := ∑ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s, iteratedWeakSobolevNorm (d := dimE) m 2
    (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s F α Q) Ω'' with hSF_def
  set ST : ℝ≥0∞ := ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s, iteratedWeakSobolevNorm (d := dimE) (m + 1) 2
    (WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s T α P) Ω'' with hST_def
  have hsum : Kc1 + Kc2 + Kc3 + Kc4 ≥ 0 := by positivity
  have hG1_final : iteratedWeakSobolevNorm (d := dimE) m 2 G1 Ω'' ≤
      ENNReal.ofReal (Kc1 + Kc2 + Kc3 + Kc4) * SF := by
    refine hG1_le.trans (mul_le_mul_of_nonneg_right ?_ (zero_le))
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hG234_final :
      iteratedWeakSobolevNorm (d := dimE) m 2 G2 Ω'' + iteratedWeakSobolevNorm (d := dimE) m 2 G3
        Ω'' +
        iteratedWeakSobolevNorm (d := dimE) m 2 G4 Ω'' ≤
        ENNReal.ofReal (Kc1 + Kc2 + Kc3 + Kc4) * ST := by
    refine (add_le_add (add_le_add hG2_le hG3_le) hG4_le).trans ?_
    rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add hKc2_nn hKc3_nn,
      ← ENNReal.ofReal_add (by positivity) hKc4_nn]
    exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (by linarith)) (zero_le)
  calc iteratedWeakSobolevNorm (d := dimE) m 2 G1 Ω'' + iteratedWeakSobolevNorm (d := dimE) m 2 G2
         Ω'' +
        iteratedWeakSobolevNorm (d := dimE) m 2 G3 Ω'' + iteratedWeakSobolevNorm (d := dimE) m 2 G4
          Ω''
      = iteratedWeakSobolevNorm (d := dimE) m 2 G1 Ω'' +
          (iteratedWeakSobolevNorm (d := dimE) m 2 G2 Ω'' + iteratedWeakSobolevNorm (d := dimE) m 2
            G3 Ω'' +
            iteratedWeakSobolevNorm (d := dimE) m 2 G4 Ω'') := by ring
    _ ≤ ENNReal.ofReal (Kc1 + Kc2 + Kc3 + Kc4) * SF +
          ENNReal.ofReal (Kc1 + Kc2 + Kc3 + Kc4) * ST :=
        add_le_add hG1_final hG234_final
    _ = ENNReal.ofReal (Kc1 + Kc2 + Kc3 + Kc4) * (SF + ST) := by
        rw [mul_add]

end Headline




end DifferentialGeometry.Analysis.Elliptic.TensorRegularity.Bootstrap

end

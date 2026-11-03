module

public import DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.Differentiated.BilinearH1Compl
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.SmoothCoefWeakPartialIBP
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.VariationalIdentity.TensorChartBilinearData

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl
open DifferentialGeometry.Analysis.Sobolev.Chart
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma contDiff_fderiv_apply_single
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (l : Fin (Module.finrank ℝ E)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclN =>
      (fderiv ℝ ψ y) (EuclideanSpace.single l 1)) := by
  have h_fderiv : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclN => fderiv ℝ ψ y) :=
    (contDiff_infty_iff_fderiv.1 hψ).2
  have h_eval : ContDiff ℝ (⊤ : ℕ∞)
      (fun (L : EuclN →L[ℝ] ℝ) => L (EuclideanSpace.single l 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ))).contDiff
  exact h_eval.comp h_fderiv

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma hasCompactSupport_fderiv_apply_single
    {ψ : EuclN → ℝ} (hψ_cs : HasCompactSupport ψ)
    (l : Fin (Module.finrank ℝ E)) :
    HasCompactSupport (fun y : EuclN =>
      (fderiv ℝ ψ y) (EuclideanSpace.single l 1)) :=
  hψ_cs.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single l 1)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma tsupport_fderiv_apply_single_subset
    (ψ : EuclN → ℝ) (l : Fin (Module.finrank ℝ E)) :
    tsupport (fun y : EuclN => (fderiv ℝ ψ y) (EuclideanSpace.single l 1)) ⊆
      tsupport ψ :=
  tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single l 1)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma fderiv_apply_single_swap
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (y : EuclN)
    (j l : Fin (Module.finrank ℝ E)) :
    (fderiv ℝ
      (fun z : EuclN => (fderiv ℝ ψ z) (EuclideanSpace.single l 1)) y)
        (EuclideanSpace.single j 1) =
    (fderiv ℝ
      (fun z : EuclN => (fderiv ℝ ψ z) (EuclideanSpace.single j 1)) y)
        (EuclideanSpace.single l 1) := by
  classical
  have h_diff_fderiv : Differentiable ℝ (fderiv ℝ ψ) :=
    ((contDiff_infty_iff_fderiv.1 hψ).2).differentiable (by simp)
  have h_flip_eq : ∀ k : Fin (Module.finrank ℝ E),
      fderiv ℝ
        (fun z : EuclN => (fderiv ℝ ψ z) (EuclideanSpace.single k 1)) y =
        (fderiv ℝ (fderiv ℝ ψ) y).flip (EuclideanSpace.single k 1) := by
    intro k
    have h_const_diff :
        DifferentiableAt ℝ
          (fun _ : EuclN => (EuclideanSpace.single k (1 : ℝ))) y :=
      differentiableAt_const _
    have h_step :=
      fderiv_clm_apply (𝕜 := ℝ)
        (c := fderiv ℝ ψ) (u := fun _ : EuclN => EuclideanSpace.single k (1 : ℝ))
        (x := y) (h_diff_fderiv y) h_const_diff
    have h_const_fderiv :
        fderiv ℝ (fun _ : EuclN => EuclideanSpace.single k (1 : ℝ)) y = 0 :=
      fderiv_const_apply (EuclideanSpace.single k (1 : ℝ))
    rw [h_step, h_const_fderiv]; simp
  rw [h_flip_eq l, h_flip_eq j]
  have h_symm : IsSymmSndFDerivAt ℝ ψ y := by
    have h_ge : minSmoothness ℝ 2 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
      rw [minSmoothness_of_isRCLikeNormedField]; decide
    exact hψ.contDiffAt.isSymmSndFDerivAt (𝕜 := ℝ) h_ge
  change ((fderiv ℝ (fderiv ℝ ψ) y).flip (EuclideanSpace.single l 1))
        (EuclideanSpace.single j 1) =
      ((fderiv ℝ (fderiv ℝ ψ) y).flip (EuclideanSpace.single j 1))
        (EuclideanSpace.single l 1)
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply]
  exact h_symm (EuclideanSpace.single j 1) (EuclideanSpace.single l 1)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma memLp_restrict_of_memLp_restrict
    {Ω : Set EuclN} {f : EuclN → ℝ}
    (hf : MemLp f 2 ((volume : Measure EuclN).restrict Ω))
    {K : Set EuclN} (hK_compact : IsCompact K) (hK_in : K ⊆ Ω) :
    MemLp f 2 ((volume : Measure EuclN).restrict K) := by
  have hK_meas : MeasurableSet K := hK_compact.isClosed.measurableSet
  have h_eq : ((volume : Measure EuclN).restrict Ω).restrict K =
      (volume : Measure EuclN).restrict K := by
    rw [Measure.restrict_restrict hK_meas]
    congr 1
    exact Set.inter_eq_self_of_subset_left hK_in
  rw [← h_eq]
  exact hf.restrict K

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [T2Space M]
    [CompactSpace M] in
theorem chartTarget_integral_mul_fderiv_eq_neg_add_chosenWeakPartial
    (α : M)
    {v : EuclN → ℝ}
    (hv : DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 v
      (chartTargetEuclid (I := I) (M := M) α))
    {φ : EuclN → ℝ}
    (hφ_chart : ContDiffOn ℝ (⊤ : ℕ∞) φ
      (chartTargetEuclid (I := I) (M := M) α))
    {ψ : EuclN → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α)
    (l : Fin (Module.finrank ℝ E)) :
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
        φ y * v y * (fderiv ℝ ψ y) (EuclideanSpace.single l 1)
        ∂(volume : Measure EuclN))
    = -((∫ y in chartTargetEuclid (I := I) (M := M) α,
          (fderiv ℝ φ y) (EuclideanSpace.single l 1) * v y * ψ y
          ∂(volume : Measure EuclN))
      + (∫ y in chartTargetEuclid (I := I) (M := M) α,
          φ y *
            chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l v
              (chartTargetEuclid (I := I) (M := M) α) y *
            ψ y
          ∂(volume : Measure EuclN))) := by
  exact DifferentialGeometry.Analysis.Sobolev.Euclidean.integral_mul_fderiv_eq_neg_add_weakPartial_of_contDiffOn
    (d := Module.finrank ℝ E)
    (Ω := chartTargetEuclid (I := I) (M := M) α)
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    (φ := φ) hφ_chart (v := v) hv l
    hψ_smooth hψ_cs hψ_support

def diffVariationalSource
    (g : SmoothRiemannianMetric I M) (α : M)
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (l : Fin (Module.finrank ℝ E)) : EuclN → ℝ := fun y =>
  (∑ i : Fin (Module.finrank ℝ E),
    ∑ j : Fin (Module.finrank ℝ E),
      (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
          (EuclideanSpace.single j 1) * D.weakPartial i y)
  + (∑ i : Fin (Module.finrank ℝ E),
      ∑ j : Fin (Module.finrank ℝ E),
        weightedInvGramDerivOnEuclid (I := I) g α i j l y *
          chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 j (D.weakPartial i)
            (chartTargetEuclid (I := I) (M := M) α) y)
  - densityDerivOnEuclid (I := I) g α l y * D.uChart y
  + densityDerivOnEuclid (I := I) g α l y * D.fChart y
  + densityOnEuclid (I := I) g α y *
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l D.fChart
        (chartTargetEuclid (I := I) (M := M) α) y

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma integrable_triple
    {Ω : Set EuclN} (hΩ_open : IsOpen Ω)
    {a : EuclN → ℝ} (ha : ContinuousOn a Ω)
    {u : EuclN → ℝ}
    (hu : ∀ K : Set EuclN, IsCompact K → K ⊆ Ω →
      MemLp u 2 ((volume : Measure EuclN).restrict K))
    {h : EuclN → ℝ} (hh_cont : Continuous h)
    (hh_cs : HasCompactSupport h) (hh_support : tsupport h ⊆ Ω) :
    Integrable (fun y => a y * u y * h y)
      ((volume : Measure EuclN).restrict Ω) := by
  classical
  set K : Set EuclN := tsupport h with hK_def
  have hK_compact : IsCompact K := hh_cs
  have hK_meas : MeasurableSet K := (isClosed_tsupport h).measurableSet
  have hK_in : K ⊆ Ω := hh_support
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hvolK_finite' :
      ((volume : Measure EuclN).restrict K) Set.univ < (⊤ : ℝ≥0∞) := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hK_compact.measure_lt_top
  have : IsFiniteMeasure ((volume : Measure EuclN).restrict K) := ⟨hvolK_finite'⟩
  have hu_int_K : IntegrableOn u K (volume : Measure EuclN) :=
    (hu K hK_compact hK_in).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  set ah : EuclN → ℝ := fun y => a y * h y with hah_def
  have hah_support : tsupport ah ⊆ K := by
    refine closure_minimal (fun y hy => ?_) hK_closed
    by_contra hy_notin
    have hh_y : h y = 0 := image_eq_zero_of_notMem_tsupport hy_notin
    exact hy (by simp [hah_def, hh_y])
  have hah_cont : Continuous ah := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ K
    · exact (ha.continuousAt (hΩ_open.mem_nhds (hK_in hy))).mul hh_cont.continuousAt
    · have h_eq_zero : ∀ᶠ z in 𝓝 y, ah z = 0 := by
        filter_upwards [hK_closed.isOpen_compl.mem_nhds hy] with z hz
        have hh_z : h z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp [hah_def, hh_z]
      rw [continuousAt_congr h_eq_zero]; exact continuousAt_const
  have hu_ah_int_K : IntegrableOn (fun y => u y * ah y) K
      (volume : Measure EuclN) :=
    hu_int_K.mul_continuousOn hah_cont.continuousOn hK_compact
  have h_vanish : ∀ y, y ∉ K → u y * ah y = 0 := by
    intro y hy
    have hp : ah y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hy_support => hy (hah_support hy_support))
    simp [hp]
  have h_eq_ind :
      (fun y => u y * ah y) = K.indicator (fun y => u y * ah y) := by
    funext y
    by_cases hy : y ∈ K
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy, h_vanish y hy]
  have full_int : Integrable (fun y => u y * ah y) (volume : Measure EuclN) := by
    rw [h_eq_ind]
    exact (integrable_indicator_iff hK_meas).mpr hu_ah_int_K
  have h_reassoc : (fun y => u y * ah y) = (fun y => a y * u y * h y) := by
    funext y; simp only [hah_def]; ring
  rw [h_reassoc] at full_int
  exact full_int.restrict

omit [NeZero (Module.finrank ℝ E)] in
theorem chartBilinear_diff_variational_identity
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (l : Fin (Module.finrank ℝ E))
    (h_u_memW1p : DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 D.uChart
      (chartTargetEuclid (I := I) (M := M) α))
    (h_wp_memW1p : ∀ i : Fin (Module.finrank ℝ E),
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 (D.weakPartial i)
        (chartTargetEuclid (I := I) (M := M) α))
    (h_f_memW1p : DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 D.fChart
      (chartTargetEuclid (I := I) (M := M) α))
    {ψ : EuclN → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
      (∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          weightedInvGramOnEuclid (I := I) g α i j y *
            chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l (D.weakPartial i)
              (chartTargetEuclid (I := I) (M := M) α) y *
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
      ∂(volume : Measure EuclN)) +
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
      densityOnEuclid (I := I) g α y *
        chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l D.uChart
          (chartTargetEuclid (I := I) (M := M) α) y * ψ y
      ∂(volume : Measure EuclN)) =
    ∫ y in chartTargetEuclid (I := I) (M := M) α,
      diffVariationalSource (I := I) (M := M) g α D l y * ψ y
      ∂(volume : Measure EuclN) := by
  classical
  have h_rearrange (a b p c m d e : ℝ)
      (h : a + b - p + -(c + m) = -(d + e)) :
      p + m = a + b - c + d + e := by
    linarith only [h]
  have h_sum_integral (μ : Measure EuclN)
      (F : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → EuclN → ℝ)
      (hF : ∀ i j, Integrable (F i j) μ) :
      (∫ y, (∑ i, ∑ j, F i j y) ∂μ) = ∑ i, ∑ j, (∫ y, F i j y ∂μ) := by
    rw [integral_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => hF i j))]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact integral_finsetSum _ (fun j _ => hF i j)
  have h_integral_add_five (μ : Measure EuclN) (a b c d e : EuclN → ℝ)
      (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
      (hd : Integrable d μ) (he : Integrable e μ) :
      (∫ y, (a y + b y + c y + d y + e y) ∂μ) =
      (∫ y, a y ∂μ) + (∫ y, b y ∂μ) + (∫ y, c y ∂μ) +
        (∫ y, d y ∂μ) + (∫ y, e y ∂μ) := by
    have hab : Integrable (fun y => a y + b y) μ := ha.add hb
    have habc : Integrable (fun y => a y + b y + c y) μ := hab.add hc
    have habcd : Integrable (fun y => a y + b y + c y + d y) μ := habc.add hd
    rw [MeasureTheory.integral_add habcd he,
      MeasureTheory.integral_add habc hd,
      MeasureTheory.integral_add hab hc,
      MeasureTheory.integral_add ha hb]
  have h_sum_commutator
      (L A B P : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ)
      (h : ∀ i j, L i j = A i j + B i j - P i j) :
      (∑ i, ∑ j, L i j) =
        (∑ i, ∑ j, A i j) + (∑ i, ∑ j, B i j) - (∑ i, ∑ j, P i j) := by
    calc (∑ i, ∑ j, L i j)
        = ∑ i, ∑ j, (A i j + B i j - P i j) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => h i j))
      _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h_distribute
      (A B : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ)
      (c d e p : ℝ) :
      ((∑ i, ∑ j, A i j) + (∑ i, ∑ j, B i j) - c + d + e) * p =
        (∑ i, ∑ j, A i j * p) + (∑ i, ∑ j, B i j * p) +
          -(c * p) + d * p + e * p := by
    simp only [sub_eq_add_neg, add_mul, neg_mul, Finset.sum_mul]
  have h_add_five_eq_sub (a b c d e A B C D E : ℝ)
      (ha : a = A) (hb : b = B) (hc : c = -C) (hd : d = D) (he : e = E) :
      a + b + c + d + e = A + B - C + D + E := by
    rw [ha, hb, hc, hd, he, sub_eq_add_neg]
  let Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  let ψ_l : EuclN → ℝ := fun y =>
    (fderiv ℝ ψ y) (EuclideanSpace.single l 1)
  have hψ_l_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ_l :=
    contDiff_fderiv_apply_single (ψ := ψ) hψ_smooth l
  have hψ_l_cs : HasCompactSupport ψ_l :=
    hasCompactSupport_fderiv_apply_single (ψ := ψ) hψ_cs l
  have hψ_l_support : tsupport ψ_l ⊆ Ω :=
    (tsupport_fderiv_apply_single_subset ψ l).trans hψ_support
  let A_pair : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i j =>
      ∫ y in Ω,
        (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
            (EuclideanSpace.single j 1) * D.weakPartial i y * ψ y
        ∂(volume : Measure EuclN)
  let B_pair : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i j =>
      ∫ y in Ω,
        weightedInvGramDerivOnEuclid (I := I) g α i j l y *
          chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 j (D.weakPartial i) Ω y *
          ψ y
        ∂(volume : Measure EuclN)
  let PR_pair : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i j =>
      ∫ y in Ω,
        weightedInvGramOnEuclid (I := I) g α i j y *
          chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l (D.weakPartial i) Ω y *
          (fderiv ℝ ψ y) (EuclideanSpace.single j 1)
        ∂(volume : Measure EuclN)
  let LHS_m_pair : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i j =>
      ∫ y in Ω,
        weightedInvGramOnEuclid (I := I) g α i j y *
          D.weakPartial i y *
          (fderiv ℝ ψ_l y) (EuclideanSpace.single j 1)
        ∂(volume : Measure EuclN)
  have h_principal_pair : ∀ i j : Fin (Module.finrank ℝ E),
      LHS_m_pair i j = A_pair i j + B_pair i j - PR_pair i j := by
    intro i j
    let ψ_j : EuclN → ℝ := fun y =>
      (fderiv ℝ ψ y) (EuclideanSpace.single j 1)
    have hψ_j_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ_j :=
      contDiff_fderiv_apply_single (ψ := ψ) hψ_smooth j
    have hψ_j_cs : HasCompactSupport ψ_j :=
      hasCompactSupport_fderiv_apply_single (ψ := ψ) hψ_cs j
    have hψ_j_support : tsupport ψ_j ⊆ Ω :=
      (tsupport_fderiv_apply_single_subset ψ j).trans hψ_support
    have h_lhs_schwarz : LHS_m_pair i j =
        ∫ y in Ω,
          weightedInvGramOnEuclid (I := I) g α i j y *
            D.weakPartial i y *
            (fderiv ℝ ψ_j y) (EuclideanSpace.single l 1)
          ∂(volume : Measure EuclN) := by
      change (∫ y in Ω,
          weightedInvGramOnEuclid (I := I) g α i j y *
            D.weakPartial i y *
            (fderiv ℝ ψ_l y) (EuclideanSpace.single j 1)
          ∂(volume : Measure EuclN)) = _
      refine setIntegral_congr_fun hΩ_meas (fun y _ => ?_)
      exact congrArg (fun z : ℝ =>
        weightedInvGramOnEuclid (I := I) g α i j y * D.weakPartial i y * z)
        (fderiv_apply_single_swap (ψ := ψ) hψ_smooth y j l)
    have h_pp := chartTarget_integral_mul_fderiv_eq_neg_add_chosenWeakPartial (I := I) (M := M) α
      (h_wp_memW1p i)
      (weightedInvGramOnEuclid_contDiffOn (I := I) g α i j)
      hψ_j_smooth hψ_j_cs hψ_j_support l
    have h_inner := chartTarget_integral_mul_fderiv_eq_neg_add_chosenWeakPartial (I := I) (M := M) α
      (h_wp_memW1p i)
      (weightedInvGramDerivOnEuclid_contDiffOn (I := I) g α i j l)
      hψ_smooth hψ_cs hψ_support j
    have h_pp' : LHS_m_pair i j =
        -((∫ y in Ω,
            weightedInvGramDerivOnEuclid (I := I) g α i j l y *
              D.weakPartial i y * ψ_j y
            ∂(volume : Measure EuclN)) + PR_pair i j) := by
      exact h_lhs_schwarz.trans h_pp
    have h_inner' :
        (∫ y in Ω,
            weightedInvGramDerivOnEuclid (I := I) g α i j l y *
              D.weakPartial i y * ψ_j y
            ∂(volume : Measure EuclN)) =
        -(A_pair i j + B_pair i j) := h_inner
    exact h_pp'.trans ((congrArg (fun z : ℝ => -(z + PR_pair i j)) h_inner').trans
      (by simp only [neg_add, neg_neg, sub_eq_add_neg]))
  have h_level0 := D.variational_identity ψ_l hψ_l_smooth hψ_l_cs hψ_l_support
  have h_a_cont : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn (weightedInvGramOnEuclid (I := I) g α i j) Ω :=
    fun i j => (weightedInvGramOnEuclid_contDiffOn (I := I) g α i j).continuousOn
  have h_da_cont : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn (weightedInvGramDerivOnEuclid (I := I) g α i j l) Ω :=
    fun i j =>
      (weightedInvGramDerivOnEuclid_contDiffOn (I := I) g α i j l).continuousOn
  have h_dens_cont : ContinuousOn (densityOnEuclid (I := I) g α) Ω :=
    DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl.densityOnEuclid_continuousOn (I := I) g α
  have h_dens_deriv_cont : ContinuousOn (densityDerivOnEuclid (I := I) g α l) Ω :=
    (densityDerivOnEuclid_contDiffOn (I := I) g α l).continuousOn
  have h_da_fderiv_cont : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn (fun y : EuclN =>
        (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
          (EuclideanSpace.single j 1)) Ω := by
    intro i j
    have h_diffOn :
        ContDiffOn ℝ (⊤ : ℕ∞)
          (weightedInvGramDerivOnEuclid (I := I) g α i j l) Ω :=
      weightedInvGramDerivOnEuclid_contDiffOn (I := I) g α i j l
    have h_fderiv_diff :
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun y => fderiv ℝ
            (weightedInvGramDerivOnEuclid (I := I) g α i j l) y) Ω :=
      ((contDiffOn_infty_iff_fderiv_of_isOpen hΩ_open).1 h_diffOn).2
    have h_eval : ContDiff ℝ (⊤ : ℕ∞)
        (fun (L : EuclN →L[ℝ] ℝ) => L (EuclideanSpace.single j 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff
    exact (h_eval.contDiffOn.comp h_fderiv_diff (mapsTo_univ _ _)).continuousOn
  have hψ_cont : Continuous ψ := hψ_smooth.continuous
  have hψ_partial_cont : ∀ j : Fin (Module.finrank ℝ E),
      Continuous (fun y : EuclN => (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) :=
    fun j => (hψ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψ_partial_cs : ∀ j : Fin (Module.finrank ℝ E),
      HasCompactSupport (fun y : EuclN =>
        (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) :=
    fun j => hasCompactSupport_fderiv_apply_single (ψ := ψ) hψ_cs j
  have hψ_partial_support : ∀ j : Fin (Module.finrank ℝ E),
      tsupport (fun y : EuclN => (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) ⊆ Ω :=
    fun j => (tsupport_fderiv_apply_single_subset ψ j).trans hψ_support
  have hψ_l_partial_cont : ∀ j : Fin (Module.finrank ℝ E),
      Continuous (fun y : EuclN => (fderiv ℝ ψ_l y) (EuclideanSpace.single j 1)) :=
    fun j => (hψ_l_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψ_l_partial_cs : ∀ j : Fin (Module.finrank ℝ E),
      HasCompactSupport (fun y : EuclN =>
        (fderiv ℝ ψ_l y) (EuclideanSpace.single j 1)) :=
    fun j => hasCompactSupport_fderiv_apply_single (ψ := ψ_l) hψ_l_cs j
  have hψ_l_partial_support : ∀ j : Fin (Module.finrank ℝ E),
      tsupport (fun y : EuclN => (fderiv ℝ ψ_l y) (EuclideanSpace.single j 1)) ⊆ Ω :=
    fun j => (tsupport_fderiv_apply_single_subset ψ_l j).trans hψ_l_support
  have h_u_local : ∀ K : Set EuclN, IsCompact K → K ⊆ Ω →
      MemLp D.uChart 2 ((volume : Measure EuclN).restrict K) :=
    fun K hKc hKi => memLp_restrict_of_memLp_restrict h_u_memW1p.1 hKc hKi
  have h_f_local : ∀ K : Set EuclN, IsCompact K → K ⊆ Ω →
      MemLp D.fChart 2 ((volume : Measure EuclN).restrict K) :=
    fun K hKc hKi => memLp_restrict_of_memLp_restrict h_f_memW1p.1 hKc hKi
  have h_wp_local : ∀ (i : Fin (Module.finrank ℝ E)) (K : Set EuclN),
      IsCompact K → K ⊆ Ω →
      MemLp (D.weakPartial i) 2 ((volume : Measure EuclN).restrict K) :=
    fun i K hKc hKi => memLp_restrict_of_memLp_restrict (h_wp_memW1p i).1 hKc hKi
  have h_wp_wp_local : ∀ (i j : Fin (Module.finrank ℝ E)) (K : Set EuclN),
      IsCompact K → K ⊆ Ω →
      MemLp (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 j (D.weakPartial i) Ω)
        2 ((volume : Measure EuclN).restrict K) :=
    fun i j K hKc hKi =>
      memLp_restrict_of_memLp_restrict
        (chosenWeakPartialOrZero_memLp_of_mem (h_wp_memW1p i) j) hKc hKi
  have h_f_wp_local : ∀ (K : Set EuclN), IsCompact K → K ⊆ Ω →
      MemLp (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l D.fChart Ω)
        2 ((volume : Measure EuclN).restrict K) :=
    fun K hKc hKi =>
      memLp_restrict_of_memLp_restrict
        (chosenWeakPartialOrZero_memLp_of_mem h_f_memW1p l) hKc hKi
  have h_int_LHS : ∀ i j : Fin (Module.finrank ℝ E),
      Integrable (fun y => weightedInvGramOnEuclid (I := I) g α i j y *
          D.weakPartial i y *
          (fderiv ℝ ψ_l y) (EuclideanSpace.single j 1))
        ((volume : Measure EuclN).restrict Ω) := fun i j =>
    integrable_triple hΩ_open (h_a_cont i j) (h_wp_local i)
      (hψ_l_partial_cont j) (hψ_l_partial_cs j) (hψ_l_partial_support j)
  have h_int_A : ∀ i j : Fin (Module.finrank ℝ E),
      Integrable (fun y =>
        (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
          (EuclideanSpace.single j 1) * D.weakPartial i y * ψ y)
        ((volume : Measure EuclN).restrict Ω) := fun i j =>
    integrable_triple hΩ_open (h_da_fderiv_cont i j) (h_wp_local i)
      hψ_cont hψ_cs hψ_support
  have h_int_B : ∀ i j : Fin (Module.finrank ℝ E),
      Integrable (fun y =>
        weightedInvGramDerivOnEuclid (I := I) g α i j l y *
        chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 j (D.weakPartial i) Ω y *
        ψ y)
        ((volume : Measure EuclN).restrict Ω) := fun i j =>
    integrable_triple hΩ_open (h_da_cont i j) (h_wp_wp_local i j)
      hψ_cont hψ_cs hψ_support
  have h_int_PR : ∀ i j : Fin (Module.finrank ℝ E),
      Integrable (fun y =>
        weightedInvGramOnEuclid (I := I) g α i j y *
        chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l (D.weakPartial i) Ω y *
        (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
        ((volume : Measure EuclN).restrict Ω) := fun i j =>
    integrable_triple hΩ_open (h_a_cont i j) (h_wp_wp_local i l)
      (hψ_partial_cont j) (hψ_partial_cs j) (hψ_partial_support j)
  let LHS_principal0 : ℝ :=
    ∫ y in Ω,
      (∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          weightedInvGramOnEuclid (I := I) g α i j y *
            D.weakPartial i y *
            (fderiv ℝ ψ_l y) (EuclideanSpace.single j 1))
      ∂(volume : Measure EuclN)
  let LHS_mass0 : ℝ :=
    ∫ y in Ω,
      densityOnEuclid (I := I) g α y * D.uChart y * ψ_l y
      ∂(volume : Measure EuclN)
  let RHS0 : ℝ :=
    ∫ y in Ω,
      densityOnEuclid (I := I) g α y * D.fChart y * ψ_l y
      ∂(volume : Measure EuclN)
  have h_level0' : LHS_principal0 + LHS_mass0 = RHS0 := h_level0
  have h_swap_principal0 : LHS_principal0 = ∑ i, ∑ j, LHS_m_pair i j := by
    exact h_sum_integral _ _ h_int_LHS
  have h_sum_principal :
      ∑ i, ∑ j, LHS_m_pair i j =
      (∑ i, ∑ j, A_pair i j) + (∑ i, ∑ j, B_pair i j) -
        (∑ i, ∑ j, PR_pair i j) :=
    h_sum_commutator LHS_m_pair A_pair B_pair PR_pair h_principal_pair
  let N_C : ℝ :=
    ∫ y in Ω, densityDerivOnEuclid (I := I) g α l y *
      D.uChart y * ψ y ∂(volume : Measure EuclN)
  let N_mass_C2 : ℝ :=
    ∫ y in Ω, densityOnEuclid (I := I) g α y *
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l D.uChart Ω y * ψ y
      ∂(volume : Measure EuclN)
  have h_mass_ibp : LHS_mass0 = -(N_C + N_mass_C2) := by
    have hb := chartTarget_integral_mul_fderiv_eq_neg_add_chosenWeakPartial (I := I) (M := M) α h_u_memW1p
      (densityOnEuclid_contDiffOn (I := I) g α) hψ_smooth hψ_cs hψ_support l
    exact hb
  let N_D : ℝ :=
    ∫ y in Ω, densityDerivOnEuclid (I := I) g α l y *
      D.fChart y * ψ y ∂(volume : Measure EuclN)
  let N_E : ℝ :=
    ∫ y in Ω, densityOnEuclid (I := I) g α y *
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l D.fChart Ω y * ψ y
      ∂(volume : Measure EuclN)
  have h_rhs_ibp : RHS0 = -(N_D + N_E) := by
    have hb := chartTarget_integral_mul_fderiv_eq_neg_add_chosenWeakPartial (I := I) (M := M) α h_f_memW1p
      (densityOnEuclid_contDiffOn (I := I) g α) hψ_smooth hψ_cs hψ_support l
    exact hb
  have h_combine : (∑ i, ∑ j, PR_pair i j) + N_mass_C2 =
      (∑ i, ∑ j, A_pair i j) + (∑ i, ∑ j, B_pair i j) - N_C + N_D + N_E := by
    exact h_rearrange _ _ _ _ _ _ _
      ((congrArg₂ (fun a b : ℝ => a + b)
        (h_swap_principal0.trans h_sum_principal) h_mass_ibp).symm.trans
          (h_level0'.trans h_rhs_ibp))
  let goal_LHS_principal : ℝ :=
    ∫ y in Ω,
      (∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          weightedInvGramOnEuclid (I := I) g α i j y *
            chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l (D.weakPartial i) Ω y *
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
      ∂(volume : Measure EuclN)
  have h_goal_principal_eq : goal_LHS_principal = ∑ i, ∑ j, PR_pair i j := by
    exact h_sum_integral _ _ h_int_PR
  let goal_RHS : ℝ :=
    ∫ y in Ω,
      diffVariationalSource (I := I) (M := M) g α D l y * ψ y
      ∂(volume : Measure EuclN)
  have h_goal_RHS_decomp : goal_RHS =
      (∑ i, ∑ j, A_pair i j) + (∑ i, ∑ j, B_pair i j) - N_C + N_D + N_E := by
    let f_A : EuclN → ℝ := fun y => ∑ i : Fin (Module.finrank ℝ E),
      ∑ j : Fin (Module.finrank ℝ E),
        (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
          (EuclideanSpace.single j 1) * D.weakPartial i y * ψ y
    let f_B : EuclN → ℝ := fun y => ∑ i : Fin (Module.finrank ℝ E),
      ∑ j : Fin (Module.finrank ℝ E),
        weightedInvGramDerivOnEuclid (I := I) g α i j l y *
        chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 j (D.weakPartial i) Ω y *
        ψ y
    let f_C : EuclN → ℝ := fun y =>
      -(densityDerivOnEuclid (I := I) g α l y * D.uChart y * ψ y)
    let f_D : EuclN → ℝ := fun y =>
      densityDerivOnEuclid (I := I) g α l y * D.fChart y * ψ y
    let f_E : EuclN → ℝ := fun y =>
      densityOnEuclid (I := I) g α y *
        chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l D.fChart Ω y *
        ψ y
    have h_integrand_eq : ∀ y : EuclN,
        diffVariationalSource (I := I) (M := M) g α D l y * ψ y =
        f_A y + f_B y + f_C y + f_D y + f_E y := by
      intro y
      exact h_distribute
        (fun i j =>
          (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
            (EuclideanSpace.single j 1) * D.weakPartial i y)
        (fun i j => weightedInvGramDerivOnEuclid (I := I) g α i j l y *
          chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 j (D.weakPartial i) Ω y)
        (densityDerivOnEuclid (I := I) g α l y * D.uChart y)
        (densityDerivOnEuclid (I := I) g α l y * D.fChart y)
        (densityOnEuclid (I := I) g α y *
          chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l D.fChart Ω y)
        (ψ y)
    have h_rhs_expanded : goal_RHS =
        ∫ y in Ω, (f_A y + f_B y + f_C y + f_D y + f_E y)
          ∂(volume : Measure EuclN) :=
      setIntegral_congr_fun hΩ_meas (fun y _ => h_integrand_eq y)
    have hint_A : Integrable f_A ((volume : Measure EuclN).restrict Ω) :=
      integrable_finsetSum _ (fun i _ =>
        integrable_finsetSum _ (fun j _ => h_int_A i j))
    have hint_B : Integrable f_B ((volume : Measure EuclN).restrict Ω) :=
      integrable_finsetSum _ (fun i _ =>
        integrable_finsetSum _ (fun j _ => h_int_B i j))
    have hint_C : Integrable f_C ((volume : Measure EuclN).restrict Ω) :=
      (integrable_triple hΩ_open h_dens_deriv_cont h_u_local
        hψ_cont hψ_cs hψ_support).neg
    have hint_D : Integrable f_D ((volume : Measure EuclN).restrict Ω) :=
      integrable_triple hΩ_open h_dens_deriv_cont h_f_local
        hψ_cont hψ_cs hψ_support
    have hint_E : Integrable f_E ((volume : Measure EuclN).restrict Ω) :=
      integrable_triple hΩ_open h_dens_cont h_f_wp_local
        hψ_cont hψ_cs hψ_support
    have h_int_f_A : (∫ y in Ω, f_A y ∂(volume : Measure EuclN)) =
        ∑ i, ∑ j, A_pair i j := by
      exact h_sum_integral _ _ h_int_A
    have h_int_f_B : (∫ y in Ω, f_B y ∂(volume : Measure EuclN)) =
        ∑ i, ∑ j, B_pair i j := by
      exact h_sum_integral _ _ h_int_B
    have h_int_f_C : (∫ y in Ω, f_C y ∂(volume : Measure EuclN)) = -N_C :=
      MeasureTheory.integral_neg _
    have h_int_f_D : (∫ y in Ω, f_D y ∂(volume : Measure EuclN)) = N_D := rfl
    have h_int_f_E : (∫ y in Ω, f_E y ∂(volume : Measure EuclN)) = N_E := rfl
    exact h_rhs_expanded.trans
      ((h_integral_add_five _ _ _ _ _ _ hint_A hint_B hint_C hint_D hint_E).trans
        (h_add_five_eq_sub _ _ _ _ _ _ _ _ _ _
          h_int_f_A h_int_f_B h_int_f_C h_int_f_D h_int_f_E))
  change goal_LHS_principal + N_mass_C2 = goal_RHS
  exact (congrArg (fun z : ℝ => z + N_mass_C2) h_goal_principal_eq).trans
    (h_combine.trans h_goal_RHS_decomp.symm)

def tensorDiffVariationalSource
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {α : M}
    {P₀ : TensorCompIdx (E := E) r s}
    (D : TensorChartBilinearH1ComplData (I := I) (M := M) g r s α P₀)
    (l : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  diffVariationalSource (I := I) (M := M) g α D.toChartData l

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorChartComponent_diff_variational_identity
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {α : M}
    {P₀ : TensorCompIdx (E := E) r s}
    (D : TensorChartBilinearH1ComplData (I := I) (M := M) g r s α P₀)
    (l : Fin (Module.finrank ℝ E))
    (h_u_memW1p : DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 D.uChart
      (chartTargetEuclid (I := I) (M := M) α))
    (h_wp_memW1p : ∀ i : Fin (Module.finrank ℝ E),
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 (D.weakPartial i)
        (chartTargetEuclid (I := I) (M := M) α))
    (h_f_memW1p : DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 D.fChart
      (chartTargetEuclid (I := I) (M := M) α))
    {ψ : EuclN → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
      (∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          weightedInvGramOnEuclid (I := I) g α i j y *
            chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l (D.weakPartial i)
              (chartTargetEuclid (I := I) (M := M) α) y *
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
      ∂(volume : Measure EuclN)) +
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
      densityOnEuclid (I := I) g α y *
        chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 l D.uChart
          (chartTargetEuclid (I := I) (M := M) α) y * ψ y
      ∂(volume : Measure EuclN)) =
    ∫ y in chartTargetEuclid (I := I) (M := M) α,
      tensorDiffVariationalSource (I := I) (M := M) D l y * ψ y
      ∂(volume : Measure EuclN) :=
  chartBilinear_diff_variational_identity (I := I) (M := M) D.toChartData l
    h_u_memW1p h_wp_memW1p h_f_memW1p hψ_smooth hψ_cs hψ_support

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end

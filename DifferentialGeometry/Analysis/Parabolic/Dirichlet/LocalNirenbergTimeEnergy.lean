module

public import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletLocalForm
public import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletNirenbergSourceIntegral
public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.LocalNirenbergEstimate
public import DifferentialGeometry.Analysis.Parabolic.Energy.Bilinear

@[expose] public section

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

private theorem source_bound_algebra
    (lam N C s ei e p r u : ℝ)
    (hs : s ≤ lam / 4 * ei + p + 4 * (lam / 4) * N ^ 2 * r)
    (hm : lam / 4 * ei ≤ lam / 4 * e)
    (hr : lam * N ^ 2 * r ≤ lam * N ^ 2 * (C * u)) :
    s ≤ lam / 4 * e + p + lam * N ^ 2 * C * u := by
  nlinarith only [hs, hm, hr]

private theorem energy_coefficients_le_max
    (lam K C0 C1 Cf Cr r u p : ℝ) (hlam : 0 < lam)
    (hA : 0 ≤ K * r) (hU : 0 ≤ u) (hP : 0 ≤ p) :
    (4 / lam) * ((3 * K / 2) * C1 * r + (C0 + Cr) * u + Cf * p) ≤
      ((4 / lam) * max (3 / 2 * C1) (max (C0 + Cr) Cf)) * (K * r + u + p) := by
  let T := max (3 / 2 * C1) (max (C0 + Cr) Cf)
  have hb0 := mul_le_mul_of_nonneg_right (le_max_left (3 / 2 * C1) (max (C0 + Cr) Cf)) hA
  have hb1 := mul_le_mul_of_nonneg_right
    ((le_max_left (C0 + Cr) Cf).trans (le_max_right (3 / 2 * C1) (max (C0 + Cr) Cf))) hU
  have hb2 := mul_le_mul_of_nonneg_right
    ((le_max_right (C0 + Cr) Cf).trans (le_max_right (3 / 2 * C1) (max (C0 + Cr) Cf))) hP
  have hx : (3 / 2 * C1) * (K * r) + (C0 + Cr) * u + Cf * p ≤ T * (K * r + u + p) := by
    simpa only [mul_add] using add_le_add (add_le_add hb0 hb1) hb2
  calc
    _ = (4 / lam) * ((3 / 2 * C1) * (K * r) + (C0 + Cr) * u + Cf * p) := by ring
    _ ≤ (4 / lam) * (T * (K * r + u + p)) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = _ := by dsimp only [T]; ring

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

open Bundle
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Analysis.Elliptic.WithBoundary
open DifferentialGeometry.Analysis.Integration.Measure

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]
local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

omit [NeZero n] in
private theorem cutoff_diffQuot_integral_le_restrict
    {f η : EuStd → ℝ} (hη : Continuous η) (hfmeas : AEStronglyMeasurable f (volume.restrict (tsupport η))) (hηb : ∀ z, |η z| ≤ 1)
    (hf : Integrable (fun z => f z ^ 2) (volume.restrict (tsupport η))) :
    (∫ z, (η z * f z)^2) ≤ ∫ z in tsupport η, f z^2 := by
  have hsq (z) : (η z)^2 ≤ 1 := by nlinarith [sq_nonneg (η z), hηb z, neg_abs_le (η z), le_abs_self (η z)]
  have heq : (∫ z, (η z * f z)^2) = ∫ z in tsupport η, (η z * f z)^2 := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_pow (by decide)]
  rw [heq]
  have hg : Integrable (fun z => (η z*f z)^2) (volume.restrict (tsupport η)) := by
    apply hf.mono' ?_ ?_
    · exact (hη.aestronglyMeasurable.mul hfmeas).pow 2
    · filter_upwards [] with z
      rw [Real.norm_eq_abs, abs_sq, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (hsq z)
  apply integral_mono_ae hg hf
  filter_upwards [] with z
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (hsq z)

private theorem exists_cutoff_diffQuot_integral_le
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {η : EuStd → ℝ} (hη : Continuous η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ω) (hηb : ∀ z, |η z| ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧
      Metric.cthickening δ (tsupport η) ⊆ Ω ∧
      ∀ (k : Fin (Module.finrank ℝ EuN)) (h : ℝ), |h| ≤ δ → ∀ u : H1ComplDirichlet q,
      let x := fun z => (extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)
      (∫ z, (η z * Sobolev.diffQuot k h (fun z => H1ComplDirichletToLp q u (x z)) z)^2) ≤
        C * ‖u‖^2 := by
  obtain ⟨δ, hδ, C, hC, hroom, hbound⟩ :=
    exists_integral_sq_weakPartial_diffQuot_chartInverse_le q α hΩ hΩc hΩs hηc hηs
  refine ⟨δ, hδ, C, hC, hroom, ?_⟩
  intro k h hh u x
  let U := fun z => H1ComplDirichletToLp q u (x z)
  have hU : MemLp U 2 (volume.restrict Ω) :=
    (memWkp_chartInverse q α hΩ hΩc hΩs u).memLp
  have hD := Sobolev.memLp_diffQuot_restrict hΩ.measurableSet (isClosed_tsupport η).measurableSet
    hU k h ((Metric.cthickening_mono hh _).trans hroom)
  have hb := hbound k h hh u
  have hnonneg : 0 ≤ ∑ i, ∫ z in tsupport η,
      (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i u z)^2 :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  exact (cutoff_diffQuot_integral_le_restrict hη hD.aestronglyMeasurable hηb hD.integrable_sq).trans
    (le_trans (le_add_of_nonneg_left hnonneg) hb)

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Integration.Measure

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]
local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))
private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩

private theorem integral_mul_chart_source_dual_comp_eq
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (f : Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (β : Lp (Elliptic.WithBoundary.H1ComplDirichlet q →L[ℝ] ℝ) 2 μ)
    (hβ : ∀ z : Lp (Elliptic.WithBoundary.H1ComplDirichlet q) 2 μ,
      (∫ t, β t (z t) ∂μ) = ∫ t, (∫ y in Ω, f (t, y) * Elliptic.WithBoundary.H1ComplDirichletToLp q (z t)
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm y))) ∂μ)
    (L : Elliptic.WithBoundary.H1ComplDirichlet q →L[ℝ] Elliptic.WithBoundary.H1ComplDirichlet q)
    (v : Lp (Elliptic.WithBoundary.H1ComplDirichlet q) 2 μ)
    {ζ : Z → ℝ} (hζ : MemLp ζ ∞ μ) :
    (∫ t, ζ t * β t (L (v t)) ∂μ) =
      ∫ t, ζ t * (∫ y in Ω, f (t, y) * Elliptic.WithBoundary.H1ComplDirichletToLp q (L (v t))
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm y))) ∂μ := by
  have hz : MemLp (fun t => ζ t • L (v t)) 2 μ :=
    hζ.smul ((Lp.memLp v).continuousLinearMap_comp L)
  let z := hz.toLp (fun t => ζ t • L (v t))
  have hzeq : (z : Z → Elliptic.WithBoundary.H1ComplDirichlet q) =ᵐ[μ] fun t => ζ t • L (v t) := hz.coeFn_toLp
  calc
    (∫ t, ζ t * β t (L (v t)) ∂μ) = ∫ t, β t (z t) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hzeq] with t ht
      rw [ht, map_smul, smul_eq_mul]
    _ = _ := (hβ z).trans (by
      apply integral_congr_ae
      filter_upwards [hzeq] with t ht
      rw [ht, map_smul, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_chartInverse_of_ae q α hΩ.measurableSet hΩc
        (hΩs.trans (image_mono interior_subset))
        (Lp.coeFn_smul (ζ t) (Elliptic.WithBoundary.H1ComplDirichletToLp q (L (v t))))] with y hy
      rw [hy, Pi.smul_apply, smul_eq_mul]
      ring)

private theorem abs_integral_mul_chart_source_dual_dirichletNirenbergTest_le
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (φ : C^∞⟮I_hs, M; ℝ⟯) (v : Lp (Elliptic.WithBoundary.H1ComplDirichlet q) 2 μ)
    (f : Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (β : Lp (Elliptic.WithBoundary.H1ComplDirichlet q →L[ℝ] ℝ) 2 μ)
    (hβ : ∀ z : Lp (Elliptic.WithBoundary.H1ComplDirichlet q) 2 μ,
      (∫ t, β t (z t) ∂μ) = ∫ t, (∫ y in Ω, f (t, y) * Elliptic.WithBoundary.H1ComplDirichletToLp q (z t)
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm y))) ∂μ)
    {η : EuStd → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηb : ∀ x, |η x| ≤ 1) (k : Fin (Module.finrank ℝ EuN)) {N : ℝ}
    (hηd : ∀ x, |fderiv ℝ η x (EuclideanSpace.single k 1)| ≤ N)
    {ε : ℝ} (hε : 0 < ε) (h : ℝ) (hroom : Metric.cthickening |h| (tsupport η) ⊆ Ω)
    {ζ : Z → ℝ} (hζ : MemLp ζ ∞ μ) (hζpos : ∀ᵐ t ∂μ, 0 ≤ ζ t) :
    let x := fun z => (extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)
    let U := fun t z => Elliptic.WithBoundary.H1ComplDirichletToLp q (v t) (x z)
    |∫ t, ζ t * β t (Elliptic.WithBoundary.smoothMulH1ComplDirichlet q φ
      (Elliptic.WithBoundary.dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hroom (v t))) ∂μ| ≤
      ε * (∫ t, ζ t * (∫ z, (η z * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
        (Elliptic.WithBoundary.dirichletLocalWeakPartialLp q α hΩ hΩc hΩs k (v t)) z)^2) ∂μ) +
      (2 * ε)⁻¹ * (Elliptic.Regularity.SmoothScalar.phiSupBound φ)^2 * (∫ t, ζ t * (∫ z in Ω, (f (t, z))^2) ∂μ) +
      4 * ε * N ^ 2 * (∫ t, ζ t * (∫ z in tsupport η, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (U t) z)^2) ∂μ) := by
  intro x U
  let L := (Elliptic.WithBoundary.smoothMulH1ComplDirichlet q φ).comp
    (Elliptic.WithBoundary.dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hroom)
  have hp := integral_mul_chart_source_dual_comp_eq q α hΩ hΩc hΩs f β hβ L v hζ
  dsimp only [L, ContinuousLinearMap.comp_apply] at hp
  rw [hp]
  exact Elliptic.WithBoundary.abs_integral_mul_integral_mul_smoothMul_dirichletNirenbergTest_le
    q α hΩ hΩc hΩs φ v f hη hηc hηb k hηd hε h hroom hζ hζpos

private theorem exists_abs_integral_mul_chart_source_dual_dirichletNirenbergTest_sum_le
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (φ : C^∞⟮I_hs, M; ℝ⟯)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηb : ∀ x, |η x| ≤ 1) (hηs : tsupport η ⊆ Ω)
    {N lam : ℝ} (hηd : ∀ k x, |fderiv ℝ η x (EuclideanSpace.single k 1)| ≤ N)
    (hlam : 0 < lam) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ Metric.cthickening δ (tsupport η) ⊆ Ω ∧
      ∀ (v : Lp (Elliptic.WithBoundary.H1ComplDirichlet q) 2 μ) (f : Lp ℝ 2 (μ.prod (volume.restrict Ω)))
        (β : Lp (Elliptic.WithBoundary.H1ComplDirichlet q →L[ℝ] ℝ) 2 μ),
      (∀ z : Lp (Elliptic.WithBoundary.H1ComplDirichlet q) 2 μ,
        (∫ t, β t (z t) ∂μ) = ∫ t, (∫ y in Ω, f (t, y) * Elliptic.WithBoundary.H1ComplDirichletToLp q (z t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm y))) ∂μ) →
      ∀ (k : Fin (Module.finrank ℝ EuN)) (h : ℝ), |h| ≤ δ →
        ∀ ζ : Z → ℝ, MemLp ζ ∞ μ → (∀ᵐ t ∂μ, 0 ≤ ζ t) →
      ∀ hroom : Metric.cthickening |h| (tsupport η) ⊆ Ω,
      |∫ t, ζ t * β t (Elliptic.WithBoundary.smoothMulH1ComplDirichlet q φ
        (Elliptic.WithBoundary.dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hroom (v t))) ∂μ| ≤
        lam / 4 * (∫ t, ζ t * (∑ i, ∫ z, (η z * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (Elliptic.WithBoundary.dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t)) z)^2) ∂μ) +
        (2 / lam) * (Elliptic.Regularity.SmoothScalar.phiSupBound φ)^2 * (∫ t, ζ t * (∫ z in Ω, (f (t, z))^2) ∂μ) +
        lam * N ^ 2 * C * (∫ t, ζ t * ‖v t‖^2 ∂μ) := by
  obtain ⟨δ, hδ, C, hC, hroom, hbound⟩ :=
    Elliptic.WithBoundary.exists_integral_sq_weakPartial_diffQuot_chartInverse_le q α hΩ hΩc hΩs hηc hηs
  refine ⟨δ, C, hδ, hC, hroom, ?_⟩
  intro v f β hβ k h hh ζ hζ hζpos hroomh
  let x := fun z => (extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)
  let U := fun t z => Elliptic.WithBoundary.H1ComplDirichletToLp q (v t) (x z)
  let Ei := fun i t => ∫ z, (η z * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
    (Elliptic.WithBoundary.dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t)) z)^2
  let R := fun t => ∫ z in tsupport η, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (U t) z)^2
  have hEi (i) : Integrable (Ei i) μ :=
    DifferentialGeometry.Analysis.Sobolev.integrable_integral_sq_cutoff_diffQuot_comp
      hΩ.measurableSet (hη.continuous.memLp_of_hasCompactSupport hηc) k h
        ((Metric.cthickening_mono hh _).trans hroom)
        (Elliptic.WithBoundary.dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i) (Lp.memLp v)
  have hsum : Integrable (fun t => ∑ i, Ei i t) μ := integrable_finsetSum _ (fun i _ => hEi i)
  have hsingle : (∫ t, ζ t * Ei k t ∂μ) ≤ ∫ t, ζ t * (∑ i, Ei i t) ∂μ := by
    apply integral_mono_ae ((hEi k).mul_of_top_right hζ) (hsum.mul_of_top_right hζ)
    filter_upwards [hζpos] with t ht
    apply mul_le_mul_of_nonneg_left _ ht
    exact Finset.single_le_sum (f := fun i => Ei i t) (fun i _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ k)
  have hRbound (t) : R t ≤ C * ‖v t‖^2 := by
    have hb := hbound k h hh (v t)
    have hnonneg : 0 ≤ ∑ i, ∫ z in tsupport η,
        (Elliptic.WithBoundary.dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t) z)^2 :=
      Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
    exact (le_add_of_nonneg_left hnonneg).trans hb
  have hRmeas : AEStronglyMeasurable R μ := by
    have hK := (isClosed_tsupport η).measurableSet
    let A := (chartRestrictionLp q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) 2).comp (Elliptic.WithBoundary.H1ComplDirichletToLp q)
    have hi := DifferentialGeometry.Analysis.Sobolev.integrable_integral_sq_diffQuot_on_comp
      hΩ.measurableSet hK k h ((Metric.cthickening_mono hh _).trans hroom) A (Lp.memLp v)
    apply hi.aestronglyMeasurable.congr
    filter_upwards [] with t
    apply integral_congr_ae
    apply (DifferentialGeometry.Analysis.Sobolev.diffQuot_congr_ae_on hΩ.measurableSet hK k h
      ((Metric.cthickening_mono hh _).trans hroom)
      (chartRestrictionLp_coeFn q α hΩ.measurableSet hΩc
        (hΩs.trans (image_mono interior_subset)) 2 (Elliptic.WithBoundary.H1ComplDirichletToLp q (v t)))).fun_comp (· ^ 2)
  have hRint : Integrable R μ := ((Lp.memLp v).norm.integrable_sq.const_mul C).mono'
    hRmeas (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      exact hRbound t)
  have hRI := integral_mono_ae (hRint.mul_of_top_right hζ)
    (((Lp.memLp v).norm.integrable_sq.mul_of_top_right hζ).const_mul C) (by
      filter_upwards [hζpos] with t ht
      change ζ t * R t ≤ C * (ζ t * ‖v t‖^2)
      simpa only [mul_left_comm (ζ t) C] using mul_le_mul_of_nonneg_left (hRbound t) ht)
  rw [integral_const_mul] at hRI
  have hs := abs_integral_mul_chart_source_dual_dirichletNirenbergTest_le
    q α hΩ hΩc hΩs φ v f β hβ hη hηc hηb k (hηd k)
      (show 0 < lam / 4 by positivity) h ((Metric.cthickening_mono hh _).trans hroom) hζ hζpos
  have hcoeff : (2 * (lam / 4))⁻¹ = 2 / lam := by field_simp; norm_num
  rw [hcoeff] at hs
  dsimp only [Ei, R, U, x, Pi.mul_apply] at hsingle hRI hs
  have hm := mul_le_mul_of_nonneg_left hsingle (show 0 ≤ lam / 4 by positivity)
  have hr := mul_le_mul_of_nonneg_left hRI (show 0 ≤ lam * N ^ 2 by positivity)
  exact DifferentialGeometry.Analysis.Parabolic.Dirichlet.source_bound_algebra
    lam N C _ _ _ _ _ _ hs hm hr

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Analysis.Elliptic.WithBoundary
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.Energy
open DifferentialGeometry.Analysis.Integration.Measure

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]
local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

theorem exists_local_dirichlet_nirenberg_time_energy_bound
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric)
    {a b : ℝ} (hab : a ≤ b) (hreg : Icc a b ⊆ D.regular)
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (φ : C^∞⟮I_hs, M; ℝ⟯)
    (hφ : ∀ z ∈ Ω, densityOnEuclid q α z *
      φ ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)) = 1)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ω) (hηb : ∀ z, |η z| ≤ 1)
    {lam : ℝ} (hlam : 0 < lam)
    (hcoer : ∀ t ∈ Icc a b, ∀ y ∈ Ω, ∀ ξ : Fin (Module.finrank ℝ EuN) → ℝ,
      lam * ∑ i, (ξ i)^2 ≤ ∑ i, ∑ j, invGramOnEuclid (G.metric t) α i j y * ξ i * ξ j) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ Metric.cthickening δ (tsupport η) ⊆ Ω ∧
      ∀ (v : Lp (H1ComplDirichlet q) 2 (volume.restrict (Icc a b)))
        (f : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
        (ℓ β : Lp (H1ComplDirichlet q →L[ℝ] ℝ) 2 (volume.restrict (Icc a b)))
        (w : timeH1 (H1ComplDirichlet q →L[ℝ] ℝ) (b - a)),
      (∀ᵐ s ∂timeMeasure (b - a), ∀ z,
        w.toFun s z = inner ℝ (H1ComplDirichletToLp q (v (a + s))) (H1ComplDirichletToLp q z)) →
      (w.deriv =ᵐ[timeMeasure (b - a)] fun s => ℓ (a + s)) →
      (∀ z : Lp (H1ComplDirichlet q) 2 (volume.restrict (Icc a b)),
        (∫ t in Icc a b, ℓ t (z t)) = (∫ t in Icc a b, β t (z t)) -
          ∫ t in Icc a b, (∑ i, ∑ j, ∫ y in Ω,
            dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t) y *
              (densityOnEuclid q α y * invGramOnEuclid (G.metric t) α i j y) *
              dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j (z t) y)) →
      (∀ z : Lp (H1ComplDirichlet q) 2 (volume.restrict (Icc a b)),
        (∫ t in Icc a b, β t (z t)) = ∫ t in Icc a b, (∫ y in Ω,
          f (t,y) * H1ComplDirichletToLp q (z t)
            ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm y)))) →
      ∀ k h, |h| ≤ δ → ∀ (ζ : ℝ → ℝ) (K : ℝ≥0), ContDiff ℝ 1 ζ → MemLp ζ ∞ volume →
        (∀ᵐ t ∂volume, 0 ≤ ζ t) → LipschitzWith K ζ → ζ 0 = 0 → ζ (b - a) = 0 →
        (∫ t in Icc a b, ζ (t - a) * (∑ i, ∫ z, (η z * Sobolev.diffQuot k h
          (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t)) z)^2)) ≤
          C * ((K:ℝ) * (∫ t in Icc a b, ‖v t‖^2) +
            (∫ t in Icc a b, ζ (t - a) * ‖v t‖^2) +
            (∫ t in Icc a b, ζ (t - a) * (∫ z in Ω, (f (t,z))^2))) := by
  let μ := volume.restrict (Icc a b)
  have he₀ := exists_local_dirichlet_nirenberg_lower_bound
    hG isCompact_Icc hreg q α hΩ hΩc hΩs φ hφ hη hηc hηs hηb hlam hcoer
  obtain ⟨δ₀, hδ₀, C₀, hC₀, hroom₀, hc₀⟩ := he₀
  have he₁ := exists_cutoff_diffQuot_integral_le q α hΩ hΩc hΩs hη.continuous hηc hηs hηb
  obtain ⟨δ₁, hδ₁, C₁, hC₁, hroom₁, hc₁⟩ := he₁
  obtain ⟨N, hN⟩ := (hηc.fderiv ℝ).exists_bound_of_continuous (hη.continuous_fderiv (by simp))
  have hNbound k z : |fderiv ℝ η z (EuclideanSpace.single k 1)| ≤ N := by
    calc
      _ = ‖fderiv ℝ η z (EuclideanSpace.single k 1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ η z‖ * ‖EuclideanSpace.single k (1:ℝ)‖ := (fderiv ℝ η z).le_opNorm _
      _ = ‖fderiv ℝ η z‖ := by rw [PiLp.norm_single, norm_one, mul_one]
      _ ≤ N := hN z
  have he₂ := exists_abs_integral_mul_chart_source_dual_dirichletNirenbergTest_sum_le
    (μ := μ) q α hΩ hΩc hΩs φ hη hηc hηb hηs hNbound hlam
  obtain ⟨δ₂, C₂, hδ₂, hC₂, hroom₂, hc₂⟩ := he₂
  let δ := min δ₀ (min δ₁ δ₂)
  let Cf := (2 / lam) * (Regularity.SmoothScalar.phiSupBound φ)^2
  let Cr := lam * N ^ 2 * C₂
  let C := (4 / lam) * max (3 / 2 * C₁) (max (C₀ + Cr) Cf)
  have hCr : 0 ≤ Cr := by dsimp only [Cr]; positivity
  have hCf : 0 ≤ Cf := by dsimp only [Cf]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hd0 : δ ≤ δ₀ := min_le_left _ _
  have hd1 : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hd2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hroom : Metric.cthickening δ (tsupport η) ⊆ Ω := (Metric.cthickening_mono hd0 _).trans hroom₀
  refine ⟨δ, lt_min hδ₀ (lt_min hδ₁ hδ₂), C, hC, hroom, ?_⟩
  intro v f ℓ β w hwmass hwderiv hpair hsource k h hh ζ K hζsmooth hζ hζpos hζlip hζ0 hζb
  have hh0 := hh.trans hd0
  have hh1 := hh.trans hd1
  have hh2 := hh.trans hd2
  have hroomh := (Metric.cthickening_mono hh _).trans hroom
  let L := (smoothMulH1ComplDirichlet q φ).comp
    (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hroomh)
  let J := H1ComplDirichletToLp q
  let B := (innerSL ℝ).bilinearComp J J
  have hmass : w.toFun =ᵐ[timeMeasure (b - a)] fun s => B (v (a + s)) := by
    filter_upwards [hwmass] with s hs
    ext z
    exact hs z
  have hφ' : ∀ z ∈ Metric.cthickening |h| (tsupport η),
      Chart.chartDensity (I := I_hs) q α ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)) *
        φ ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)) = 1 := by
    intro z hz
    exact hφ z (hroomh hz)
  obtain ⟨hsymm, hpos, hval⟩ := dirichletNirenbergTest_symmetric_nonpos_of_mul_chartDensity
    q α hΩ hΩc hΩs hη hηc φ k h hroomh hφ'
  have hBL : (-(B.bilinearComp (ContinuousLinearMap.id ℝ (H1ComplDirichlet q)) L)).flip =
      -(B.bilinearComp (ContinuousLinearMap.id ℝ (H1ComplDirichlet q)) L) := by
    have heq : -(B.bilinearComp (ContinuousLinearMap.id ℝ (H1ComplDirichlet q)) L) =
        -(innerSL ℝ).bilinearComp J (J.comp L) := by ext x z; rfl
    rw [heq]
    exact hsymm
  have hBLpos (x : H1ComplDirichlet q) : 0 ≤ -(B x (L x)) := hpos x
  have hmassbound (x : H1ComplDirichlet q) : -(B x (L x)) ≤ C₁ * ‖x‖^2 := by
    have heq : -(B x (L x)) = ∫ z, (η z * Sobolev.diffQuot k h
        (fun z => H1ComplDirichletToLp q x
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) z)^2 := by
      change (-(innerSL ℝ).bilinearComp J (J.comp L)) x x = _
      rw [hval x x]
      apply integral_congr_ae
      filter_upwards [] with z
      ring
    rw [heq]
    exact hc₁ k h hh1 x
  have hexF := exists_local_dirichlet_bilinear_form_family q hG isCompact_Icc hreg α hΩ hΩc hΩs
  obtain ⟨F, hFspec, hFm, CF, _, hCF⟩ := hexF
  have hF (t) (x z : H1ComplDirichlet q) : F t x z = ∑ i, ∑ j, ∫ y in Ω,
      dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i x y *
        (densityOnEuclid q α y * invGramOnEuclid (G.metric t) α i j y) *
        dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j z y := hFspec t x z
  have hpairF (z : Lp (H1ComplDirichlet q) 2 μ) :
      (∫ t, ℓ t (z t) ∂μ) = (∫ t, β t (z t) ∂μ) - ∫ t, F t (v t) (z t) ∂μ := by
    simpa only [hF] using hpair z
  let Ei := fun i t => ∫ z, (η z * Sobolev.diffQuot k h
    (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t)) z)^2
  let E := fun t => ∑ i, Ei i t
  have hEi (i) : Integrable (Ei i) μ :=
    Sobolev.integrable_integral_sq_cutoff_diffQuot_comp hΩ.measurableSet
      (hη.continuous.memLp_of_hasCompactSupport hηc) k h hroomh
      (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i) (Lp.memLp v)
  have hEI : Integrable E μ := integrable_finsetSum _ (fun i _ => hEi i)
  have hcoercF : ∀ᵐ t ∂μ, lam / 2 * E t ≤ -(F t (v t) (L (v t))) + C₀ * ‖v t‖^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa only [E, Ei, hF, L, ContinuousLinearMap.comp_apply] using hc₀ t ht k h hh0 (v t)
  have hshift : MeasurePreserving (fun t : ℝ => t - a) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-a)
  have hχ : MemLp (fun t => ζ (t - a)) ∞ μ := (hζ.comp_measurePreserving hshift).restrict _
  have hχpos : ∀ᵐ t ∂μ, 0 ≤ ζ (t - a) :=
    (hshift.quasiMeasurePreserving.ae hζpos).filter_mono (ae_mono Measure.restrict_le_self)
  have hs := hc₂ v f β hsource k h hh2 (fun t => ζ (t - a)) hχ hχpos hroomh
  have he := integral_energy_le_of_coercivity hab rfl F hFm hCF B v ℓ β w hmass hwderiv
    hpairF L hBL hBLpos hζsmooth hζ hζpos hζlip hζ0 hζb hEI hlam hcoercF hmassbound hs
  let A := (K:ℝ) * (∫ t, ‖v t‖^2 ∂μ)
  let U := ∫ t, ζ (t - a) * ‖v t‖^2 ∂μ
  let P := ∫ t, ζ (t - a) * (∫ z in Ω, (f (t,z))^2) ∂μ
  have hA : 0 ≤ A := mul_nonneg K.coe_nonneg (integral_nonneg fun _ => sq_nonneg _)
  have hU : 0 ≤ U := integral_nonneg_of_ae (hχpos.mono fun t ht => mul_nonneg ht (sq_nonneg _))
  have hP : 0 ≤ P := integral_nonneg_of_ae
    (hχpos.mono fun t ht => mul_nonneg ht (integral_nonneg fun _ => sq_nonneg _))
  apply he.trans
  exact energy_coefficients_le_max lam (K : ℝ) C₀ C₁ Cf Cr
    (∫ t, ‖v t‖^2 ∂μ) U P hlam hA hU hP

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

import DifferentialGeometry.Analysis.Calculus.Cutoff.Ball
import DifferentialGeometry.Analysis.Integration.Lp.AffineDilation
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Affine
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Classical
import DifferentialGeometry.Analysis.Sobolev.Euclidean.ZeroTrace.Composition
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Localization
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.MultiplyQuantK
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Density
import DifferentialGeometry.External.DeGiorgi.PositivePart

section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem memW01p_ball_of_global_memW1pWitness_of_zero_outside_closedBall_posdim
    {f : E → ℝ} (hf : MemW1pWitness 2 f Set.univ)
    (c : E) {R : ℝ} (hR : 0 < R)
    (hzero : ∀ x, x ∉ Metric.closedBall c R → f x = 0) :
    MemW01p 2 f (Metric.ball c R) := by
  let rn (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + 1)
  have hrn (n : ℕ) : 1 < rn n := by
    dsimp only [rn]
    have h : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    linarith
  have hrn0 (n : ℕ) : 0 < rn n := zero_lt_one.trans (hrn n)
  have hrn2 (n : ℕ) : rn n ≤ 2 := by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by have h := Nat.cast_nonneg (α := ℝ) n; linarith
    have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hn
    dsimp only [rn]
    norm_num only [div_one] at hinv
    linarith
  have hrlim : Tendsto rn atTop (𝓝 1) := by
    simpa only [rn, add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
  let S (n : ℕ) (x : E) := (1 - rn n) • c + rn n • x
  let fn (n : ℕ) (x : E) := f (S n x)
  let hnGlobal (n : ℕ) : MemW1pWitness 2 (fn n) Set.univ := by
    simpa only [preimage_univ] using hf.compAddSmul ((1 - rn n) • c) (hrn0 n).ne'
  let hn (n : ℕ) : MemW1pWitness 2 (fn n) (Metric.ball c R) :=
    MemW1pWitness.restrict Metric.isOpen_ball (subset_univ _) (hnGlobal n)
  have hSsub (n : ℕ) (x : E) : S n x - c = rn n • (x - c) := by
    dsimp only [S]
    module
  have hfnSupport (n : ℕ) : tsupport (fn n) ⊆ Metric.closedBall c (R / rn n) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    have hS : S n x ∈ Metric.closedBall c R := by
      by_contra h
      exact hx (hzero (S n x) h)
    rw [Metric.mem_closedBall, dist_eq_norm] at hS ⊢
    rw [hSsub n x, norm_smul, Real.norm_of_nonneg (hrn0 n).le] at hS
    exact (le_div_iff₀ (hrn0 n)).mpr (by simpa only [mul_comm] using hS)
  have hfnCompact (n : ℕ) : HasCompactSupport (fn n) :=
    (isCompact_closedBall c (R / rn n)).of_isClosed_subset (isClosed_tsupport _) (hfnSupport n)
  have hfnInside (n : ℕ) : tsupport (fn n) ⊆ Metric.ball c R :=
    (hfnSupport n).trans (Metric.closedBall_subset_ball (div_lt_self hR (hrn n)))
  have hfnW0 (n : ℕ) : MemW01p 2 (fn n) (Metric.ball c R) := by
    simpa only [ENNReal.ofReal_ofNat] using memW01p_of_memW1p_of_tsupport_subset
      Metric.isOpen_ball (by norm_num : (1 : ℝ) < 2)
      (by simpa only [ENNReal.ofReal_ofNat] using (hn n).memW1p) (hfnCompact n) (hfnInside n)
  have hfLp : MemLp f 2 volume := by simpa only [Measure.restrict_univ] using hf.memLp
  have hGLp : MemLp hf.weakGrad 2 volume := by
    simpa only [Measure.restrict_univ] using hf.weakGrad_memLp
  have hgradBound (n : ℕ) : ‖gradLpOfWitness (hn n)‖ ≤
      2 * (eLpNorm hf.weakGrad 2 volume).toReal := by
    rw [gradLpOfWitness, Lp.norm_toLp]
    change (eLpNorm (fun x => rn n • hf.weakGrad (S n x)) 2
      (volume.restrict (Metric.ball c R))).toReal ≤ _
    have hb : eLpNorm (fun x => rn n • hf.weakGrad (S n x)) 2
        (volume.restrict (Metric.ball c R)) ≤
          ENNReal.ofReal 2 * eLpNorm hf.weakGrad 2 volume := by
      calc
        _ ≤ eLpNorm (fun x => rn n • hf.weakGrad (S n x)) 2 volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
        _ ≤ ENNReal.ofReal (rn n) * eLpNorm (fun x => hf.weakGrad (S n x)) 2 volume := by
          simpa only [Pi.smul_def, Real.enorm_eq_ofReal (hrn0 n).le] using
            eLpNorm_const_smul_le (c := rn n)
              (f := fun x => hf.weakGrad (S n x)) (p := 2) (μ := volume)
        _ ≤ ENNReal.ofReal 2 * eLpNorm hf.weakGrad 2 volume :=
          mul_le_mul (ENNReal.ofReal_le_ofReal (hrn2 n))
            (eLpNorm_comp_add_smul_le_of_one_le hGLp ((1 - rn n) • c) (hrn n).le) zero_le zero_le
    have hfinite : ENNReal.ofReal 2 * eLpNorm hf.weakGrad 2 volume ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGLp.eLpNorm_lt_top.ne
    have h := ENNReal.toReal_mono hfinite hb
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] using h
  have hbound (n : ℕ) :
      ‖gradLpOfWitness (Classical.choose (hfnW0 n).2)‖ ≤
        2 * (eLpNorm hf.weakGrad 2 volume).toReal := by
    have hae := MemW1pWitness.ae_eq Metric.isOpen_ball (Classical.choose (hfnW0 n).2) (hn n)
    have heq : gradLpOfWitness (Classical.choose (hfnW0 n).2) = gradLpOfWitness (hn n) := by
      apply Lp.ext
      exact (Classical.choose (hfnW0 n).2).weakGrad_memLp.coeFn_toLp.trans
        (hae.trans (hn n).weakGrad_memLp.coeFn_toLp.symm)
    rw [heq]
    exact hgradBound n
  have hlim : Tendsto (fun n => eLpNorm (fun x => fn n x - f x) 2
      (volume.restrict (Metric.ball c R))) atTop (𝓝 0) :=
    tendsto_eLpNorm_comp_add_smul_sub_on_ball hfLp c R (fun n => (hrn n).le) hrlim
  open DifferentialGeometry.Analysis.Sobolev.Euclidean in
  exact (exists_weakly_convergent_gradients_of_tendsto_eLpNorm
    Metric.isOpen_ball hfnW0 (hfLp.restrict _) hbound hlim).1

private theorem memW01p_posPart_of_nonpos_outside_compact_bounded
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {u : E → ℝ} (hu : MemW1pWitness 2 u Ω)
    {K : Set E} (hK : IsCompact K) (hKO : K ⊆ Ω)
    (hzero : ∀ x, x ∉ K → u x ≤ 0) :
    MemW01p 2 (fun x => max (u x) 0) Ω := by
  classical
  obtain ⟨δ, χ, hδ, hcth, hχsmooth, hχcompact, hχrange, hχone, hχsub⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood
      hK hΩ hKO
  obtain ⟨C, hC, hχbound⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport hχsmooth hχcompact 1
  have hχ_bound : ∀ x ∈ Ω, ‖χ x‖ ≤ C := by
    intro x _
    simpa only [norm_iteratedFDeriv_zero] using hχbound x 0 (by norm_num)
  have hχ_grad_bound : ∀ x ∈ Ω, ‖fderiv ℝ χ x‖ ≤ C := by
    intro x _
    simpa only [norm_iteratedFDeriv_one] using hχbound x 1 (by norm_num)
  let g : E → ℝ := fun x => χ x * u x
  have hχ_bound_global : ∀ x, |χ x| ≤ 1 := by
    intro x
    have hx := hχrange ⟨x, rfl⟩
    rw [abs_of_nonneg hx.1]
    exact hx.2
  have hgWit : MemW1pWitness 2 g Ω := by
    simpa only [g] using
      hu.mulSmoothBoundedP (p := (2 : ℝ≥0∞)) (by norm_num) hΩ hχsmooth
        zero_le_one hC hχ_bound_global (fun x => by
          simpa only [norm_iteratedFDeriv_one] using hχbound x 1 (by norm_num))
  have hgW : MemW1p 2 g Ω := hgWit.memW1p
  have hg_compact : HasCompactSupport g := by
    change HasCompactSupport (fun x => χ x * u x)
    exact hχcompact.mul_right
  have hg_sub : tsupport g ⊆ Ω := by
    simpa only [g] using tsupport_mul_subset_left.trans hχsub
  have hg01 : MemW01p 2 g Ω := by
    simpa only [g, ENNReal.ofReal_ofNat] using
      memW01p_of_memW1p_of_tsupport_subset hΩ (p := 2) (by norm_num)
        (by simpa only [ENNReal.ofReal_ofNat] using hgW) hg_compact hg_sub
  obtain ⟨hwg, φ, hφs, hφc, hφΩ, hφf, hφg⟩ :=
    DeGiorgi.smoothApproxData_of_memW01p hg01
  let _ : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  have hpos : MemW1pWitness 2 (fun x => max (g x) 0) Ω :=
    hwg.posPart hΩ ⟨φ, (fun n => (hφs n).of_le (by simp)), hφc, hφf, hφg⟩
  have hsupport : Function.support (fun x => max (g x) 0) ⊆ Function.support g := by
    intro x hx
    by_contra hxg
    have hgx : g x = 0 := by
      by_contra h
      exact hxg h
    exact hx (by simp only [hgx, max_self])
  have hpos_compact : HasCompactSupport (fun x => max (g x) 0) :=
    hg_compact.mono hsupport
  have hpos_sub : tsupport (fun x => max (g x) 0) ⊆ Ω :=
    (closure_mono hsupport).trans hg_sub
  have hpos01 : MemW01p 2 (fun x => max (g x) 0) Ω := by
    simpa only [ENNReal.ofReal_ofNat] using
      memW01p_of_memW1p_of_tsupport_subset hΩ (p := 2) (by norm_num)
        (by simpa only [ENNReal.ofReal_ofNat] using hpos.memW1p) hpos_compact hpos_sub
  refine hpos01.congr ?_
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  by_cases hxcth : x ∈ Metric.cthickening δ K
  · have hχx : χ x = 1 := hχone x hxcth
    simp only [g, hχx, one_mul]
  · have hxK : x ∉ K := fun h => hxcth (Metric.self_subset_cthickening K h)
    have hux : u x ≤ 0 := hzero x hxK
    have hχnn : 0 ≤ χ x := (hχrange ⟨x, rfl⟩).1
    have hχu : χ x * u x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hχnn hux
    simp only [g, max_eq_right hux, max_eq_right hχu]

omit [NeZero d] in
theorem memW01p_ball_of_global_memW1pWitness_of_zero_outside_closedBall
    {f : E → ℝ} (hf : MemW1pWitness 2 f Set.univ)
    (c : E) {R : ℝ} (hR : 0 < R)
    (hzero : ∀ x, x ∉ Metric.closedBall c R → f x = 0) :
    MemW01p 2 f (Metric.ball c R) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have heq : f = fun _ => f 0 := funext fun x => congrArg f (Subsingleton.elim x 0)
    have hfc : ContDiff ℝ (⊤ : ℕ∞) f := by rw [heq]; exact contDiff_const
    have hcomp : HasCompactSupport f :=
      isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)
    have hsub : tsupport f ⊆ Metric.ball c R := by
      intro x _
      simpa only [Subsingleton.elim x c] using Metric.mem_ball_self hR
    let hfb : MemW1pWitness 2 f (Metric.ball c R) :=
      hf.restrict Metric.isOpen_ball (subset_univ _)
    refine ⟨hfb.memW1p, hfb, fun _ => f, fun _ => hfc, fun _ => hcomp, fun _ => hsub, ?_, ?_⟩
    · simpa only [sub_self, eLpNorm_fun_zero, Pi.zero_def] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
    · exact fun i => Fin.elim0 i
  · let _ : NeZero d := ⟨hd.ne'⟩
    exact memW01p_ball_of_global_memW1pWitness_of_zero_outside_closedBall_posdim hf c hR hzero

end DeGiorgi

end

end

section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace DeGiorgi
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem memW01p_posPart_of_nonpos_outside_compact
    {Ω : Set V} (hΩ : IsOpen Ω)
    {u : V → ℝ} (hu : MemW1pWitness 2 u Ω)
    {K : Set V} (hK : IsCompact K) (hKO : K ⊆ Ω)
    (hzero : ∀ x, x ∉ K → u x ≤ 0) :
    MemW01p 2 (fun x => max (u x) 0) Ω := by
  classical
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : V)
  let U : Set V := Ω ∩ Metric.ball 0 (R + 1)
  have hUopen : IsOpen U := hΩ.inter Metric.isOpen_ball
  have hUbdd : Bornology.IsBounded U :=
    Metric.isBounded_ball.subset Set.inter_subset_right
  have hKU : K ⊆ U := fun x hx =>
    ⟨hKO hx, Metric.closedBall_subset_ball (by linarith) (hKR hx)⟩
  have huU : MemW1pWitness 2 u U := hu.restrict hUopen Set.inter_subset_left
  have hposU : MemW01p 2 (fun x => max (u x) 0) U :=
    memW01p_posPart_of_nonpos_outside_compact_bounded hUopen hUbdd huU hK hKU hzero
  let v : V → ℝ := fun x => max (u x) 0
  have hvzero : ∀ x, x ∉ K → v x = 0 := by
    intro x hx
    dsimp only [v]
    exact max_eq_right (hzero x hx)
  have hvsupp : tsupport v ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hxK
    exact hx (hvzero x hxK)
  have hvcompact : HasCompactSupport v :=
    hK.of_isClosed_subset (isClosed_tsupport v) hvsupp
  have hvsuppU : tsupport v ⊆ U := hvsupp.trans hKU
  obtain ⟨_, hwU, φ, hφs, hφc, hφU, hφf, hφg⟩ := hposU
  let hwUniv : MemW1pWitness 2 v Set.univ :=
    hwU.extendOfCompactSupport (p := (2 : ℝ≥0∞)) (by norm_num) hUopen hvcompact hvsuppU
  let hwΩ : MemW1pWitness 2 v Ω := hwUniv.restrict hΩ (Set.subset_univ Ω)
  have hwUniv_grad : hwUniv.weakGrad = U.indicator hwU.weakGrad := by
    dsimp only [hwUniv]
    exact MemW1pWitness.extendOfCompactSupport_weakGrad (p := (2 : ℝ≥0∞))
      (by norm_num) hUopen hwU hvcompact hvsuppU
  have hwΩ_grad_eq : hwΩ.weakGrad = U.indicator hwU.weakGrad := by
    dsimp only [hwΩ]
    exact hwUniv_grad
  have hwΩ_grad (x : V) (hx : x ∉ U) (i : Fin d) : hwΩ.weakGrad x i = 0 := by
    rw [hwΩ_grad_eq]
    rw [Set.indicator_of_notMem hx]
    rfl
  have hnorm_eq (f : V → ℝ) (hsub : Function.support f ⊆ U) :
      eLpNorm f 2 (volume.restrict Ω) = eLpNorm f 2 (volume.restrict U) := by
    have hUeq : eLpNorm f 2 (volume.restrict U) = eLpNorm f 2 volume := by
      rw [← MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict hUopen.measurableSet,
        Set.indicator_eq_self.mpr hsub]
    have hΩeq : eLpNorm f 2 (volume.restrict Ω) = eLpNorm f 2 volume := by
      rw [← MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet,
        Set.indicator_eq_self.mpr (hsub.trans Set.inter_subset_left)]
    rw [hΩeq, hUeq]
  have hsupp_diff (n : ℕ) : Function.support (fun x => φ n x - v x) ⊆ U := by
    intro x hx
    by_contra hxU
    have hφ0 : φ n x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hxU (hφU n h))
    have hv0 : v x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hxU (hvsuppU h))
    exact hx (by simp only [hφ0, hv0, sub_self])
  have hsupp_diff_grad (n : ℕ) (i : Fin d) :
      Function.support (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) -
        hwΩ.weakGrad x i) ⊆ U := by
    intro x hx
    by_contra hxU
    have hcompl : IsOpen ((tsupport (φ n))ᶜ) := (isClosed_tsupport _).isOpen_compl
    have hdf : fderiv ℝ (φ n) x = fderiv ℝ (fun _ : V => (0 : ℝ)) x := by
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [hcompl.mem_nhds (fun h => hxU (hφU n h))] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hφ0 : (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) = 0 := by
      rw [hdf]
      simp
    have hw0 : hwΩ.weakGrad x i = 0 := hwΩ_grad x hxU i
    exact hx (by simp only [hφ0, hw0, sub_self])
  refine ⟨hwΩ.memW1p, hwΩ, φ, hφs, hφc, (fun n => (hφU n).trans Set.inter_subset_left), ?_, ?_⟩
  · have hφf' : Tendsto (fun n => eLpNorm (fun x => φ n x - v x) 2
        (volume.restrict Ω)) atTop (nhds 0) := by
      apply Tendsto.congr' _ hφf
      exact Eventually.of_forall (fun n => (hnorm_eq (fun x => φ n x - v x) (hsupp_diff n)).symm)
    simpa only [v] using hφf' 
  · intro i
    have hgrad_ae (n : ℕ) :
        (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hwΩ.weakGrad x i)
          =ᵐ[volume.restrict U]
        (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hwU.weakGrad x i) := by
      filter_upwards [MeasureTheory.ae_restrict_mem hUopen.measurableSet] with x hx
      have hw : hwΩ.weakGrad x = hwU.weakGrad x := by
        rw [hwΩ_grad_eq]
        exact Set.indicator_of_mem hx (hwU.weakGrad)
      rw [hw]
    have hφg' : Tendsto (fun n => eLpNorm
        (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hwΩ.weakGrad x i)
        2 (volume.restrict U)) atTop (nhds 0) := by
      apply Tendsto.congr' _ (hφg i)
      exact Eventually.of_forall (fun n => eLpNorm_congr_ae (hgrad_ae n).symm)
    simpa only [(hnorm_eq _ (hsupp_diff_grad _ i)).symm] using hφg' 



theorem memW01p_pos_part_of_nonpos_outside_closedBall
    {f : V → ℝ} (hf : ContDiff ℝ 1 f) (c : V) {R : ℝ} (hR : 0 < R)
    (hzero : ∀ x, x ∉ Metric.closedBall c R → f x ≤ 0) :
    MemW01p 2 (fun x => max (f x) 0) (Metric.ball c R) := by
  obtain ⟨hw, _⟩ := exists_memW1pWitness_of_contDiffOn_closedBall isOpen_univ hf.contDiffOn
    (subset_univ (Metric.closedBall c (R + 2))) 2
  have hgen : MemW01p 2 (fun x => max (f x) 0) (Metric.ball c (R + 2)) :=
    memW01p_posPart_of_nonpos_outside_compact Metric.isOpen_ball (u := f)
      hw (isCompact_closedBall c R) (Metric.closedBall_subset_ball (by linarith : R < R + 2)) hzero
  let v : V → ℝ := fun x => max (f x) 0
  have hvzero : ∀ x, x ∉ Metric.closedBall c R → v x = 0 := by
    intro x hx
    dsimp only [v]
    exact max_eq_right (hzero x hx)
  have hvsupp : tsupport v ⊆ Metric.closedBall c R := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    by_contra hxR
    exact hx (hvzero x hxR)
  have hvcompact : HasCompactSupport v :=
    (isCompact_closedBall c R).of_isClosed_subset (isClosed_tsupport v) hvsupp
  have hvsupp_big : tsupport v ⊆ Metric.ball c (R + 2) :=
    hvsupp.trans (Metric.closedBall_subset_ball (by linarith : R < R + 2))
  let hwbig : MemW1pWitness 2 v (Metric.ball c (R + 2)) := Classical.choose hgen.2
  let hwUniv : MemW1pWitness 2 v Set.univ :=
    hwbig.extendOfCompactSupport (p := (2 : ℝ≥0∞)) (by norm_num)
      Metric.isOpen_ball hvcompact hvsupp_big
  exact memW01p_ball_of_global_memW1pWitness_of_zero_outside_closedBall hwUniv c hR hvzero

end DeGiorgi

end

end

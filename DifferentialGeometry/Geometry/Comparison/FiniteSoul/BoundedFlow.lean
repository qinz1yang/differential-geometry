module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.External.TauCeti.Geometry.Manifold.IntegralCurve.Flow
public import DifferentialGeometry.Geometry.Metric.Path.RiemannianHopfRinow
public import DifferentialGeometry.Geometry.TensorField.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Metric MeasureTheory TauCeti
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem dist_maximalIntegralCurve_le
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (V : (x : M) → TangentSpace I x)
    (hV : ContMDiff I I.tangent 1 (fun x => (⟨x, V x⟩ : TangentBundle I M)))
    {B : ℝ} (hB : ∀ x, g.inner x (V x) (V x) ≤ B ^ 2) (x : M) {s t : ℝ}
    (hs : s ∈ maximalIntegralCurveInterval V x) (ht : t ∈ maximalIntegralCurveInterval V x)
    (hst : s ≤ t) :
    dist (maximalIntegralCurve V x s) (maximalIntegralCurve V x t) ≤ |B| * (t - s) := by
  set J := maximalIntegralCurveInterval V x with hJ
  set γ := maximalIntegralCurve V x with hγ
  have hsub : Icc s t ⊆ J := ordConnected_maximalIntegralCurveInterval.out hs ht
  have hJo : IsOpen J := isOpen_maximalIntegralCurveInterval
  have hflow := contMDiffOn_maximalIntegralCurve (I := I) (n := 1) le_rfl hV
  have hγc : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc s t) := by
    have hpair : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) 1 (fun τ : ℝ => ((x, τ) : M × ℝ)) :=
      contMDiff_const.prodMk contMDiff_id
    refine (hflow.comp hpair.contMDiffOn fun τ hτ => ?_)
    exact (mem_maximalIntegralCurveFlowDomain).mpr (hsub hτ)
  have hcurve := isMIntegralCurveOn_maximalIntegralCurve (x := x) hV
  have hder : ∀ τ ∈ Icc s t, HasMFDerivAt 𝓘(ℝ, ℝ) I γ τ ((1 : ℝ →L[ℝ] ℝ).smulRight (V (γ τ))) :=
    fun τ hτ => (hcurve τ (hsub hτ)).hasMFDerivAt (hJo.mem_nhds (hsub hτ))
  have hle := riemannianEDist_le_pathELength (I := I) hγc rfl rfl hst
  rw [pathELength_eq_lintegral_mfderiv_Icc, ← IsRiemannianManifold.out (I := I)] at hle
  have hbound : ∀ τ ∈ Icc s t, ‖mfderiv 𝓘(ℝ, ℝ) I γ τ 1‖ₑ ≤ ENNReal.ofReal |B| := by
    intro τ hτ
    have h1 : (mfderiv 𝓘(ℝ, ℝ) I γ τ 1 : TangentSpace I (γ τ)) = V (γ τ) := by
      rw [(hder τ hτ).mfderiv]
      exact one_smul ℝ _
    rw [h1, hnorm]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hB _)
  have hint : ∫⁻ τ in Icc s t, ‖mfderiv 𝓘(ℝ, ℝ) I γ τ 1‖ₑ ≤
      ENNReal.ofReal (|B| * (t - s)) := by
    calc ∫⁻ τ in Icc s t, ‖mfderiv 𝓘(ℝ, ℝ) I γ τ 1‖ₑ
        ≤ ∫⁻ _ in Icc s t, ENNReal.ofReal |B| := setLIntegral_mono' measurableSet_Icc hbound
      _ = ENNReal.ofReal (|B| * (t - s)) := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (abs_nonneg _)]
  have h2 := hle.trans hint
  rw [edist_dist] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hst))).mp h2

theorem maximalIntegralCurveInterval_eq_univ_of_bounded [CompleteSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (V : (x : M) → TangentSpace I x)
    (hV : ContMDiff I I.tangent 1 (fun x => (⟨x, V x⟩ : TangentBundle I M)))
    {B : ℝ} (hB : ∀ x, g.inner x (V x) (V x) ≤ B ^ 2) (x : M) :
    maximalIntegralCurveInterval V x = univ := by
  have : ProperSpace M := Manifold.properSpace_of_isRiemannianManifold I
  set J := maximalIntegralCurveInterval V x with hJ
  have h0 : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval hV.contMDiffAt
  have hγ0 : maximalIntegralCurve V x 0 = x := maximalIntegralCurve_zero h0
  have hup : ¬ BddAbove J := by
    intro hbdd
    set b := sSup J
    have hlub : IsLUB J b := isLUB_csSup ⟨0, h0⟩ hbdd
    obtain ⟨a, ha, hb0, hsub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB h0 hlub
    have hesc := eventually_notMem_nhdsLT_maximalIntegralCurve hV h0 hlub
      (isCompact_closedBall x (|B| * b))
    have hev : ∀ᶠ τ in 𝓝[<] b, τ ∈ Ioo 0 b := Ioo_mem_nhdsLT hb0
    obtain ⟨τ, hτ, hτK⟩ := (hev.and hesc).exists
    apply hτK
    have hτJ : τ ∈ J := hsub ⟨ha.trans hτ.1, hτ.2⟩
    have hd := dist_maximalIntegralCurve_le g hnorm V hV hB x h0 hτJ hτ.1.le
    rw [hγ0, sub_zero] at hd
    rw [mem_closedBall, dist_comm]
    exact hd.trans (mul_le_mul_of_nonneg_left hτ.2.le (abs_nonneg _))
  have hlow : ¬ BddBelow J := by
    intro hbdd
    set a := sInf J
    have hglb : IsGLB J a := isGLB_csInf ⟨0, h0⟩ hbdd
    obtain ⟨b, hb, ha0, hsub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB h0 hglb
    have hesc := eventually_notMem_nhdsGT_maximalIntegralCurve hV h0 hglb
      (isCompact_closedBall x (|B| * (-a)))
    have hev : ∀ᶠ τ in 𝓝[>] a, τ ∈ Ioo a 0 := Ioo_mem_nhdsGT ha0
    obtain ⟨τ, hτ, hτK⟩ := (hev.and hesc).exists
    apply hτK
    have hτJ : τ ∈ J := hsub ⟨hτ.1, hτ.2.trans hb⟩
    have hd := dist_maximalIntegralCurve_le g hnorm V hV hB x hτJ h0 hτ.2.le
    rw [hγ0] at hd
    rw [mem_closedBall]
    exact hd.trans (mul_le_mul_of_nonneg_left (by linarith [hτ.1]) (abs_nonneg _))
  exact maximalIntegralCurveInterval_eq_univ_of_not_bddAbove_not_bddBelow h0 hup hlow

theorem exists_complete_flow_of_bounded_ENat [CompleteSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {n : ℕ∞} (hn : 1 ≤ n) (V : (x : M) → TangentSpace I x)
    (hV : ContMDiff I I.tangent n (fun x => (⟨x, V x⟩ : TangentBundle I M)))
    {B : ℝ} (hB : ∀ x, g.inner x (V x) (V x) ≤ B ^ 2) :
    ∃ Φ : ℝ → M → M,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I n (fun q : ℝ × M => Φ q.1 q.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
      (∀ t x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ s x) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Φ t x)))) ∧
      (∀ s t x, dist (Φ s x) (Φ t x) ≤ |B| * |t - s|) ∧
      ∀ γ : ℝ → M, (∀ t, HasMFDerivAt 𝓘(ℝ, ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (V (γ t)))) →
        ∀ t, γ t = Φ t (γ 0) := by
  have hn' : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have hV1 : ContMDiff I I.tangent 1 (fun x => (⟨x, V x⟩ : TangentBundle I M)) := hV.of_le hn'
  have : IsManifold I n M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have huniv : ∀ x, maximalIntegralCurveInterval V x = univ :=
    maximalIntegralCurveInterval_eq_univ_of_bounded g hnorm V hV1 hB
  have hmem : ∀ x t, t ∈ maximalIntegralCurveInterval V x := fun x t => by
    rw [huniv x]; exact mem_univ t
  set Φ : ℝ → M → M := fun t x => maximalIntegralCurve V x t with hΦ
  have hzero : ∀ x, Φ 0 x = x := fun x => maximalIntegralCurve_zero (hmem x 0)
  have hder : ∀ t x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Φ t x))) := by
    intro t x
    have h := isMIntegralCurveOn_maximalIntegralCurve (x := x) hV1 t (hmem x t)
    rw [huniv x] at h
    exact h.hasMFDerivAt univ_mem
  refine ⟨Φ, ?_, hzero, ?_, hder, ?_, ?_⟩
  · have hdom : maximalIntegralCurveFlowDomain V = univ :=
      eq_univ_of_forall fun p => (mem_maximalIntegralCurveFlowDomain).mpr (hmem p.1 p.2)
    have hψ := contMDiffOn_maximalIntegralCurve (I := I) hn hV
    rw [hdom, contMDiffOn_univ] at hψ
    have hswap : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, ℝ)) n
        (fun q : ℝ × M => ((q.2, q.1) : M × ℝ)) := contMDiff_snd.prodMk contMDiff_fst
    exact hψ.comp hswap
  · intro s t x
    change maximalIntegralCurve V x (s + t) = maximalIntegralCurve V (maximalIntegralCurve V x t) s
    rw [add_comm]
    exact maximalIntegralCurve_add hV1 (hmem x t) (hmem x (t + s))
  · intro s t x
    rcases le_total s t with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
      exact dist_maximalIntegralCurve_le g hnorm V hV1 hB x (hmem x s) (hmem x t) hst
    · rw [dist_comm, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
      exact dist_maximalIntegralCurve_le g hnorm V hV1 hB x (hmem x t) (hmem x s) hts
  · intro γ hγ t
    have hon : IsMIntegralCurveOn γ V (Ioo (-(|t| + 1)) (|t| + 1)) := fun τ _ =>
      (hγ τ).hasMFDerivWithinAt
    have h0 : (0 : ℝ) ∈ Ioo (-(|t| + 1)) (|t| + 1) :=
      ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
    have heq := hon.eqOn_maximalIntegralCurve hV1 h0 rfl
    have ht : t ∈ Ioo (-(|t| + 1)) (|t| + 1) :=
      ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    exact (heq ht).symm

theorem exists_complete_flow_of_bounded [CompleteSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {k : ℕ} (hk : 1 ≤ k) (V : (x : M) → TangentSpace I x)
    (hV : ContMDiff I I.tangent k (fun x => (⟨x, V x⟩ : TangentBundle I M)))
    {B : ℝ} (hB : ∀ x, g.inner x (V x) (V x) ≤ B ^ 2) :
    ∃ Φ : ℝ → M → M,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I k (fun q : ℝ × M => Φ q.1 q.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
      ∀ t x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ s x) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Φ t x))) := by
  obtain ⟨Φ, hc, h0, hadd, hder, -, -⟩ :=
    exists_complete_flow_of_bounded_ENat g hnorm (n := (k : ℕ∞)) (by exact_mod_cast hk) V hV hB
  exact ⟨Φ, hc, h0, hadd, hder⟩

theorem exists_complete_flow_zero_eq_id [CompleteSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w))) :
    ∃ Φ : ℝ → M → M,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Φ q.1 q.2) ∧ ∀ t x, Φ t x = x := by
  have hV : ContMDiff I I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x => (⟨x, (0 : TangentSpace I x)⟩ : TangentBundle I M)) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)
  obtain ⟨Φ, hc, -, -, -, -, huniq⟩ :=
    exists_complete_flow_of_bounded_ENat g hnorm (n := ⊤) le_top
      (fun x => (0 : TangentSpace I x)) hV (B := 0)
      (fun x => by rw [map_zero]; norm_num)
  refine ⟨Φ, hc, fun t x => ?_⟩
  have hconst : ∀ τ : ℝ, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun _ : ℝ => x) τ
      ((1 : ℝ →L[ℝ] ℝ).smulRight (0 : TangentSpace I x)) := fun τ => by
    rw [ContinuousLinearMap.smulRight_zero]
    exact hasMFDerivAt_const x τ
  exact (huniq (fun _ => x) hconst t).symm

end DifferentialGeometry.Geometry.FiniteSoul

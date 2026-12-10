module

public import DifferentialGeometry.Topology.Homeomorph.SublevelIsotopy
public import DifferentialGeometry.Topology.Morse.RegularLevel.FieldBand
public import DifferentialGeometry.Geometry.Metric.Comparison.RadialProperSublevel
public import DifferentialGeometry.Geometry.Metric.CurveSpeed
public import DifferentialGeometry.Geometry.Metric.Distance.LipschitzLevel
public import DifferentialGeometry.Geometry.Collapse.SublevelCore.CoreIsotopyGeometry

public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.RadialFunctionAtScale
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Geometry.Collapse.DistanceScaleBounds
public import DifferentialGeometry.Geometry.Collapse.SublevelCore.PointDistanceCoreBinding
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalFlowOpenCore
public import DifferentialGeometry.Geometry.Collapse.SublevelCore.ScaledMinimizingDirections

public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

private theorem radial_flow_data (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) {p : M} {η : M → ℝ} {ε : ℝ≥0} {e : ℝ}
    (hε1 : (ε : ℝ) < 1) (he : e < 1 / 40) (hclose : ∀ x, |η x - dist p x| < e)
    (hlip : LipschitzWith ε (fun x => η x - dist p x))
    {W : Set M} (hW : IsOpen W) (hCW : ∀ x, 1 / 10 ≤ dist p x → dist p x ≤ 10 → x ∈ W)
    (hηW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η W)
    (hgrad : ∀ x, 1 / 10 ≤ dist p x → dist p x ≤ 10 →
      (1 - (ε : ℝ)) ^ 2 ≤
        g.inner x (gradientFun (I := I) g η x) (gradientFun (I := I) g η x)) :
    ∃ Φ : ℝ → Diffeomorph I I M M ∞,
      Continuous (fun q : ℝ × M => Φ q.1 q.2) ∧
      (∀ s t x, Φ (s + t) x = Φ t (Φ s x)) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ y, η y ∈ Icc (1 / 8 : ℝ) 3 → ∀ s ∈ Icc (1 / 8 : ℝ) 3, η (Φ (s - η y) y) = s) ∧
      (∀ y, η y ∈ Icc (1 / 8 : ℝ) 3 → ∀ s t, 1 / 8 ≤ s → s ≤ t → t ≤ 3 →
        (1 - 2 * (ε : ℝ)) / (1 - ε) * (t - s) ≤
          dist p (Φ (t - η y) y) - dist p (Φ (s - η y) y)) ∧
      (∀ y, η y ∈ Icc (1 / 8 : ℝ) 3 → ∀ s, η y + s ∈ Icc (1 / 8 : ℝ) 3 →
        dist (Φ s y) y ≤ (1 - (ε : ℝ))⁻¹ * |s|) := by
  have hm : 0 < 1 - (ε : ℝ) := by linarith
  obtain ⟨Φ, hΦ0, hΦc, -, hΦadd, hval, -, hvel, hspeed, htrack, -⟩ :=
    radialBand_gradient_product g hEnorm hε1 he hclose hlip hW hCW hηW hgrad
  have hΦ0' : ∀ x, Φ 0 x = x := fun x => by rw [hΦ0]; rfl
  have hR : ∀ y, η y ∈ Icc (1 / 8 : ℝ) 3 → η (Φ (1 - η y) y) = 1 := fun y hy =>
    hval y hy 1 ⟨by norm_num, by norm_num⟩
  have hcomp : ∀ y u, Φ (u - 1) (Φ (1 - η y) y) = Φ (u - η y) y := by
    intro y u
    rw [← hΦadd, show 1 - η y + (u - 1) = u - η y by ring]
  refine ⟨Φ, hΦc.continuous, hΦadd, hΦ0', hval, ?_, ?_⟩
  · intro y hy s t hs hst ht
    have h := htrack (Φ (1 - η y) y) (hR y hy) s t hs hst ht
    rwa [hcomp, hcomp] at h
  · intro y hy s hs
    have hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun u => Φ u y) :=
      hΦc.comp (contMDiff_id.prodMk contMDiff_const)
    have hlev : ∀ u, η y + u ∈ Icc (1 / 8 : ℝ) 3 → η (Φ u y) = η y + u := by
      intro u hu
      have h1 := hval y hy (η y + u) hu
      rwa [add_sub_cancel_left] at h1
    have hspeed' : ∀ u, η y + u ∈ Icc (1 / 8 : ℝ) 3 →
        √(g.inner (Φ u y) (mfderiv 𝓘(ℝ, ℝ) I (fun s => Φ s y) u 1)
          (mfderiv 𝓘(ℝ, ℝ) I (fun s => Φ s y) u 1)) ≤ (1 - (ε : ℝ))⁻¹ := by
      intro u hu
      have hin : η (Φ u y) ∈ Icc (1 / 8 : ℝ) 3 := by rw [hlev u hu]; exact hu
      have hd := (hvel y u hin).mfderiv
      erw [hd]
      convert hspeed _ hin using 4 <;> exact one_smul ℝ _
    have hseg : ∀ s₁ s₂, s₁ ≤ s₂ → η y + s₁ ∈ Icc (1 / 8 : ℝ) 3 →
        η y + s₂ ∈ Icc (1 / 8 : ℝ) 3 →
        dist (Φ s₁ y) (Φ s₂ y) ≤ (1 - (ε : ℝ))⁻¹ * (s₂ - s₁) := by
      intro s₁ s₂ h12 h1 h2
      have hb := DifferentialGeometry.Geometry.riemannianEDistOf_le_of_curve_speed_bound g h12
        (hsm.contMDiffOn.of_le (by norm_num)) (C := (1 - (ε : ℝ))⁻¹) (by
          intro u hu
          exact hspeed' u ⟨by linarith [h1.1, hu.1], by linarith [h2.2, hu.2]⟩)
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le),
        riemannianEDistOf_eq_riemannianEDist g hEnorm, ← IsRiemannianManifold.out (I := I),
        edist_dist] at hb
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (inv_nonneg.mpr hm.le)
        (sub_nonneg.mpr h12))).mp hb
    have hy0 : η y + 0 ∈ Icc (1 / 8 : ℝ) 3 := by rw [add_zero]; exact hy
    rcases le_total 0 s with h | h
    · have := hseg 0 s h hy0 hs
      rw [hΦ0', sub_zero, dist_comm] at this
      rwa [abs_of_nonneg h]
    · have := hseg s 0 h hs hy0
      rw [hΦ0', zero_sub] at this
      rwa [abs_of_nonpos h]

theorem radial_distance_crossing_height (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) {p : M} {η : M → ℝ} {ε : ℝ≥0} {e : ℝ}
    (hε : (ε : ℝ) < 1 / 2) (he : e < 1 / 40) (hclose : ∀ x, |η x - dist p x| < e)
    (hlip : LipschitzWith ε (fun x => η x - dist p x))
    {W : Set M} (hW : IsOpen W) (hCW : ∀ x, 1 / 10 ≤ dist p x → dist p x ≤ 10 → x ∈ W)
    (hηW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η W)
    (hgrad : ∀ x, 1 / 10 ≤ dist p x → dist p x ≤ 10 →
      (1 - (ε : ℝ)) ^ 2 ≤
        g.inner x (gradientFun (I := I) g η x) (gradientFun (I := I) g η x))
    {ρ : ℝ} (hρ : ρ ∈ Icc (1 / 5 : ℝ) 2) :
    ∃ Φ : ℝ → Diffeomorph I I M M ∞, (∀ y, η y ∈ Icc (1 / 8 : ℝ) 3 →
        ∀ s ∈ Icc (1 / 8 : ℝ) 3, η (Φ (s - η y) y) = s) ∧
      ∃ hρ : M → ℝ, ContinuousOn hρ (η ⁻¹' Icc (1 / 8) 3) ∧
        (∀ y, η y ∈ Icc (1 / 8 : ℝ) 3 → ∀ s, η y + s ∈ Icc (1 / 8 : ℝ) 3 →
          hρ (Φ s y) = hρ y) ∧
        ∀ y, η y ∈ Icc (1 / 8 : ℝ) 3 →
          hρ y ∈ Ioo (1 / 8) 3 ∧ |hρ y - ρ| < e ∧ dist p (Φ (hρ y - η y) y) = ρ ∧
          ∀ u ∈ Icc (1 / 8 : ℝ) 3, (dist p (Φ (u - η y) y) ≤ ρ ↔ u ≤ hρ y) ∧
            (dist p (Φ (u - η y) y) < ρ ↔ u < hρ y) ∧
            (dist p (Φ (u - η y) y) = ρ ↔ u = hρ y) := by
  have hη : Continuous η :=
    (hlip.continuous.add (continuous_const.dist continuous_id)).congr
      (fun x => sub_add_cancel (η x) (dist p x))
  obtain ⟨Φ, hΦc, hΦadd, -, hval, hslope, -⟩ :=
    radial_flow_data g hEnorm (by linarith) he hclose hlip hW hCW hηW hgrad
  refine ⟨Φ, hval, ?_⟩
  exact Topology.exists_distance_crossing_height (a := 1 / 8) (b := 3)
    (c := (1 - 2 * (ε : ℝ)) / (1 - ε)) (ρ := ρ) hη (continuous_const.dist continuous_id) hΦc
    hΦadd hval (div_pos (by linarith) (by linarith)) hslope hclose (by linarith [hρ.1])
    (by linarith [hρ.2])

theorem radial_distance_sublevel_isotopy (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) {p : M} {η : M → ℝ} {ε : ℝ≥0} {e : ℝ}
    (hε : (ε : ℝ) < 1 / 2) (he : e < 1 / 40) (hclose : ∀ x, |η x - dist p x| < e)
    (hlip : LipschitzWith ε (fun x => η x - dist p x))
    {W : Set M} (hW : IsOpen W) (hCW : ∀ x, 1 / 10 ≤ dist p x → dist p x ≤ 10 → x ∈ W)
    (hηW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η W)
    (hgrad : ∀ x, 1 / 10 ≤ dist p x → dist p x ≤ 10 →
      (1 - (ε : ℝ)) ^ 2 ≤
        g.inner x (gradientFun (I := I) g η x) (gradientFun (I := I) g η x))
    {ρ : ℝ} (hρ : ρ ∈ Icc (1 / 5 : ℝ) 2) :
    ∃ Hs : ℝ → M ≃ₜ M,
      Continuous (fun q : ℝ × M => Hs q.1 q.2) ∧
      Continuous (fun q : ℝ × M => (Hs q.1).symm q.2) ∧
      (∀ x, Hs 0 x = x) ∧ (∀ t x, η x ∉ Ioo (1 / 8 : ℝ) 3 → Hs t x = x) ∧
      (∀ t x, dist (Hs t x) x < e / (1 - ε)) ∧
      Hs 1 '' {x | η x ≤ ρ} = Metric.closedBall p ρ ∧
      Hs 1 '' {x | η x = ρ} = Metric.sphere p ρ ∧
      Hs 1 '' {x | η x < ρ} = Metric.ball p ρ := by
  have hη : Continuous η :=
    (hlip.continuous.add (continuous_const.dist continuous_id)).congr
      (fun x => sub_add_cancel (η x) (dist p x))
  have hm : 0 < 1 - (ε : ℝ) := by linarith
  obtain ⟨Φ, hΦc, hΦadd, hΦ0, hval, hslope, hlipΦ⟩ :=
    radial_flow_data g hEnorm (by linarith) he hclose hlip hW hCW hηW hgrad
  obtain ⟨Hs, hHc, hHsc, hH0, hHfix, htrack, h1, h2, h3⟩ :=
    Topology.exists_distance_sublevel_isotopy (a := 1 / 8) (b := 3) (c := (1 - 2 * (ε : ℝ)) / (1 - ε))
      (ρ := ρ) (d := fun x => dist p x) (Φ := fun t x => Φ t x) hη
      (continuous_const.dist continuous_id) hΦc hΦadd hΦ0
      hval (div_pos (by linarith) (by linarith)) hslope hclose
      (by linarith [hρ.1]) (by linarith [hρ.2])
  have hball : {x | dist p x ≤ ρ} = Metric.closedBall p ρ := by
    ext x; rw [mem_ofPred_eq, Metric.mem_closedBall, dist_comm]
  have hsph : {x | dist p x = ρ} = Metric.sphere p ρ := by
    ext x; rw [mem_ofPred_eq, Metric.mem_sphere, dist_comm]
  have hob : {x | dist p x < ρ} = Metric.ball p ρ := by
    ext x; rw [mem_ofPred_eq, Metric.mem_ball, dist_comm]
  refine ⟨Hs, hHc, hHsc, hH0, hHfix, ?_, hball ▸ h1, hsph ▸ h2, hob ▸ h3⟩
  intro t x
  obtain ⟨s, hs, hx, hband⟩ := htrack t x
  rw [hx]
  by_cases hxb : η x ∈ Icc (1 / 8 : ℝ) 3
  · calc dist (Φ s x) x ≤ (1 - (ε : ℝ))⁻¹ * |s| := hlipΦ x hxb s (hband hxb)
      _ < (1 - (ε : ℝ))⁻¹ * e := mul_lt_mul_of_pos_left hs (inv_pos.mpr hm)
      _ = e / (1 - ε) := by rw [inv_mul_eq_div]
  · have hs0 : Φ s x = x := by
      rw [← hx]
      exact hHfix t x (fun h => hxb (Ioo_subset_Icc_self h))
    rw [hs0, dist_self]
    have := lt_of_le_of_lt (abs_nonneg _) hs
    exact div_pos this hm

end DifferentialGeometry.Geometry.Collapse

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open DifferentialGeometry.Geometry.Comparison.DistanceSmoothing
open scoped Topology ContDiff Manifold NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Comparison DifferentialGeometry.Topology.VectorBundle
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Comparison.Soul

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [instE : NormedAddCommGroup E] [instER : NormedSpace ℝ E]
  [instEF : FiniteDimensional ℝ E] [instEZ : NeZero (Module.finrank ℝ E)]
  {H : Type*} [instH : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [instIB : I.Boundaryless]
  {M : Type*} [m : MetricSpace M] [instMC : ChartedSpace H M]
  [instMM : IsManifold I ∞ M] [instMS : SigmaCompactSpace M]
  [instRB : RiemannianBundle (fun x : M => TangentSpace I x)]
  [instRM : IsRiemannianManifold I M] [instComplete : CompleteSpace M]
  [instCR : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {EB F : Type*} [instEB : NormedAddCommGroup EB] [instEBR : NormedSpace ℝ EB]
  [instEBF : FiniteDimensional ℝ EB]
  [instF : NormedAddCommGroup F] [instFR : NormedSpace ℝ F]
  [instFF : FiniteDimensional ℝ F]
  {HB : Type*} [instHB : TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [instIBB : IB.Boundaryless]
  {B : Type*} [instB : TopologicalSpace B] [instBC : ChartedSpace HB B]
  [instBM : IsManifold IB ∞ B] [instBCompact : CompactSpace B]
  {Vb : B → Type*} [instTotal : TopologicalSpace (TotalSpace F Vb)]
  [instFibNorm : ∀ b, NormedAddCommGroup (Vb b)]
  [instFibInner : ∀ b, InnerProductSpace ℝ (Vb b)]
  [instFib : FiberBundle F Vb] [instVec : VectorBundle ℝ F Vb]
  [instSmooth : ContMDiffVectorBundle ∞ F Vb IB]
  [instSmoothInner : IsContMDiffRiemannianBundle IB ∞ F Vb]

theorem exists_point_distance_discCore_at_every_scale
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ x, SectionalBoundedBelowAt g x 0)
    (p : M) {C : Type*} [instC : MetricSpace C] {o : C} (Hc : RadialConeData o)
    (hcone : ∀ τ : ℝ, 0 < τ → τ < 1 → ∃ R₀ : ℝ, ∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R →
      Nonempty (@Approximation.KleinerLottApproximation.KleinerLottApprox M C (m.rescale R⁻¹ (inv_pos.mpr hR)) instC p o τ))
    (V : Cₛ^∞⟮I; E, TangentSpace I⟯)
    (hVB : ∀ x, g.inner x (V x) (V x) ≤ 4) {A : ℝ}
    (hVdir : ∀ x, A ≤ dist p x →
      ∀ w ∈ inwardMinimizingDirections (I := I) g hEnorm p x, g.inner x (V x) w ≤ -(1 / 4))
    (e : Diffeomorph (IB.prod 𝓘(ℝ, F)) I (TotalSpace F Vb) M ∞)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hdu : ∀ x, ℓ < ‖(e.symm x).2‖ →
      mvfderiv (I := I) (fun y => ‖(e.symm y).2‖) x (V x) = 1)
    {k : ℕ} (hd : Module.finrank ℝ (EB × F) = k + 1) :
    ∃ Rstar : ℝ, 0 < Rstar ∧ ∀ R : ℝ, Rstar ≤ R → ∀ hR : 0 < R,
      let _ := m.rescale R⁻¹ (inv_pos.mpr hR)
      let gR := scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
      ∃ ζ : M → ℝ, (∀ x, |ζ x - dist p x| < 1 / 80) ∧
        LipschitzWith (Real.toNNReal (1 / 64)) (fun x => ζ x - dist p x) ∧
        (∃ W : Set M, IsOpen W ∧
          (∀ x, 3 / 4 < dist p x → dist p x < 5 / 4 → x ∈ W) ∧
          ContMDiffOn I 𝓘(ℝ, ℝ) ∞ ζ W) ∧
        IsCompact {x | ζ x ≤ 1} ∧
        Metric.closedBall p (1 / 2) ⊆ interior {x | ζ x ≤ 1} ∧
        {x | ζ x ≤ 1} ⊆ Metric.ball p 2 ∧
        frontier {x | ζ x ≤ 1} ⊆ {x | 79 / 80 < dist p x ∧ dist p x < 81 / 80} ∧
        (∀ x, 3 / 4 < dist p x → dist p x < 5 / 4 →
          gR.inner x (R • V x) (R • V x) ≤ 4) ∧
        (∀ x, 3 / 4 < dist p x → dist p x < 5 / 4 →
          7 / 32 ≤ mvfderiv (I := I) ζ x (R • V x)) ∧
        ∃ T : ℝ, ∃ hT : 0 < T,
          ∃ e' : Diffeomorph (IB.prod 𝓘(ℝ, F)) I (TotalSpace F Vb) M ∞,
            {x | ζ x ≤ 1} = {x | ‖(e'.symm x).2‖ ≤ T} ∧
            let _ := normClosedDiscBundleChartedSpace (IB := IB) (V := Vb) hd 1 one_pos
            let _ := discCoreChartedSpace e' hd T hT
            ∃ Ψ : Diffeomorph (morseModelWithCornersHalfSpace k)
                (morseModelWithCornersHalfSpace k)
                {z : TotalSpace F Vb // ‖z.2‖ ≤ 1} {x : M // ‖(e'.symm x).2‖ ≤ T} ∞,
              ∀ z, (Ψ z).val = e' ⟨z.val.proj, T • z.val.2⟩
 := by
  let u : M → ℝ := fun x => ‖(e.symm x).2‖
  let Tzero : ℝ := ℓ + 1
  have hTzero : 0 < Tzero := by dsimp [Tzero]; linarith
  obtain ⟨Bzero, hBzero⟩ := (isCompact_discCore e Tzero).isBounded.subset_ball p
  let τ : ℝ := radialSmoothingConeError ((1 / 64) / 4) / 2
  have htau : 0 < τ := by
    dsimp [τ]
    exact half_pos (radialSmoothingConeError_pos (by norm_num))
  have htau1 : τ < 1 := by
    have hbound : radialSmoothingConeError ((1 / 64 : ℝ) / 4) ≤ 1 / 600 := min_le_left _ _
    dsimp [τ]
    linarith
  obtain ⟨Rcone, hRcone⟩ := hcone τ htau htau1
  let Rstar : ℝ := max (max Rcone 1) (max (4 / 3 * A + 1) (2 * Bzero + 1))
  have hRstar : 0 < Rstar :=
    lt_of_lt_of_le one_pos ((le_max_right Rcone 1).trans (le_max_left _ _))
  refine ⟨Rstar, hRstar, fun R hRR hR => ?_⟩
  have hRconeR : Rcone ≤ R :=
    (le_max_left Rcone 1).trans ((le_max_left _ _).trans hRR)
  have hRA : 4 / 3 * A + 1 ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hRR)
  have hRB : 2 * Bzero + 1 ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hRR)
  have hRi : 0 < R⁻¹ := inv_pos.mpr hR
  have hmetric := DifferentialGeometry.Geometry.Collapse.simultaneousMetricAlignment g hEnorm
  have hsecR : ∀ y ∈ Metric.ball p (400 * R),
      SectionalBoundedBelowAt g y (-((1 / 60) ^ 2 * R⁻¹ ^ 2)) := by
    intro y _hy
    exact (hsec y).mono (by nlinarith [sq_nonneg R⁻¹])
  obtain ⟨ζ, hclose, hlip, W, hW, hcollar, hζ⟩ :=
    exists_point_distance_core_function_at_scale g hmetric hR (hRcone R hR hRconeR).some
      Hc hsecR (by
        dsimp [τ]
        exact half_lt_self (radialSmoothingConeError_pos (by norm_num)))
  have hpair (x : M) (hx : A ≤ dist p x) :=
    radialScaled_field_pairing_le g hEnorm hR p x (V x) (hVdir x hx)
  have hBzero' (x : M) (hx : u x ≤ Tzero) : dist x p < Bzero := by
    exact Metric.mem_ball.mp (hBzero hx)
  let _ := m.rescale R⁻¹ hRi
  let _ := radialScaledBundle g R⁻¹ hRi
  let _ : IsContinuousRiemannianBundle E
      (fun x : M => TangentSpace I x) := Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos hRi 2) g).toContinuousRiemannianMetric)
  let _ : IsRiemannianManifold I M :=
    radialScaledManifold (m := m) g hmetric R⁻¹ hRi
  let _ : CompleteSpace M :=
    (m.rescale_completeSpace_iff R⁻¹ hRi).mpr instComplete
  let gR := scaleMetric (R⁻¹ ^ 2) (pow_pos hRi 2) g
  have hnR : IsMetricNorm (I := I) (M := M) gR := isMetricNorm_of_riemannianBundle gR
  have hbound : ∀ x, 3 / 4 < dist p x → dist p x < 5 / 4 →
      gR.inner x (R • V x) (R • V x) ≤ 4 := by
    intro x _hlow _hupp
    change R⁻¹ ^ 2 * g.inner x (R • V x) (R • V x) ≤ 4
    simp only [map_smul, smul_apply, smul_eq_mul]
    have heq : R⁻¹ ^ 2 * (R * (R * g.inner x (V x) (V x))) = g.inner x (V x) (V x) := by
      field_simp
    rw [heq]
    exact hVB x
  have hdir : ∀ x, 3 / 4 < dist p x → dist p x < 5 / 4 →
      ∀ w ∈ inwardMinimizingDirections (I := I) gR hnR p x,
        gR.inner x (R • V x) w ≤ -(1 / 4) := by
    intro x hlow _hupp
    have hlow' : 3 / 4 < R⁻¹ * @dist M m.toDist p x := hlow
    have hphysical : A ≤ @dist M m.toDist p x := by
      have hd : 3 / 4 * R < @dist M m.toDist p x := by
        have hh := mul_lt_mul_of_pos_left hlow' hR
        rwa [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul, mul_comm] at hh
      linarith
    exact hpair x hphysical
  have hsmall : {x | u x ≤ Tzero} ⊆ Metric.ball p (1 / 2) := by
    intro x hx
    have hb := hBzero' x hx
    change R⁻¹ * @dist M m.toDist x p < 1 / 2
    have hd : @dist M m.toDist x p < R / 2 := by linarith
    calc R⁻¹ * @dist M m.toDist x p < R⁻¹ * (R / 2) :=
      mul_lt_mul_of_pos_left hd hRi
      _ = 1 / 2 := by field_simp
  have hu : Continuous u := continuous_discCoreRadius e
  have hpositive : ∀ x, Tzero ≤ u x → 0 < mvfderiv (I := I) u x (R • V x) := by
    intro x hx
    rw [map_smul, hdu x (by dsimp [Tzero, u] at hx; linarith), smul_eq_mul, mul_one]
    exact hR
  obtain ⟨hcompact, hin, hout, hfront, hmargin, Tupper, hTupper, hiso⟩ :=
    point_distance_core_isotopy_discCore (IB := IB) (Vb := Vb) gR hnR p
      (ε := Real.toNNReal (1 / 64)) (by norm_num) hclose hlip hW hcollar hζ
      (fun x => R • V x) hbound hdir e (c := 1) one_pos (u := u) (fun x => by simp [u])
      hTzero hsmall (isOpen_lt continuous_const hu)
      (fun x hx => hTzero.trans_le hx) (R • V).contMDiff.contMDiffOn hpositive
  let T : ℝ := (Tzero + Tupper) / 2
  have hTinterval : T ∈ Ioo Tzero Tupper := by dsimp [T]; constructor <;> linarith
  have hT : 0 < T := hTzero.trans hTinterval.1
  obtain ⟨Hs, -, -, -, -, -, e', -, hcore⟩ := hiso T hTinterval
  have hcore' : {x | ζ x ≤ 1} = {x | ‖(e'.symm x).2‖ ≤ T} := by
    simpa only [div_one] using hcore
  refine ⟨ζ, hclose, hlip, ⟨W, hW, hcollar, hζ⟩, hcompact, hin, hout, hfront,
    hbound, hmargin, T, hT, e', hcore', ?_⟩
  exact ⟨unitDiscCoreDiffeomorph e' hd T hT, unitDiscCoreDiffeomorph_apply e' hd T hT⟩

variable [instMConnected : ConnectedSpace M] [instTangentT2 : T2Space (TangentBundle I M)]

theorem exists_normalFlow_point_distance_discCore_at_every_scale
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ x, SectionalBoundedBelowAt g x 0) (p : M)
    {C : Type*} [instC : MetricSpace C] {o : C} (Hc : RadialConeData o)
    (hcone : ∀ τ : ℝ, 0 < τ → τ < 1 → ∃ Rzero : ℝ,
      ∀ R : ℝ, ∀ hR : 0 < R, Rzero ≤ R →
        Nonempty (@Approximation.KleinerLottApproximation.KleinerLottApprox M C (m.rescale R⁻¹ (inv_pos.mpr hR)) instC p o τ))
    {S : Set M} (hconv : SoulConvexCore.IsTotallyConvex g S)
    (hB : relBoundary I S = ∅) (hScomp : IsCompact S)
    (V : Cₛ^∞⟮I; E, TangentSpace I⟯) (ϕ : Flow ℝ M) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hIntegral : ∀ q, IsMIntegralCurve (fun t => ϕ t q) V)
    (hVB : ∀ x, g.inner x (V x) (V x) ≤ 4) {A : ℝ}
    (hVdir : ∀ x, A ≤ dist p x →
      ∀ w ∈ inwardMinimizingDirections (I := I) g hEnorm p x, g.inner x (V x) w ≤ -(1 / 4)) :
    let hSlice := isEmbeddedSlice_of_relBoundary_eq_empty
      hEnorm hconv hB
    let _ := embeddedSliceChartedSpace hSlice
    let _ := embeddedSlice_isManifold hSlice
    let a := normalBundlePrebundle g hEnorm hconv hB
    let _ := a.totalSpaceTopology
    let _ := a.toFiberBundle
    let _ := a.toVectorBundle
    let _ := normalBundle_isContMDiff
      g hEnorm hconv hB
    let _ :=
      normalBundle_isContMDiffRiemannianBundle
        g hEnorm hconv hB
    ∀ e : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
        (normalBundleFiber g S) ≃ₘ⟮
          (𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)).prod
            𝓘(ℝ, Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ), I⟯ M,
      (∀ z, e z = normalFlowMap (I := I) g hEnorm S ϕ ℓ z) →
    ∃ Rstar : ℝ, 0 < Rstar ∧ ∀ R : ℝ, Rstar ≤ R → ∀ hR : 0 < R,
      let _ := m.rescale R⁻¹ (inv_pos.mpr hR)
      let gR := scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
      ∃ ζ : M → ℝ, (∀ x, |ζ x - dist p x| < 1 / 80) ∧
        LipschitzWith (Real.toNNReal (1 / 64)) (fun x => ζ x - dist p x) ∧
        (∃ W : Set M, IsOpen W ∧
          (∀ x, 3 / 4 < dist p x → dist p x < 5 / 4 → x ∈ W) ∧
          ContMDiffOn I 𝓘(ℝ, ℝ) ∞ ζ W) ∧
        IsCompact {x | ζ x ≤ 1} ∧
        Metric.closedBall p (1 / 2) ⊆ interior {x | ζ x ≤ 1} ∧
        {x | ζ x ≤ 1} ⊆ Metric.ball p 2 ∧
        frontier {x | ζ x ≤ 1} ⊆ {x | 79 / 80 < dist p x ∧ dist p x < 81 / 80} ∧
        (∀ x, 3 / 4 < dist p x → dist p x < 5 / 4 →
          gR.inner x (R • V x) (R • V x) ≤ 4) ∧
        (∀ x, 3 / 4 < dist p x → dist p x < 5 / 4 →
          7 / 32 ≤ mvfderiv (I := I) ζ x (R • V x)) ∧
        ∃ T : ℝ, ∃ hT : 0 < T,
          ∃ e' : Diffeomorph
              ((𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)).prod
                𝓘(ℝ, Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)) I
              (TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
                (normalBundleFiber g S)) M ∞,
            {x | ζ x ≤ 1} = {x | ‖(e'.symm x).2‖ ≤ T} ∧
            let _ := normClosedDiscBundleChartedSpace
              (IB := 𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)) (V := normalBundleFiber g S)
              (DifferentialGeometry.Geometry.Comparison.Soul.normalBundle_totalSpace_finrank (I := I) S) 1 one_pos
            let _ :=
              discCoreChartedSpace e' (DifferentialGeometry.Geometry.Comparison.Soul.normalBundle_totalSpace_finrank (I := I) S) T hT
            ∃ Ψ : Diffeomorph (morseModelWithCornersHalfSpace (Module.finrank ℝ E - 1))
                (morseModelWithCornersHalfSpace (Module.finrank ℝ E - 1))
                {z : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
                  (normalBundleFiber g S) // ‖z.2‖ ≤ 1}
                {x : M // ‖(e'.symm x).2‖ ≤ T} ∞,
              ∀ z, (Ψ z).val = e' ⟨z.val.proj, T • z.val.2⟩ := by
  intro hSlice _ _ a _ _ _ _ _ e he
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hScomp
  obtain ⟨-, -, -, hdu⟩ :=
    normalFlow_radius_core_data g hEnorm hconv hB hScomp V ϕ hℓ hIntegral e he
  exact exists_point_distance_discCore_at_every_scale g hEnorm hsec p Hc hcone V hVB hVdir
    e hℓ hdu (DifferentialGeometry.Geometry.Comparison.Soul.normalBundle_totalSpace_finrank (I := I) S)

theorem exists_point_distance_normal_disc_core [instMNoncompact : NoncompactSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ x, SectionalBoundedBelowAt g x 0) (p : M)
    {C : Type*} [instC : MetricSpace C] {o : C} (Hc : RadialConeData o)
    (hcone : ∀ τ : ℝ, 0 < τ → τ < 1 → ∃ Rzero : ℝ,
      ∀ R : ℝ, ∀ hR : 0 < R, Rzero ≤ R →
        Nonempty (@Approximation.KleinerLottApproximation.KleinerLottApprox M C (m.rescale R⁻¹ (inv_pos.mpr hR)) instC p o τ)) :
    ∃ S : Set M, ∃ hconv : SoulConvexCore.IsTotallyConvex g S, ∃ hB : relBoundary I S = ∅,
      S.Nonempty ∧ IsCompact S ∧
      ∃ V : Cₛ^∞⟮I; E, TangentSpace I⟯, ∃ ϕ : Flow ℝ M,
        ∃ ℓ : ℝ, 0 < ℓ ∧ ∃ A : ℝ, 0 < A ∧
          (∀ q, IsMIntegralCurve (fun t => ϕ t q) V) ∧
          (∀ x, g.inner x (V x) (V x) ≤ 4) ∧
          (∀ x, A ≤ dist p x →
            ∀ w ∈ inwardMinimizingDirections (I := I) g hEnorm p x,
              g.inner x (V x) w ≤ -(1 / 4)) ∧
    let hSlice := isEmbeddedSlice_of_relBoundary_eq_empty
      hEnorm hconv hB
    let _ := embeddedSliceChartedSpace hSlice
    let _ := embeddedSlice_isManifold hSlice
    let a := normalBundlePrebundle g hEnorm hconv hB
    let _ := a.totalSpaceTopology
    let _ := a.toFiberBundle
    let _ := a.toVectorBundle
    let _ := normalBundle_isContMDiff
      g hEnorm hconv hB
    let _ :=
      normalBundle_isContMDiffRiemannianBundle
        g hEnorm hconv hB
    ∃ e : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
        (normalBundleFiber g S) ≃ₘ⟮
          (𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)).prod
            𝓘(ℝ, Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ), I⟯ M,
      (∀ z, e z = normalFlowMap (I := I) g hEnorm S ϕ ℓ z) ∧
    ∃ Rstar : ℝ, 0 < Rstar ∧ ∀ R : ℝ, Rstar ≤ R → ∀ hR : 0 < R,
      let _ := m.rescale R⁻¹ (inv_pos.mpr hR)
      let gR := scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
      ∃ ζ : M → ℝ, (∀ x, |ζ x - dist p x| < 1 / 80) ∧
        LipschitzWith (Real.toNNReal (1 / 64)) (fun x => ζ x - dist p x) ∧
        (∃ W : Set M, IsOpen W ∧
          (∀ x, 3 / 4 < dist p x → dist p x < 5 / 4 → x ∈ W) ∧
          ContMDiffOn I 𝓘(ℝ, ℝ) ∞ ζ W) ∧
        IsCompact {x | ζ x ≤ 1} ∧
        Metric.closedBall p (1 / 2) ⊆ interior {x | ζ x ≤ 1} ∧
        {x | ζ x ≤ 1} ⊆ Metric.ball p 2 ∧
        frontier {x | ζ x ≤ 1} ⊆ {x | 79 / 80 < dist p x ∧ dist p x < 81 / 80} ∧
        (∀ x, 3 / 4 < dist p x → dist p x < 5 / 4 →
          gR.inner x (R • V x) (R • V x) ≤ 4) ∧
        (∀ x, 3 / 4 < dist p x → dist p x < 5 / 4 →
          7 / 32 ≤ mvfderiv (I := I) ζ x (R • V x)) ∧
        ∃ T : ℝ, ∃ hT : 0 < T,
          ∃ e' : Diffeomorph
              ((𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)).prod
                𝓘(ℝ, Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)) I
              (TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
                (normalBundleFiber g S)) M ∞,
            {x | ζ x ≤ 1} = {x | ‖(e'.symm x).2‖ ≤ T} ∧
            let _ := normClosedDiscBundleChartedSpace
              (IB := 𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)) (V := normalBundleFiber g S)
              (DifferentialGeometry.Geometry.Comparison.Soul.normalBundle_totalSpace_finrank (I := I) S) 1 one_pos
            let _ :=
              discCoreChartedSpace e' (DifferentialGeometry.Geometry.Comparison.Soul.normalBundle_totalSpace_finrank (I := I) S) T hT
            ∃ Ψ : Diffeomorph (morseModelWithCornersHalfSpace (Module.finrank ℝ E - 1))
                (morseModelWithCornersHalfSpace (Module.finrank ℝ E - 1))
                {z : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
                  (normalBundleFiber g S) // ‖z.2‖ ≤ 1}
                {x : M // ‖(e'.symm x).2‖ ≤ T} ∞,
              ∀ z, (Ψ z).val = e' ⟨z.val.proj, T • z.val.2⟩ := by
  obtain ⟨S, hconv, hB, hSne, hScomp, V, ϕ, ℓ, hℓ, A, hA, hVB, -, hIntegral, hVdir,
      u, -, -, -, -, -, -, hnormal⟩ :=
    exists_point_outward_normalFlow_radius g hEnorm
      (fun x => (sectionalBoundedBelowAt_zero_iff g x).mp (hsec x)) p
  refine ⟨S, hconv, hB, hSne, hScomp, V, ϕ, ℓ, hℓ, A, hA, hIntegral, hVB, hVdir, ?_⟩
  intro hSlice _ _ a _ _ _ _ _
  obtain ⟨e, he, -, -⟩ := hnormal
  exact ⟨e, he, exists_normalFlow_point_distance_discCore_at_every_scale g hEnorm hsec p Hc
    hcone hconv hB hScomp V ϕ hℓ.le hIntegral hVB hVdir e he⟩

end DifferentialGeometry.Geometry.Collapse

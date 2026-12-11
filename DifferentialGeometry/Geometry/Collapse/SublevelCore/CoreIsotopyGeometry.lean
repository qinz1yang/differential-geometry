module

public import DifferentialGeometry.Topology.Morse.RegularLevel.OutwardFieldIsotopy
public import DifferentialGeometry.Geometry.Metric.Distance.DerivativeBound
public import DifferentialGeometry.Geometry.Metric.Path.RiemannianHopfRinow
public import DifferentialGeometry.Topology.Morse.RegularLevel.FieldBand
public import DifferentialGeometry.Geometry.Metric.Comparison.RadialProperSublevel
public import DifferentialGeometry.Geometry.Metric.CurveSpeed
public import DifferentialGeometry.Geometry.Metric.Distance.LipschitzLevel
public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.UniformCollarTransfer
public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.FiniteCollarMargins
public import DifferentialGeometry.Geometry.Collapse.SublevelCore.ModelCoreTransfer
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Metric.Comparison.CoreEnclosure
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.InducedMetric

public section

set_option autoImplicit false

noncomputable section

section MovePointDistanceCore

public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Topology.Morse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem point_distance_core_isotopy
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    {ζ : M → ℝ} {ε : ℝ≥0} (hε : (ε : ℝ) ≤ 1 / 64)
    (hclose : ∀ x, |ζ x - dist p x| < 1 / 80)
    (hlip : LipschitzWith ε (fun x => ζ x - dist p x))
    {Wζ : Set M} (hWζ : IsOpen Wζ)
    (hcollarW : ∀ x, 3 / 4 < dist p x → dist p x < 5 / 4 → x ∈ Wζ)
    (hζW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ ζ Wζ)
    (V : (x : M) → TangentSpace I x)
    (hVB : ∀ x, 3 / 4 < dist p x → dist p x < 5 / 4 → g.inner x (V x) (V x) ≤ 4)
    (hVdir : ∀ x, 3 / 4 < dist p x → dist p x < 5 / 4 →
      ∀ w ∈ Comparison.Soul.inwardMinimizingDirections (I := I) g hEnorm p x, g.inner x (V x) w ≤ -(1 / 4))
    {u : M → ℝ} (hu : Continuous u) (hucpt : ∀ T, IsCompact {x | u x ≤ T})
    {T₀ : ℝ} (hT₀ : {x | u x ≤ T₀} ⊆ Metric.ball p (1 / 2))
    {Wu : Set M} (hWu : IsOpen Wu) (hWuT : {x | T₀ ≤ u x} ⊆ Wu)
    (huW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u Wu)
    (hVW : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)) Wu)
    (huV : ∀ x, T₀ ≤ u x → 0 < mvfderiv (I := I) u x (V x)) :
    IsCompact {x | ζ x ≤ 1} ∧
      Metric.closedBall p (1 / 2) ⊆ interior {x | ζ x ≤ 1} ∧
      {x | ζ x ≤ 1} ⊆ Metric.ball p 2 ∧
      frontier {x | ζ x ≤ 1} ⊆ {x | 79 / 80 < dist p x ∧ dist p x < 81 / 80} ∧
      (∀ x, 3 / 4 < dist p x → dist p x < 5 / 4 → 7 / 32 ≤ mvfderiv (I := I) ζ x (V x)) ∧
      ∃ T₁ : ℝ, T₀ < T₁ ∧ ∀ ρ ∈ Ioo T₀ T₁, ∃ Hs : ℝ → Diffeomorph I I M M ∞,
        Hs 0 = Diffeomorph.refl I M ∞ ∧
        ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Hs q.1 q.2) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => (Hs q.1).symm q.2) ∧
        (∃ S : Set M, IsCompact S ∧ S ⊆ u ⁻¹' Ioo T₀ T₁ ∧
          ∀ t x, x ∉ S → Hs t x = x ∧ (Hs t).symm x = x) ∧
        Hs 1 '' {x | ζ x ≤ 1} = {x | u x ≤ ρ} := by
  let : ProperSpace M := Manifold.properSpace_of_isRiemannianManifold I
  have hζ : Continuous ζ :=
    (hlip.continuous.add (continuous_const.dist continuous_id)).congr
      (fun x => sub_add_cancel (ζ x) (dist p x))
  set D : Set M := {x | ζ x ≤ 1} with hDdef
  have hDclosed : IsClosed D := isClosed_le hζ continuous_const
  have hDball : D ⊆ Metric.closedBall p (1 + 1 / 80) := by
    intro x hx
    have h := abs_lt.mp (hclose x)
    change ζ x ≤ 1 at hx
    rw [Metric.mem_closedBall, dist_comm]
    linarith [h.1]
  have hDcpt : IsCompact D := (isCompact_closedBall p _).of_isClosed_subset hDclosed hDball
  have hin : Metric.closedBall p (1 / 2) ⊆ interior D := by
    intro x hx
    apply interior_mono (show {y | ζ y < 1} ⊆ D from fun y (hy : ζ y < 1) =>
      (show ζ y ≤ 1 from le_of_lt hy))
    rw [(isOpen_lt hζ continuous_const).interior_eq]
    have h := abs_lt.mp (hclose x)
    rw [Metric.mem_closedBall, dist_comm] at hx
    change ζ x < 1
    linarith [h.2]
  have hout : D ⊆ Metric.ball p 2 := by
    intro x hx
    have h := abs_lt.mp (hclose x)
    change ζ x ≤ 1 at hx
    rw [Metric.mem_ball, dist_comm]
    linarith [h.1]
  have hfront : frontier D ⊆ {x | 79 / 80 < dist p x ∧ dist p x < 81 / 80} := by
    intro x hx
    have h1 : ζ x = 1 := frontier_le_subset_eq hζ continuous_const hx
    have h := abs_lt.mp (hclose x)
    rw [h1] at h
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hmargin : ∀ x, 3 / 4 < dist p x → dist p x < 5 / 4 →
      7 / 32 ≤ mvfderiv (I := I) ζ x (V x) := by
    intro x h1 h2
    have hpx : p ≠ x := fun h => by rw [h, dist_self] at h1; linarith
    have hd : MDifferentiableAt I 𝓘(ℝ, ℝ) ζ x :=
      (hζW.contMDiffAt (hWζ.mem_nhds (hcollarW x h1 h2))).mdifferentiableAt (by norm_num)
    have hB : √(g.inner x (V x) (V x)) ≤ 2 :=
      (Real.sqrt_le_sqrt (hVB x h1 h2)).trans_eq (by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    have h := DifferentialGeometry.Geometry.Metric.Distance.sub_mul_le_mvfderiv_of_lipschitz_sub_dist (I := I) g hEnorm hpx hd hlip hB
      (hVdir x h1 h2)
    have hε2 : (ε : ℝ) * 2 ≤ 1 / 32 := by linarith
    linarith
  obtain ⟨Tm, hTm⟩ := (hDcpt.image hu).bddAbove
  set T₁ : ℝ := max (T₀ + 1) (Tm + 1) with hT₁def
  have hT₀₁ : T₀ < T₁ := lt_of_lt_of_le (lt_add_one T₀) (le_max_left _ _)
  have hDT₁ : D ⊆ {x | u x < T₁} := fun x hx =>
    lt_of_le_of_lt (hTm ⟨x, hx, rfl⟩) (lt_of_lt_of_le (lt_add_one Tm) (le_max_right _ _))
  refine ⟨hDcpt, hin, hout, hfront, hmargin, T₁, hT₀₁, fun ρ hρ => ?_⟩
  have hband : IsCompact (u ⁻¹' Icc T₀ T₁) :=
    (hucpt T₁).of_isClosed_subset (isClosed_Icc.preimage hu) (fun x hx => hx.2)
  have hbandW : u ⁻¹' Icc T₀ T₁ ⊆ Wu := fun x hx => hWuT hx.1
  have hAD : {x | u x ≤ T₀} ⊆ interior D := fun x hx =>
    hin (Metric.ball_subset_closedBall (hT₀ hx))
  have hdef : ∀ q ∈ frontier D, ∃ L : Set M, IsOpen L ∧ q ∈ L ∧ ∃ f : M → ℝ,
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f L ∧ D ∩ L = {x | f x ≤ 0} ∩ L ∧
        0 < mvfderiv (I := I) f q (V q) := by
    intro q hq
    have hq' := hfront hq
    have h1 : 3 / 4 < dist p q := by linarith [hq'.1]
    have h2 : dist p q < 5 / 4 := by linarith [hq'.2]
    let L : Set M := Wζ ∩ {x | 3 / 4 < dist p x ∧ dist p x < 5 / 4}
    have hL : IsOpen L :=
      hWζ.inter ((isOpen_lt continuous_const (continuous_const.dist continuous_id)).inter
        (isOpen_lt (continuous_const.dist continuous_id) continuous_const))
    have hqL : q ∈ L := ⟨hcollarW q h1 h2, h1, h2⟩
    refine ⟨L, hL, hqL, fun x => ζ x - 1, (hζW.mono inter_subset_left).sub contMDiffOn_const,
      ?_, ?_⟩
    · ext x
      simp only [hDdef, mem_inter_iff, mem_ofPred_eq, sub_nonpos]
    · have hd : MDifferentiableAt I 𝓘(ℝ, ℝ) ζ q :=
        (hζW.contMDiffAt (hWζ.mem_nhds (hcollarW q h1 h2))).mdifferentiableAt (by norm_num)
      rw [mvfderiv_fun_sub hd mdifferentiableAt_const, mvfderiv_const, sub_zero]
      linarith [hmargin q h1 h2]
  exact exists_isotopy_of_common_outward_field hu hWu huW hρ hband hbandW V hVW
    (fun x hx => huV x hx.1) hDclosed hAD hDT₁ hdef

end DifferentialGeometry.Geometry.Collapse

end

end

end MovePointDistanceCore

section MoveGradientBand

public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Metric.Comparison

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

theorem radialBand_gradient_product (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) {p : M} {η : M → ℝ} {ε : ℝ≥0} {e : ℝ}
    (hε1 : (ε : ℝ) < 1) (he : e < 1 / 40) (hclose : ∀ x, |η x - dist p x| < e)
    (hlip : LipschitzWith ε (fun x => η x - dist p x))
    {W : Set M} (hW : IsOpen W) (hCW : ∀ x, 1 / 10 ≤ dist p x → dist p x ≤ 10 → x ∈ W)
    (hηW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η W)
    (hgrad : ∀ x, 1 / 10 ≤ dist p x → dist p x ≤ 10 →
      (1 - (ε : ℝ)) ^ 2 ≤
        g.inner x (gradientFun (I := I) g η x) (gradientFun (I := I) g η x)) :
    ∃ Φ : ℝ → Diffeomorph I I M M ∞,
      Φ 0 = Diffeomorph.refl I M ∞ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Φ q.1 q.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => (Φ q.1).symm q.2) ∧
      (∀ s t x, Φ (s + t) x = Φ t (Φ s x)) ∧
      (∀ x, η x ∈ Icc (1 / 8 : ℝ) 3 → ∀ s ∈ Icc (1 / 8 : ℝ) 3, η (Φ (s - η x) x) = s) ∧
      (∃ S : Set M, IsCompact S ∧ S ⊆ W ∧ ∀ t x, x ∉ S → Φ t x = x ∧ (Φ t).symm x = x) ∧
      (∀ x t, η (Φ t x) ∈ Icc (1 / 8 : ℝ) 3 →
        HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ s x) t ((1 : ℝ →L[ℝ] ℝ).smulRight
          ((g.inner (Φ t x) (gradientFun (I := I) g η (Φ t x))
            (gradientFun (I := I) g η (Φ t x)))⁻¹ • gradientFun (I := I) g η (Φ t x)))) ∧
      (∀ y, η y ∈ Icc (1 / 8 : ℝ) 3 →
        √(g.inner y ((g.inner y (gradientFun (I := I) g η y) (gradientFun (I := I) g η y))⁻¹ •
            gradientFun (I := I) g η y)
          ((g.inner y (gradientFun (I := I) g η y) (gradientFun (I := I) g η y))⁻¹ •
            gradientFun (I := I) g η y)) ≤ (1 - (ε : ℝ))⁻¹) ∧
      (∀ x, η x = 1 → ∀ s t, 1 / 8 ≤ s → s ≤ t → t ≤ 3 →
        (1 - 2 * (ε : ℝ)) / (1 - ε) * (t - s) ≤
          dist p (Φ (t - 1) x) - dist p (Φ (s - 1) x)) ∧
      ∃ e : ({x : M // η x = 1} × Icc (1 / 8 : ℝ) 3) ≃ₜ {x : M // η x ∈ Icc (1 / 8 : ℝ) 3},
        (∀ q, (e q : M) = Φ (q.2 - 1) q.1) ∧
        (∀ y, ((e.symm y).1 : M) = Φ (1 - η y) y) ∧
        (∀ y, ((e.symm y).2 : ℝ) = η y) ∧
        (∀ q, η (e q) = q.2) ∧
        ∀ x : {x : M // η x = 1}, (e (x, ⟨1, by norm_num, by norm_num⟩) : M) = x := by
  have hη : Continuous η := by
    have h2 : Continuous (fun x : M => dist p x) := continuous_const.dist continuous_id
    exact (hlip.continuous.add h2).congr (fun x => sub_add_cancel (η x) (dist p x))
  have : ProperSpace M :=
    ⟨fun x r => DifferentialGeometry.Geometry.Exponential.soul_isCompact_closedBall
      (I := I) g hEnorm x r⟩
  set K := η ⁻¹' Icc (1 / 8 : ℝ) 3 with hKdef
  have hK : IsCompact K := isCompact_preimage_of_abs_sub_dist_lt hη hclose isCompact_Icc
  have hKann := radialBand_subset_annulus hclose he
  have hKC : ∀ x ∈ K, 1 / 10 ≤ dist p x ∧ dist p x ≤ 10 := fun x hx =>
    ⟨(hKann hx).1.le, (hKann hx).2.le⟩
  have hKW : K ⊆ W := fun x hx => hCW x (hKC x hx).1 (hKC x hx).2
  have hm : 0 < 1 - (ε : ℝ) := by linarith
  have hY : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, gradientFun (I := I) g η x⟩ : TangentBundle I M)) W := fun x hx =>
    (gradientFun_contMDiffAt (I := I) g (hηW.contMDiffAt (hW.mem_nhds hx))).contMDiffWithinAt
  have hnorm : ∀ x ∈ K, (1 - (ε : ℝ)) ^ 2 ≤
      g.inner x (gradientFun (I := I) g η x) (gradientFun (I := I) g η x) := fun x hx =>
    hgrad x (hKC x hx).1 (hKC x hx).2
  have hdY : ∀ x, mvfderiv (I := I) η x (gradientFun (I := I) g η x) =
      g.inner x (gradientFun (I := I) g η x) (gradientFun (I := I) g η x) := fun x =>
    (inner_gradientFun (I := I) g η x _).symm
  have hpos : ∀ x ∈ K, 0 < mvfderiv (I := I) η x (gradientFun (I := I) g η x) := by
    intro x hx
    rw [hdY]
    exact lt_of_lt_of_le (by positivity) (hnorm x hx)
  obtain ⟨Φ, hΦ0, hΦc, hΦs, hΦadd, hval, hsupp, hvel, e, he1, he2, he3, he4, he5⟩ :=
    Topology.Morse.exists_field_band_product_of_contMDiffOn hη hW hηW (by norm_num : (1 / 8 : ℝ) < 3)
      (⟨by norm_num, by norm_num⟩ : (1 : ℝ) ∈ Icc (1 / 8 : ℝ) 3) hK hKW
      (gradientFun (I := I) g η) hY hpos
  have hvel' : ∀ x t, η (Φ t x) ∈ Icc (1 / 8 : ℝ) 3 →
      HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ s x) t ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((g.inner (Φ t x) (gradientFun (I := I) g η (Φ t x))
          (gradientFun (I := I) g η (Φ t x)))⁻¹ • gradientFun (I := I) g η (Φ t x))) := by
    intro x t ht
    have h := hvel x t ht
    rwa [hdY] at h
  have hspeed : ∀ y, η y ∈ Icc (1 / 8 : ℝ) 3 →
      √(g.inner y ((g.inner y (gradientFun (I := I) g η y) (gradientFun (I := I) g η y))⁻¹ •
          gradientFun (I := I) g η y)
        ((g.inner y (gradientFun (I := I) g η y) (gradientFun (I := I) g η y))⁻¹ •
          gradientFun (I := I) g η y)) ≤ (1 - (ε : ℝ))⁻¹ := by
    intro y hy
    set G := gradientFun (I := I) g η y
    set q := g.inner y G G with hq
    have hqpos : (1 - (ε : ℝ)) ^ 2 ≤ q := hnorm y hy
    have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hqpos
    have hval' : g.inner y (q⁻¹ • G) (q⁻¹ • G) = q⁻¹ := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      rw [← hq]
      field_simp
    rw [hval']
    rw [show (1 - (ε : ℝ))⁻¹ = √(((1 - ε) ^ 2)⁻¹) by
      rw [Real.sqrt_inv, Real.sqrt_sq hm.le]]
    exact Real.sqrt_le_sqrt (inv_anti₀ (by positivity) hqpos)
  refine ⟨Φ, hΦ0, hΦc, hΦs, hΦadd, hval, hsupp, hvel', hspeed, ?_, e, he1, he2, he3, he4, he5⟩
  intro x hx s t hs hst ht
  set x' := Φ (-1) x with hx'
  have hγ : ∀ u, Φ (u - 1) x = Φ u x' := by
    intro u
    rw [hx', ← hΦadd]
    ring_nf
  have hlev : ∀ u ∈ Icc (1 / 8 : ℝ) 3, η (Φ u x') = u := by
    intro u hu
    rw [← hγ]
    have h := hval x (by rw [hx]; norm_num) u hu
    rwa [hx] at h
  have hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun u => Φ u x') :=
    hΦc.comp (contMDiff_id.prodMk contMDiff_const)
  have hdist : dist (Φ s x') (Φ t x') ≤ (1 - (ε : ℝ))⁻¹ * (t - s) := by
    have hb := DifferentialGeometry.Geometry.riemannianEDistOf_le_of_curve_speed_bound g hst
      (hsm.contMDiffOn.of_le (by norm_num)) (C := (1 - (ε : ℝ))⁻¹) (by
        intro u hu
        have huI : u ∈ Icc (1 / 8 : ℝ) 3 := ⟨hs.trans hu.1.le, hu.2.le.trans ht⟩
        have hin : η (Φ u x') ∈ Icc (1 / 8 : ℝ) 3 := by rw [hlev u huI]; exact huI
        have hd := (hvel' x' u hin).mfderiv
        erw [hd]
        convert hspeed _ hin using 4 <;> exact one_smul ℝ _)
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le),
      riemannianEDistOf_eq_riemannianEDist g hEnorm, ← IsRiemannianManifold.out (I := I),
      edist_dist] at hb
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (inv_nonneg.mpr hm.le)
      (sub_nonneg.mpr hst))).mp hb
  have hk := le_sub_dist_of_lipschitz_level_curve hlip (γ := fun u => Φ u x') hdist
    (hlev s ⟨hs, hst.trans ht⟩) (hlev t ⟨hs.trans hst, ht⟩)
  rw [hγ, hγ]
  have hc : (1 - 2 * (ε : ℝ)) / (1 - ε) = 1 - ε * (1 - (ε : ℝ))⁻¹ := by
    field_simp
    ring
  rw [hc]
  exact hk

end DifferentialGeometry.Geometry.Collapse

end

end

end MoveGradientBand

section MoveFiniteCoreIsotopy

public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Metric
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Metric.Comparison

open DifferentialGeometry.Analysis.Calculus.MapConvergence
open DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Comparison.FiniteMetric

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [MetricSpace N] [ChartedSpace H N]

variable [I.Boundaryless] [IsManifold I ∞ N] [NeZero (Module.finrank ℝ E)]
  {M : ℕ → Type*} [∀ i, MetricSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)]
  [ProperSpace N] [RiemannianBundle (fun x : N => TangentSpace I x)] [IsRiemannianManifold I N]

theorem exists_finite_collar_constants_core_isotopy [∀ i, SigmaCompactSpace (M i)]
    [∀ i, CompleteSpace (M i)] {r : ℕ∞} (hr : 2 ≤ r)
    (G : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : N → Type _))
    (hGnorm : ∀ (x : N) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (q : N) (j : ∀ i, PartialDiffeomorph I I N (M i) ∞)
    (hexh : ∀ C : Set N, IsCompact C → ∀ᶠ i in atTop, C ⊆ (j i).source)
    (hconv : ∀ (x : N) (L : Set E), IsCompact L → L ⊆ (extChartAt I x).target →
      MapCPConvergenceOn L 1
        (fun i => pullbackMetricCoefficients (g i) ((j i : N → M i) ∘ (extChartAt I x).symm))
        (DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing.chartCoeff G x))
    (hdist : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball q R, ∀ y ∈ ball q R,
      |dist (j i x) (j i y) - dist x y| < ε)
    (hcover : ∀ a b : ℝ, 0 < a → a < b → ∀ᶠ i in atTop,
      ball (j i q) a ⊆ (j i : N → M i) '' ball q b)
    (n : N) {D : Set N} (hDc : IsCompact D) (hin : closedBall n (1 / 2) ⊆ interior D)
    (hout : D ⊆ ball n 2) {O : Set N} (hO : IsOpen O) (hDO : frontier D ⊆ O)
    (V : (x : N) → TangentSpace I x)
    (hV : ContMDiffOn I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I N)) O)
    (hdef : ∀ x ∈ frontier D, ∃ L : Set N, IsOpen L ∧ x ∈ L ∧ ∃ f : N → ℝ,
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f L ∧ D ∩ L = {y | f y ≤ 0} ∩ L ∧
        0 < mvfderiv (I := I) f x (V x))
    (hneg : ∀ x ∈ frontier D, ∀ v ∈ G.finiteMinimizingDirectionsTo {n} x,
      G.inner x (V x) v < 0) :
    ∃ α B : ℝ, 0 < α ∧ 0 < B ∧ ∃ U : Set N, IsOpen U ∧ frontier D ⊆ U ∧
      IsCompact (closure U) ∧ closure U ⊆ (ball n 3 \ {n}) ∩ O ∧
      (∀ᶠ i in atTop, ∀ x ∈ closure U,
        (g i).inner (j i x) (mfderiv I I (j i : N → M i) x (V x))
            (mfderiv I I (j i : N → M i) x (V x)) ≤ (2 * B) ^ 2 ∧
        ∀ w ∈ ContMDiffRiemannianMetric.finiteMinimizingDirectionsTo (g i) {j i n} (j i x),
          (g i).inner (j i x) (mfderiv I I (j i : N → M i) x (V x)) w ≤ -α) ∧
      ∀ ε : ℝ≥0, (ε : ℝ) < 1 → (ε : ℝ) * (2 * B) < α →
      ∀ (η : ∀ i, M i → ℝ) (e : ℕ → ℝ),
      (∀ᶠ i in atTop, e i < 1 / 40 ∧ (∀ x, |η i x - dist (j i n) x| < e i) ∧
        LipschitzWith ε (fun x => η i x - dist (j i n) x) ∧
        ∃ Wi : Set (M i), IsOpen Wi ∧
          (∀ x, 1 / 10 ≤ dist (j i n) x → dist (j i n) x ≤ 10 → x ∈ Wi) ∧
          ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (η i) Wi ∧
          ∀ x, 1 / 10 ≤ dist (j i n) x → dist (j i n) x ≤ 10 →
            (1 - (ε : ℝ)) ^ 2 ≤ (g i).inner x (gradientFun (I := I) (g i) (η i) x)
              (gradientFun (I := I) (g i) (η i) x)) →
      ∀ᶠ i in atTop, ∀ ρ ∈ Icc (1 / 5 : ℝ) 2, ∃ Hs : ℝ → Diffeomorph I I (M i) (M i) ∞,
        Hs 0 = Diffeomorph.refl I (M i) ∞ ∧
        ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M i => Hs q.1 q.2) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M i => (Hs q.1).symm q.2) ∧
        (∃ S : Set (M i), IsCompact S ∧ S ⊆ η i ⁻¹' Ioo (1 / 8) 3 ∧
          ∀ t x, x ∉ S → Hs t x = x ∧ (Hs t).symm x = x) ∧
        Hs 1 '' ((j i : N → M i) '' D) = {x | η i x ≤ ρ} := by
  let jK : ∀ i, PartialDiffeomorph I I N (M i) (2 : ℕ) := fun i =>
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.ofLE (j i) (WithTop.coe_le_coe.mpr le_top)
  have hcollar :=
    exists_uniform_collar_finite_limit (M := M) hr G hGnorm g hmetric (K := 2) le_rfl q jK hexh
      hconv hdist hcover n hDc hin hout hO hDO V hV.continuousOn hneg
  obtain ⟨α, B, hα, hB, restC₁⟩ := hcollar
  obtain ⟨U, hUo, hDU, hcpt, restC₂⟩ := restC₁
  obtain ⟨hsub, hcol⟩ := restC₂
  refine ⟨α, B, hα, hB, U, hUo, hDU, hcpt, hsub, hcol, fun ε hε1 hεB η e hη => ?_⟩
  set R : ℝ := dist q n + 3 with hRdef
  have hqn : 0 ≤ dist q n := dist_nonneg
  filter_upwards [hcol, hη, hexh (closedBall q R) (isCompact_closedBall q R),
    hdist R (1 / 10) (by norm_num),
    hcover (dist q n + 1) R (by linarith only [hqn]) (by linarith only [hqn, hRdef])]
    with i hci hηi hsrcR hdistR hcovR ρ hρ
  obtain ⟨he, hclose, hlip, restη⟩ := hηi
  obtain ⟨Wi, hWi, hCWi, hηWi, hgrad⟩ := restη
  let : RiemannianBundle (fun x : M i => TangentSpace I x) := ⟨(g i).toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : M i => TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle ((g i).toContinuousRiemannianMetric)
  have : IsRiemannianManifold I (M i) := by
    constructor
    intro a b
    change edist a b = riemannianEDistOf (g i) a b
    rw [edist_dist, hmetric]
  have hEnorm : IsMetricNorm (I := I) (g i) := isMetricNorm_of_riemannianBundle (g i)
  have : ProperSpace (M i) := Manifold.properSpace_of_isRiemannianManifold I
  have hsrcball : ball q R ⊆ (j i).source := ball_subset_closedBall.trans hsrcR
  obtain ⟨hAD, hDb⟩ := DifferentialGeometry.Geometry.Comparison.FiniteSoul.finite_core_sublevel_enclosure (η := η i) (e := e i) (D := D)
    (j i) q n le_rfl hsrcball hdistR hcovR he hclose hin hout
  have hDR : D ⊆ ball q R := fun x hx => by
    have h := hout hx
    rw [mem_ball] at h ⊢
    have htri := dist_triangle x n q
    rw [dist_comm n q] at htri
    linarith only [h, htri, hRdef]
  have hDsrc : D ⊆ (j i).source := hDR.trans hsrcball
  have hnc : n ∈ (j i).source := hsrcball (by rw [mem_ball, dist_comm]; linarith only [hRdef])
  have hηc : Continuous (η i) :=
    (hlip.continuous.add (continuous_const.dist continuous_id)).congr
      (fun x => sub_add_cancel (η i x) (dist (j i n) x))
  have hK : IsCompact (η i ⁻¹' Icc (1 / 8 : ℝ) 3) :=
    isCompact_preimage_of_abs_sub_dist_lt hηc hclose isCompact_Icc
  have hann := radialBand_subset_annulus hclose he
  have hKC : ∀ x ∈ η i ⁻¹' Icc (1 / 8 : ℝ) 3,
      1 / 10 ≤ dist (j i n) x ∧ dist (j i n) x ≤ 10 := fun x hx =>
    ⟨(hann hx).1.le, (hann hx).2.le⟩
  have hKW : η i ⁻¹' Icc (1 / 8 : ℝ) 3 ⊆ Wi := fun x hx => hCWi x (hKC x hx).1 (hKC x hx).2
  have hpos : ∀ x ∈ η i ⁻¹' Icc (1 / 8 : ℝ) 3,
      0 < (g i).inner x (gradientFun (I := I) (g i) (η i) x)
        (gradientFun (I := I) (g i) (η i) x) := by
    intro x hx
    have hm : 0 < 1 - (ε : ℝ) := by linarith only [hε1]
    exact lt_of_lt_of_le (sq_pos_of_pos hm) (hgrad x (hKC x hx).1 (hKC x hx).2)
  have hjclosed : IsClosed ((j i : N → M i) '' D) :=
    (hDc.image_of_continuousOn ((j i).contMDiffOn.continuousOn.mono hDsrc)).isClosed
  have hUsub : U ⊆ closure U := subset_closure
  have hfrD : frontier D ⊆ D := hDc.isClosed.frontier_subset
  have hfront : frontier ((j i : N → M i) '' D) ⊆ (j i : N → M i) '' frontier D :=
    (DifferentialGeometry.Topology.OpenPartialHomeomorph.frontier_image_eq_image_frontier
      (j i).toOpenPartialHomeomorph hDc hDsrc).subset.trans (image_mono inter_subset_left)
  have hfr : frontier ((j i : N → M i) '' D) ⊆ (j i : N → M i) '' (U ∩ (j i).source) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hfront hy
    exact ⟨x, ⟨hDU hx, hDsrc (hfrD hx)⟩, rfl⟩
  have hnU : n ∉ U := fun h => (hsub (hUsub h)).1.2 rfl
  have hnot : j i n ∉ (j i : N → M i) '' (U ∩ (j i).source) := by
    rintro ⟨x, hx, heq⟩
    have hxn : x = n := (j i).injOn hx.2 hnc heq
    exact hnU (hxn ▸ hx.1)
  have hdeff : ∀ y ∈ frontier ((j i : N → M i) '' D), ∃ L : Set (M i),
      IsOpen L ∧ y ∈ L ∧ ∃ f : M i → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f L ∧
        ((j i : N → M i) '' D) ∩ L = {x | f x ≤ 0} ∩ L ∧
        0 < mvfderiv (I := I) f y (modelPushedField (j i) V y) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hfront hy
    obtain ⟨L, hL, hxL, restD⟩ := hdef x hx
    obtain ⟨f, hf, hLf, hfv⟩ := restD
    obtain ⟨L', hL', hjL', restL⟩ := model_defining_function_pushforward (j i) V
      hDsrc (hDsrc (hfrD hx)) hL hxL hf hLf hfv
    obtain ⟨hf', hset, hpos'⟩ := restL
    exact ⟨L', hL', hjL', fun y => f ((j i).symm y), hf', hset, hpos'⟩
  have hUO : U ⊆ O := fun x hx => (hsub (hUsub hx)).2
  have hZB : ∀ y ∈ (j i : N → M i) '' (U ∩ (j i).source),
      √((g i).inner y (modelPushedField (j i) V y) (modelPushedField (j i) V y)) ≤ 2 * B := by
    rintro y ⟨x, ⟨hxU, hxs⟩, rfl⟩
    rw [modelPushedField_apply (j i) V hxs]
    have h := (hci x (hUsub hxU)).1
    exact (Real.sqrt_le_sqrt h).trans (le_of_eq (Real.sqrt_sq (by linarith only [hB])))
  have hdirU : ∀ y ∈ (j i : N → M i) '' (U ∩ (j i).source),
      ∀ u ∈ Comparison.Soul.inwardMinimizingDirections (I := I) (g i) hEnorm (j i n) y,
        (g i).inner y (modelPushedField (j i) V y) u ≤ -α := by
    rintro y ⟨x, ⟨hxU, hxs⟩, rfl⟩ u hu
    rw [modelPushedField_apply (j i) V hxs]
    exact inner_le_of_mem_inwardMinimizingDirections_of_finite (g i) hEnorm
      (hci x (hUsub hxU)).2 hu
  exact DifferentialGeometry.Geometry.Comparison.Soul.exists_isotopy_of_collar_direction_margin (g i) hEnorm hηc hWi hηWi
    (⟨by linarith only [hρ.1], by linarith only [hρ.2]⟩ : ρ ∈ Ioo (1 / 8 : ℝ) 3)
    hK hKW hpos hlip hjclosed hAD hDb
    ((j i).toOpenPartialHomeomorph.isOpen_image_of_subset_source (hUo.inter (j i).open_source)
      inter_subset_right) hfr hnot (modelPushedField (j i) V)
    (modelPushedField_contMDiffOn (j i) V hUo (hV.mono hUO)) hZB hdirU hεB hdeff

end DifferentialGeometry.Geometry.Collapse

end

end

end MoveFiniteCoreIsotopy

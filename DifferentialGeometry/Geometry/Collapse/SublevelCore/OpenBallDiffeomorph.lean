import DifferentialGeometry.Geometry.Collapse.SublevelCore.DistanceCrossing
import DifferentialGeometry.Geometry.Collapse.SublevelCore.FieldBandSmooth
import DifferentialGeometry.Geometry.Collapse.SublevelCore.OpenGraphStraightening
import DifferentialGeometry.Geometry.Metric.BallComparison

set_option autoImplicit false

noncomputable section

open Set Filter Function Bundle
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Topology.Morse

section Chart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem openBandChart_aux {m : ℕ} (hdim : Module.finrank ℝ E = m + 1) {f η : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hreg1 : ∀ x, f x = 1 → ¬ IsCriticalPointAt I f x)
    (hη : Continuous η) {W : Set M} (hW : IsOpen W) (hηW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η W)
    {a b : ℝ} (ha1 : a ≤ 1) (h1b : 1 ≤ b) (hbandW : η ⁻¹' Icc a b ⊆ W)
    (hfη : ∀ x, η x ∈ Icc a b → f x = η x)
    {Φ : ℝ → M → M} (hΦc : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Φ q.1 q.2))
    (hΦadd : ∀ s t x, Φ (s + t) x = Φ t (Φ s x)) (hΦ0 : ∀ x, Φ 0 x = x)
    (hval : ∀ x, η x ∈ Icc a b → ∀ s ∈ Icc a b, η (Φ (s - η x) x) = s)
    {L : Set M} (hL : {x | f x = 1} = L) (hLη : ∀ x ∈ L, η x = 1) (x₀ : M) (hx₀ : x₀ ∈ L) :
    ∃ cs : ChartedSpace (MorseModel m) L,
      letI := cs
      IsManifold 𝓘(ℝ, MorseModel m) ∞ L ∧
      ∃ bc : PartialDiffeomorph I (𝓘(ℝ, MorseModel m).prod 𝓘(ℝ, ℝ)) M (L × ℝ) ∞,
        bc.source = {y | a < η y ∧ η y < b} ∧ bc.target = {z | a < z.2 ∧ z.2 < b} ∧
        (∀ y ∈ bc.source, ((bc y).1 : M) = Φ (1 - η y) y ∧ (bc y).2 = η y) ∧
        ∀ z, bc.symm z = Φ (z.2 - 1) z.1 := by
  subst hL
  let e : E ≃L[ℝ] MorseModel (m + 1) :=
    ContinuousLinearEquiv.ofFinrankEq (hdim.trans (Module.finrank_fin_fun ℝ).symm)
  let J := I.transContinuousLinearEquiv e
  have hfJ : ContMDiff J 𝓘(ℝ, ℝ) ∞ f := (e.contMDiff_transContinuousLinearEquiv_left).mpr hf
  have hregc : ∀ x, f x = 1 → ¬ IsCriticalPointAt J f x := fun x hx hcr =>
    hreg1 x hx ((isCriticalPointAt_transContinuousLinearEquiv_iff I e f x).mp hcr)
  let T : M ≃ₘ⟮I, J⟯ M := ContinuousLinearEquiv.toTransContinuousLinearEquiv I M e
  have hΦJ : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (fun q : ℝ × M => Φ q.1 q.2) :=
    (e.contMDiff_transContinuousLinearEquiv_right.mpr hΦc).comp
      (contMDiff_fst.prodMk (T.symm.contMDiff.comp contMDiff_snd))
  let cs₁ : ChartedSpace (MorseModel m) ↥({x | f x = 1} : Set M) :=
    manifoldLevelSetChartedSpace J f 1 hfJ hregc
  have hm₁ : IsManifold 𝓘(ℝ, MorseModel m) ∞ ↥({x | f x = 1} : Set M) :=
    manifoldLevelSetIsManifold J f 1 hfJ hregc
  have hincJ : ContMDiff 𝓘(ℝ, MorseModel m) J ∞
      (fun x : ↥({x | f x = 1} : Set M) => (x : M)) :=
    contMDiff_levelSetInclusion J f 1 hfJ hregc
  have hinc : ContMDiff 𝓘(ℝ, MorseModel m) I ∞
      (fun x : ↥({x | f x = 1} : Set M) => (x : M)) :=
    e.contMDiff_transContinuousLinearEquiv_right.mp hincJ
  have h1mem : (1 : ℝ) ∈ Icc a b := ⟨ha1, h1b⟩
  have hmemL : ∀ y, η y ∈ Icc a b → f (Φ (1 - η y) y) = 1 := by
    intro y hy
    have h1 := hval y hy 1 h1mem
    rw [hfη _ (by rw [h1]; exact h1mem), h1]
  let Fm : ↥({x | f x = 1} : Set M) × ℝ → M := fun z => Φ (z.2 - 1) z.1
  have hFm : ContMDiff ((𝓘(ℝ, MorseModel m)).prod 𝓘(ℝ, ℝ)) I ∞ Fm :=
    hΦc.comp ((contMDiff_snd.sub contMDiff_const).prodMk (hinc.comp contMDiff_fst))
  let Gm : M → ↥({x | f x = 1} : Set M) := fun y =>
    if hy : η y ∈ Icc a b then ⟨Φ (1 - η y) y, hmemL y hy⟩ else ⟨x₀, hx₀⟩
  have hGm_val : ∀ y, η y ∈ Icc a b → (Gm y : M) = Φ (1 - η y) y := by
    intro y hy
    simp only [Gm, hy, ↓reduceDIte]
  set Bset : Set M := {y | a < η y ∧ η y < b} with hBset
  have hBo : IsOpen Bset :=
    (isOpen_lt continuous_const hη).inter (isOpen_lt hη continuous_const)
  let B : TopologicalSpace.Opens M := ⟨Bset, hBo⟩
  let Fb : B → M := fun y => Φ (1 - f y) y
  have hFb : ContMDiff J J ∞ Fb :=
    hΦJ.comp ((contMDiff_const.sub (hfJ.comp contMDiff_subtype_val)).prodMk
      contMDiff_subtype_val)
  have hBband : ∀ y : B, η (y : M) ∈ Icc a b := fun y => ⟨y.2.1.le, y.2.2.le⟩
  have hFa : ∀ y : B, f (Fb y) = 1 := by
    intro y
    change f (Φ (1 - f y) y) = 1
    rw [hfη _ (hBband y)]
    exact hmemL _ (hBband y)
  have hfac := contMDiff_levelSet_factor J f 1 hfJ hregc Fb hFb hFa
  have hGm : ∀ y ∈ Bset, ContMDiffAt I 𝓘(ℝ, MorseModel m) ∞ Gm y := by
    intro y hy
    have heq : (fun x : B => Gm x) = (fun x : B => (⟨Fb x, hFa x⟩ : LevelSetSpace f 1)) := by
      funext x
      apply Subtype.ext
      rw [hGm_val _ (hBband x)]
      change Φ (1 - η x) x = Φ (1 - f x) x
      rw [hfη _ (hBband x)]
    have h1 : ContMDiffAt J 𝓘(ℝ, MorseModel m) ∞ (fun x : B => Gm x) ⟨y, hy⟩ := by
      rw [heq]
      exact hfac ⟨y, hy⟩
    exact e.contMDiffAt_transContinuousLinearEquiv_left.mp (contMDiffAt_subtype_iff.mp h1)
  let prj : M → ↥({x | f x = 1} : Set M) × ℝ := fun y => (Gm y, η y)
  have hprj : ContMDiffOn I ((𝓘(ℝ, MorseModel m)).prod 𝓘(ℝ, ℝ)) ∞ prj Bset := fun y hy =>
    ((hGm y hy).prodMk (hηW.contMDiffAt (hW.mem_nhds (hbandW ⟨hy.1.le, hy.2.le⟩))))
      |>.contMDiffWithinAt
  have hηFm : ∀ z : ↥({x | f x = 1} : Set M) × ℝ, z.2 ∈ Icc a b → η (Fm z) = z.2 := by
    intro z hz
    have h1 := hval z.1 (by rw [hLη _ z.1.2]; exact h1mem) z.2 hz
    rw [hLη _ z.1.2] at h1
    exact h1
  let bc : PartialDiffeomorph I ((𝓘(ℝ, MorseModel m)).prod 𝓘(ℝ, ℝ)) M
      (↥({x | f x = 1} : Set M) × ℝ) ∞ :=
    { toFun := prj
      invFun := Fm
      source := Bset
      target := {z | a < z.2 ∧ z.2 < b}
      map_source' := fun y hy => hy
      map_target' := fun z hz => by
        change a < η (Fm z) ∧ η (Fm z) < b
        rw [hηFm z ⟨hz.1.le, hz.2.le⟩]
        exact hz
      left_inv' := fun y hy => by
        change Φ (η y - 1) (Gm y) = y
        rw [hGm_val y ⟨hy.1.le, hy.2.le⟩, ← hΦadd, show 1 - η y + (η y - 1) = 0 by ring, hΦ0]
      right_inv' := fun z hz => by
        have hz' : z.2 ∈ Icc a b := ⟨hz.1.le, hz.2.le⟩
        have h2 := hηFm z hz'
        refine Prod.ext (Subtype.ext ?_) h2
        change (Gm (Fm z) : M) = z.1
        rw [hGm_val _ (by rw [h2]; exact hz'), h2]
        change Φ (1 - z.2) (Φ (z.2 - 1) z.1) = z.1
        rw [← hΦadd, show z.2 - 1 + (1 - z.2) = 0 by ring, hΦ0]
      open_source := hBo
      open_target := (isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)
      contMDiffOn_toFun := hprj
      contMDiffOn_invFun := hFm.contMDiffOn }
  exact ⟨cs₁, hm₁, bc, rfl, rfl, fun y hy => ⟨hGm_val y ⟨hy.1.le, hy.2.le⟩, rfl⟩,
    fun _ => rfl⟩

theorem exists_openBand_levelChart [T2Space M] [SigmaCompactSpace M] {m : ℕ}
    (hdim : Module.finrank ℝ E = m + 1) {η : M → ℝ} (hη : Continuous η) {W : Set M}
    (hW : IsOpen W) (hηW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η W) {a b : ℝ} (hab : a < b)
    (ha1 : a ≤ 1) (h1b : 1 ≤ b) (hK : IsCompact (η ⁻¹' Icc a b)) (hKW : η ⁻¹' Icc a b ⊆ W)
    (hregη : ∀ x ∈ η ⁻¹' Icc a b, mfderiv I 𝓘(ℝ, ℝ) η x ≠ 0) {Φ : ℝ → M → M}
    (hΦc : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Φ q.1 q.2))
    (hΦadd : ∀ s t x, Φ (s + t) x = Φ t (Φ s x)) (hΦ0 : ∀ x, Φ 0 x = x)
    (hval : ∀ x, η x ∈ Icc a b → ∀ s ∈ Icc a b, η (Φ (s - η x) x) = s)
    (hne : ∃ x, η x = 1) :
    ∃ cs : ChartedSpace (MorseModel m) ↥({x | η x = 1} : Set M),
      letI := cs
      IsManifold 𝓘(ℝ, MorseModel m) ∞ ↥({x | η x = 1} : Set M) ∧
      ∃ bc : PartialDiffeomorph I (𝓘(ℝ, MorseModel m).prod 𝓘(ℝ, ℝ)) M
          (↥({x | η x = 1} : Set M) × ℝ) ∞,
        bc.source = {y | a < η y ∧ η y < b} ∧ bc.target = {z | a < z.2 ∧ z.2 < b} ∧
        (∀ y ∈ bc.source, ((bc y).1 : M) = Φ (1 - η y) y ∧ (bc y).2 = η y) ∧
        ∀ z, bc.symm z = Φ (z.2 - 1) z.1 := by
  obtain ⟨f, hf, ⟨O, hOo, hKO, -, hEq⟩, hlo, hhi⟩ :=
    exists_contMDiff_eqOn_band hη hW hηW hab hK hKW
  have hband : ∀ x, f x ∈ Icc a b ↔ η x ∈ Icc a b := fun x =>
    band_mem_Icc_iff hEq hKO hlo hhi
  have hfη : ∀ x, η x ∈ Icc a b → f x = η x := fun x hx => hEq (hKO hx)
  have hreg : ∀ x, f x ∈ Icc a b → ¬ IsCriticalPointAt I f x := by
    intro x hx hcrit
    have hx' : x ∈ η ⁻¹' Icc a b := (hband x).mp hx
    have hloc : f =ᶠ[𝓝 x] η := Filter.eventuallyEq_of_mem (hOo.mem_nhds (hKO hx')) hEq
    apply hregη x hx'
    change mfderiv I 𝓘(ℝ, ℝ) f x = 0 at hcrit
    rw [hloc.symm.mfderiv_eq, hcrit]
    exact ContinuousLinearMap.comp_zero _
  have hL : {x | f x = 1} = {x | η x = 1} :=
    Set.ext fun x => band_eq_iff hEq hKO hlo hhi ⟨ha1, h1b⟩
  obtain ⟨x₀, hx₀⟩ := hne
  exact openBandChart_aux hdim hf (fun x hx => hreg x (by rw [hx]; exact ⟨ha1, h1b⟩)) hη hW hηW
    ha1 h1b hKW hfη hΦc hΦadd hΦ0 hval hL (fun _ hx => hx) x₀ hx₀

end Chart

theorem interior_setOf_le_of_band_flow {X : Type*} [TopologicalSpace X] {η : X → ℝ}
    (hη : Continuous η) {Φ : ℝ → X → X} (hΦc : Continuous fun q : ℝ × X => Φ q.1 q.2)
    (hΦ0 : ∀ x, Φ 0 x = x) {a b ρ : ℝ} (hρ : ρ ∈ Ico a b)
    (hval : ∀ x, η x ∈ Icc a b → ∀ s ∈ Icc a b, η (Φ (s - η x) x) = s) :
    interior {x | η x ≤ ρ} = {x | η x < ρ} := by
  apply Subset.antisymm
  · intro y hy
    have hyle : η y ≤ ρ := (interior_subset hy : y ∈ {x | η x ≤ ρ})
    rcases lt_or_eq_of_le hyle with h | h
    · exact h
    · exfalso
      have hcont : Continuous fun s : ℝ => Φ s y :=
        hΦc.comp (continuous_id.prodMk continuous_const)
      have hnhds : (fun s : ℝ => Φ s y) ⁻¹' interior {x | η x ≤ ρ} ∈ 𝓝 (0 : ℝ) := by
        refine hcont.continuousAt.preimage_mem_nhds ?_
        rw [hΦ0]
        exact isOpen_interior.mem_nhds hy
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      set s := min (δ / 2) (b - ρ) with hs
      have hs0 : 0 < s := lt_min (half_pos hδ) (by linarith [hρ.2])
      have hsb : s ≤ b - ρ := min_le_right _ _
      have hsδ : s ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs0]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
      have hin : η (Φ s y) ≤ ρ := (interior_subset (hball hsδ) : Φ s y ∈ {x | η x ≤ ρ})
      have hyband : η y ∈ Icc a b := by rw [h]; exact ⟨hρ.1, hρ.2.le⟩
      have hval' := hval y hyband (ρ + s) ⟨by linarith [hρ.1], by linarith⟩
      rw [h, show ρ + s - ρ = s by ring] at hval'
      linarith
  · exact interior_maximal (fun x (hx : η x < ρ) => show η x ≤ ρ from le_of_lt hx)
      (isOpen_lt hη continuous_const)

section Riemannian

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SigmaCompactSpace M] [CompleteSpace M] in
theorem dist_flow_le_of_speed_bound (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) {Φ : ℝ → M → M}
    (hΦc : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Φ q.1 q.2)) (hΦ0 : ∀ x, Φ 0 x = x)
    {η : M → ℝ} {a b C : ℝ} (hC : 0 ≤ C)
    (hval : ∀ x, η x ∈ Icc a b → ∀ s ∈ Icc a b, η (Φ (s - η x) x) = s)
    (V : (x : M) → TangentSpace I x)
    (hvel : ∀ x t, η (Φ t x) ∈ Icc a b →
      HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ s x) t ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Φ t x))))
    (hspeed : ∀ y, η y ∈ Icc a b → √(g.inner y (V y) (V y)) ≤ C) :
    ∀ y, η y ∈ Icc a b → ∀ s, η y + s ∈ Icc a b → dist (Φ s y) y ≤ C * |s| := by
  intro y hy s hs
  have hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun u => Φ u y) :=
    hΦc.comp (contMDiff_id.prodMk contMDiff_const)
  have hlev : ∀ u, η y + u ∈ Icc a b → η (Φ u y) = η y + u := by
    intro u hu
    have h1 := hval y hy (η y + u) hu
    rwa [add_sub_cancel_left] at h1
  have hspeed' : ∀ u, η y + u ∈ Icc a b →
      √(g.inner (Φ u y) (mfderiv 𝓘(ℝ, ℝ) I (fun s => Φ s y) u 1)
        (mfderiv 𝓘(ℝ, ℝ) I (fun s => Φ s y) u 1)) ≤ C := by
    intro u hu
    have hin : η (Φ u y) ∈ Icc a b := by rw [hlev u hu]; exact hu
    have hd := (hvel y u hin).mfderiv
    erw [hd]
    convert hspeed _ hin using 4 <;> exact one_smul ℝ _
  have hseg : ∀ s₁ s₂, s₁ ≤ s₂ → η y + s₁ ∈ Icc a b → η y + s₂ ∈ Icc a b →
      dist (Φ s₁ y) (Φ s₂ y) ≤ C * (s₂ - s₁) := by
    intro s₁ s₂ h12 h1 h2
    have hb := DifferentialGeometry.Geometry.riemannianEDistOf_le_of_curve_speed_bound g h12
      (hsm.contMDiffOn.of_le (by norm_num)) (C := C) (by
        intro u hu
        exact hspeed' u ⟨by linarith [h1.1, hu.1], by linarith [h2.2, hu.2]⟩)
    rw [← ENNReal.ofReal_mul hC, riemannianEDistOf_eq_riemannianEDist g hEnorm,
      ← IsRiemannianManifold.out (I := I), edist_dist] at hb
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (sub_nonneg.mpr h12))).mp hb
  have hy0 : η y + 0 ∈ Icc a b := by rw [add_zero]; exact hy
  rcases le_total 0 s with h | h
  · have := hseg 0 s h hy0 hs
    rw [hΦ0, sub_zero, dist_comm] at this
    rwa [abs_of_nonneg h]
  · have := hseg s 0 h hs hy0
    rw [hΦ0, zero_sub] at this
    rwa [abs_of_nonpos h]

theorem exists_open_distance_ball_diffeomorph {m : ℕ} (hdim : Module.finrank ℝ E = m + 1)
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g) {p : M}
    {η : M → ℝ} {ε : ℝ≥0} {e : ℝ} (hε : (ε : ℝ) < 1 / 4) (he : e < 1 / 40)
    (hclose : ∀ x, |η x - dist p x| < e) (hlip : LipschitzWith ε (fun x => η x - dist p x))
    {W : Set M} (hW : IsOpen W) (hCW : ∀ x, 1 / 10 ≤ dist p x → dist p x ≤ 10 → x ∈ W)
    (hηW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η W)
    (hgrad : ∀ x, 1 / 10 ≤ dist p x → dist p x ≤ 10 →
      (1 - (ε : ℝ)) ^ 2 ≤ g.inner x (gradientFun (I := I) g η x) (gradientFun (I := I) g η x))
    {ρ : ℝ} (hρ : ρ ∈ Icc (1 / 5 : ℝ) 2) :
    ∃ J : PartialDiffeomorph I I M M ∞, J.source = interior {x | η x ≤ ρ} ∧
      J.target = Metric.ball p ρ ∧ (∀ x ∈ J.source, η x ≤ ρ - 2 * e → J x = x) ∧
      (∀ x ∈ J.source, dist (J x) x < 3 * e / (1 - ε)) ∧ p ∈ J.source ∧ J p = p := by
  exact DifferentialGeometry.Geometry.Metric.exists_open_distance_ball_diffeomorph hdim g hEnorm
    hε he hclose hlip hW hCW hηW hgrad hρ

end Riemannian

end DifferentialGeometry.Geometry.Collapse

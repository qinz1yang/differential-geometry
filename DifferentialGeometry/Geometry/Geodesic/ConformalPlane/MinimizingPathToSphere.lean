module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Topology.Separation.Hausdorff
public import DifferentialGeometry.Geometry.Geodesic.ConformalPlane.ArcReparametrization
public import DifferentialGeometry.Geometry.Geodesic.ConformalPlane.CompleteMinimizingGeodesic
public import DifferentialGeometry.Geometry.Geodesic.ConformalPlane.ConformalMetricComplete
public import DifferentialGeometry.Geometry.Geodesic.ConformalPlane.PositiveExtension
public import DifferentialGeometry.Geometry.Geodesic.ConformalPlane.SegmentDistanceEstimate
public import DifferentialGeometry.Topology.LevelSet.Connected

public section

set_option autoImplicit false

noncomputable section

open Set Filter Manifold
open scoped Topology ContDiff Manifold ENNReal

namespace DifferentialGeometry.Geometry

private lemma preimage_level_lt (d d' : ℂ → ℝ) (Ω : Set ℂ) (r : ℝ)
    (hmem : ∀ z ∈ Ω, d' z = d z) (hnmem : ∀ z ∉ Ω, d' z = r + 1) :
    {z : ℂ | d' z < r} = Ω ∩ d ⁻¹' Iio r := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio]
  by_cases hz : z ∈ Ω
  · rw [hmem z hz]
    exact ⟨fun h => ⟨hz, h⟩, fun h => h.2⟩
  · rw [hnmem z hz]
    exact ⟨fun h => absurd h (by linarith), fun h => absurd h.1 hz⟩

private lemma preimage_level_le (d d' : ℂ → ℝ) (Ω : Set ℂ) (r : ℝ)
    (hmem : ∀ z ∈ Ω, d' z = d z) (hnmem : ∀ z ∉ Ω, d' z = r + 1) :
    {z : ℂ | d' z ≤ r} = {z | z ∈ Ω ∧ d z ≤ r} := by
  ext z
  simp only [Set.mem_ofPred_eq]
  by_cases hz : z ∈ Ω
  · rw [hmem z hz, and_iff_right hz]
  · rw [hnmem z hz]
    exact ⟨fun h => absurd h (by linarith), fun h => absurd h.1 hz⟩

theorem exists_mem_sphere {Ω : Set ℂ} (hΩ : IsOpen Ω) {d : ℂ → ℝ} (hd : ContinuousOn d Ω)
    {p : ℂ} (hp : p ∈ Ω) {r : ℝ} (hpr : d p < r) (hK : IsCompact {z | z ∈ Ω ∧ d z ≤ r}) :
    ∃ y, y ∈ Ω ∧ d y = r := by
  classical
  let d' : ℂ → ℝ := fun z => if z ∈ Ω then d z else r + 1
  have hmem : ∀ z ∈ Ω, d' z = d z := fun z hz =>
    ite_eq_left hz
  have hnmem : ∀ z ∉ Ω, d' z = r + 1 := fun z hz =>
    ite_eq_right hz
  obtain ⟨y, hy⟩ := DifferentialGeometry.Topology.exists_eq_of_isCompact_sublevel
    (d := d') (r := r)
    (by rw [preimage_level_lt d d' Ω r hmem hnmem]
        exact hd.isOpen_inter_preimage hΩ isOpen_Iio)
    (by rw [preimage_level_le d d' Ω r hmem hnmem]; exact hK.isClosed)
    (by rw [preimage_level_le d d' Ω r hmem hnmem]; exact hK)
    (by rw [hmem p hp]; exact hpr)
  have hyΩ : y ∈ Ω := by
    by_contra hyΩ
    rw [hnmem y hyΩ] at hy
    linarith
  exact ⟨y, hyΩ, by rwa [hmem y hyΩ] at hy⟩

theorem mem_ball_of_avoid_sphere {Ω : Set ℂ} (hΩ : IsOpen Ω) {d : ℂ → ℝ}
    (hd : ContinuousOn d Ω) {r : ℝ} (hK : IsCompact {z | z ∈ Ω ∧ d z ≤ r}) {γ : ℝ → ℂ}
    (hγ : Continuous γ) {a b : ℝ} (hab : a < b) (hγa : γ a ∈ Ω ∧ d (γ a) < r)
    (havoid : ∀ t ∈ Ico a b, ¬ (γ t ∈ Ω ∧ d (γ t) = r)) :
    ∀ t ∈ Ico a b, γ t ∈ Ω ∧ d (γ t) < r := by
  classical
  let d' : ℂ → ℝ := fun z => if z ∈ Ω then d z else r + 1
  have hmem : ∀ z ∈ Ω, d' z = d z := fun z hz =>
    ite_eq_left hz
  have hnmem : ∀ z ∉ Ω, d' z = r + 1 := fun z hz =>
    ite_eq_right hz
  have hlt : ∀ t ∈ Ico a b, d' (γ t) < r := by
    refine DifferentialGeometry.Topology.mapsTo_of_avoid_levelSet
      (d := d') (r := r) (γ := γ) ?_ ?_ hγ hab ?_ ?_
    · rw [preimage_level_lt d d' Ω r hmem hnmem]
      exact hd.isOpen_inter_preimage hΩ isOpen_Iio
    · rw [preimage_level_le d d' Ω r hmem hnmem]
      exact hK.isClosed
    · rw [hmem (γ a) hγa.1]
      exact hγa.2
    · intro t ht heq
      by_cases htΩ : γ t ∈ Ω
      · exact havoid t ht ⟨htΩ, by rwa [hmem (γ t) htΩ] at heq⟩
      · rw [hnmem (γ t) htΩ] at heq
        linarith
  intro t ht
  have h := hlt t ht
  by_cases htΩ : γ t ∈ Ω
  · exact ⟨htΩ, by rwa [hmem (γ t) htΩ] at h⟩
  · rw [hnmem (γ t) htΩ] at h
    linarith

theorem exists_minimizing_path_to_sphere {Ω : Set ℂ} (hΩ : IsOpen Ω) {lam u d : ℂ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam Ω) (hu : ContDiffOn ℝ ∞ u Ω)
    (hlam0 : ∀ z ∈ Ω, 0 < lam z) (hu0 : ∀ z ∈ Ω, 0 < u z) (hd : ContinuousOn d Ω)
    (hseg : ∀ x y : ℂ, segment ℝ x y ⊆ Ω →
      d y ≤ d x + ∫ t in (0 : ℝ)..1, Real.sqrt (lam (x + t • (y - x))) * ‖y - x‖)
    {p : ℂ} (hp : p ∈ Ω) (hdp : d p = 0) {r : ℝ} (hr : 0 < r)
    (hK : IsCompact {z | z ∈ Ω ∧ d z ≤ r}) :
    ∃ (c : ℝ → ℂ) (L : ℝ) (ρt : ℂ → ℝ) (V : Set ℂ),
      IsOpen V ∧ {z | z ∈ Ω ∧ d z ≤ r} ⊆ V ∧ V ⊆ Ω ∧
      ContDiff ℝ ∞ ρt ∧ (∀ z, 0 < ρt z) ∧ (∀ z ∈ V, ρt z = u z * Real.sqrt (lam z)) ∧
      (∀ s ∈ Icc 0 L, ρt =ᶠ[𝓝 (c s)] fun z => u z * Real.sqrt (lam z)) ∧
      ContDiff ℝ ∞ c ∧ (∀ s, deriv c s ≠ 0) ∧ c 0 = p ∧ d (c L) = r ∧ r ≤ L ∧
      (∀ s ∈ Icc 0 L, c s ∈ Ω ∧ d (c s) ≤ r) ∧ (∀ s ∈ Ico 0 L, d (c s) < r) ∧
      (∀ s ∈ Icc 0 L, lam (c s) * ‖deriv c s‖ ^ 2 = 1) ∧
      (∀ η : ℝ → ℂ, ContDiff ℝ 1 η → η 0 = c 0 → η L = c L →
        ∫ s in (0 : ℝ)..L, ρt (c s) * ‖deriv c s‖ ≤ ∫ s in (0 : ℝ)..L, ρt (η s) * ‖deriv η s‖) := by
  have hKΩ : {z | z ∈ Ω ∧ d z ≤ r} ⊆ Ω := fun z hz => hz.1
  obtain ⟨χ, V, hχ, hV, hKV, hVΩ, hχ1, hχ01, hχc, hχΩ⟩ := exists_cutoff hΩ hK hKΩ
  set ρ : ℂ → ℝ := fun z => u z * Real.sqrt (lam z) with hρdef
  have hρ : ContDiffOn ℝ ∞ ρ Ω := hu.mul (hlam.sqrt fun z hz => (hlam0 z hz).ne')
  have hρ0 : ∀ z ∈ Ω, 0 < ρ z := fun z hz =>
    mul_pos (hu0 z hz) (Real.sqrt_pos.mpr (hlam0 z hz))
  set ρt : ℂ → ℝ := posExt χ ρ with hρtdef
  have hρt : ContDiff ℝ ∞ ρt := contDiff_posExt hΩ hχ hχΩ hρ
  have hρtpos : ∀ z, 0 < ρt z := posExt_pos hχΩ hχ01 hρ0
  have hρtV : ∀ z ∈ V, ρt z = ρ z := fun z hz => posExt_eq (hχ1 z hz)
  obtain ⟨δ, hδ, hδρ⟩ := exists_le_posExt hχΩ hχc hχ01 hρ.continuousOn hρ0
  have hf : ContDiff ℝ ∞ (fun z => Real.log (ρt z)) := hρt.log fun z => (hρtpos z).ne'
  set g := conformalEuclideanMetric (fun z => Real.log (ρt z)) hf with hgdef
  have hg : RiemannianMetricComplete (I := 𝓘(ℝ, ℂ)) g :=
    riemannianMetricComplete_conformal hρtpos hf hδ hδρ
  have hspeed : ∀ z v : ℂ, Real.sqrt (g.inner z v v) = ρt z * ‖v‖ :=
    sqrt_conformalEuclideanMetric_inner hρtpos hf
  have harcLen : ∀ (η : ℝ → ℂ) (a b : ℝ),
      Comparison.Variation.Curve.arcLength (I := 𝓘(ℝ, ℂ)) g η a b =
        ∫ t in a..b, ρt (η t) * ‖deriv η t‖ := by
    intro η a b
    unfold Comparison.Variation.Curve.arcLength
    refine intervalIntegral.integral_congr fun t _ => ?_
    change Real.sqrt (g.inner (η t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) η t (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) η t (1 : ℝ))) = ρt (η t) * ‖deriv η t‖
    rw [mfderiv_curve_complex, hspeed]
  obtain ⟨y₀, hy₀⟩ := exists_mem_sphere hΩ hd hp (by rw [hdp]; exact hr) hK
  have hSclosed : IsClosed ({z | z ∈ Ω ∧ d z ≤ r} ∩ d ⁻¹' {r}) :=
    ContinuousOn.preimage_isClosed_of_isClosed (hd.mono hKΩ) hK.isClosed isClosed_singleton
  have hScpt : IsCompact ({z | z ∈ Ω ∧ d z ≤ r} ∩ d ⁻¹' {r}) :=
    hK.of_isClosed_subset hSclosed inter_subset_left
  obtain ⟨y, hyS, hymin⟩ := hScpt.exists_isMinOn ⟨y₀, ⟨hy₀.1, hy₀.2.le⟩, hy₀.2⟩
    (continuous_riemannianEDistOf g p).continuousOn
  have hyd : d y = r := hyS.2
  have hpy : p ≠ y := by
    intro h
    rw [← h, hdp] at hyd
    exact hr.ne hyd
  have : T2Space (TangentBundle 𝓘(ℝ, ℂ) ℂ) := by
    have : T2Space (ModelProd ℂ ℂ) := inferInstanceAs (T2Space (ℂ × ℂ))
    exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).isEmbedding.t2Space
  have := neZero_finrank_complex
  obtain ⟨γ, Lh, hLh, hγ0, hγL, hγsm, hunit, hmin, hdist, hdle⟩ :=
    exists_minimizing_geodesic_of_complete g hg p y hpy
  have hγ : ContDiff ℝ ∞ γ := contMDiff_iff_contDiff.mp hγsm
  have hγ1 : ContDiff ℝ 1 γ := hγ.of_le (by simp)
  have havoid : ∀ t ∈ Ico 0 Lh, ¬ (γ t ∈ Ω ∧ d (γ t) = r) := by
    rintro t ht ⟨h1, h2⟩
    have hmem : γ t ∈ {z | z ∈ Ω ∧ d z ≤ r} ∩ d ⁻¹' {r} := ⟨⟨h1, h2.le⟩, h2⟩
    have h3 : riemannianEDistOf g p y ≤ riemannianEDistOf g p (γ t) :=
      isMinOn_iff.mp hymin _ hmem
    have h4 := hdle t (Ico_subset_Icc_self ht)
    rw [hdist] at h3
    have h5 := (ENNReal.ofReal_le_ofReal_iff ht.1).mp (h3.trans h4)
    exact absurd ht.2 (not_lt.mpr h5)
  have hball := mem_ball_of_avoid_sphere hΩ hd hK hγ.continuous hLh
    ⟨by rw [hγ0]; exact hp, by rw [hγ0, hdp]; exact hr⟩ havoid
  have hγK : ∀ t ∈ Icc 0 Lh, γ t ∈ Ω ∧ d (γ t) ≤ r := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h, hγL]
      exact hyS.1
    · exact ⟨(hball t ⟨ht.1, h⟩).1, (hball t ⟨ht.1, h⟩).2.le⟩
  have hγspeed : ∀ t, ρt (γ t) * ‖deriv γ t‖ = 1 := by
    intro t
    have h := hunit t
    rw [mfderiv_curve_complex] at h
    rw [← hspeed, h, Real.sqrt_one]
  have hγreg : ∀ t, deriv γ t ≠ 0 := by
    intro t h0
    have h := hγspeed t
    rw [h0, norm_zero, mul_zero] at h
    exact zero_ne_one h
  have hut : ContDiff ℝ ∞ (posExt χ u) := contDiff_posExt hΩ hχ hχΩ hu
  have hutpos : ∀ z, 0 < posExt χ u z := posExt_pos hχΩ hχ01 hu0
  obtain ⟨C, hC⟩ := exists_posExt_le hχΩ hχc hχ01 hu.continuousOn
  have hCpos : 0 < C := (hutpos 0).trans_le (hC 0)
  set w : ℝ → ℝ := fun t => (posExt χ u (γ t))⁻¹ with hwdef
  have hw : ContDiff ℝ ∞ w := (hut.comp hγ).inv fun t => (hutpos _).ne'
  have hwc : ∀ t, C⁻¹ ≤ w t := fun t => inv_anti₀ (hutpos _) (hC _)
  have hwpos : ∀ t, 0 < w t := fun t => inv_pos.mpr (hutpos _)
  obtain ⟨σ, τ, hσsm, hτsm, hστ, hτσ, hσd, hτd, hσmono, hτmono, hσ0⟩ :=
    exists_reparam hw (inv_pos.mpr hCpos) hwc
  have hτ0 : τ 0 = 0 := by
    have h := hτσ 0
    rwa [hσ0] at h
  set L : ℝ := σ Lh with hLdef
  have hτL : τ L = Lh := hτσ Lh
  set c : ℝ → ℂ := fun s => γ (τ s) with hcdef
  have hτIcc : ∀ s ∈ Icc 0 L, τ s ∈ Icc 0 Lh := fun s hs =>
    ⟨hτ0 ▸ hτmono.monotone hs.1, hτL ▸ hτmono.monotone hs.2⟩
  have hτIco : ∀ s ∈ Ico 0 L, τ s ∈ Ico 0 Lh := fun s hs =>
    ⟨hτ0 ▸ hτmono.monotone hs.1, hτL ▸ hτmono hs.2⟩
  have hc : ContDiff ℝ ∞ c := hγ.comp hτsm
  have hc1 : ContDiff ℝ 1 c := hc.of_le (by simp)
  have hc0 : c 0 = p := by simp only [hcdef, hτ0, hγ0]
  have hcL : c L = y := by simp only [hcdef, hτL, hγL]
  have hcσ : c ∘ σ = γ := funext fun t => by simp only [hcdef, Function.comp_apply, hτσ]
  have hcd : ∀ s, deriv c s = (w (τ s))⁻¹ • deriv γ (τ s) := fun s =>
    ((hγ1.differentiable one_ne_zero (τ s)).hasDerivAt.scomp s (hτd s)).deriv
  have hcreg : ∀ s, deriv c s ≠ 0 := fun s => by
    rw [hcd]
    exact smul_ne_zero (inv_ne_zero (hwpos _).ne') (hγreg _)
  have hcIcc : ∀ s ∈ Icc 0 L, c s ∈ Ω ∧ d (c s) ≤ r := fun s hs => hγK _ (hτIcc s hs)
  have harc : ∀ s ∈ Icc 0 L, lam (c s) * ‖deriv c s‖ ^ 2 = 1 := by
    intro s hs
    have ht := hτIcc s hs
    have hΩt := (hγK _ ht).1
    have hVt : γ (τ s) ∈ V := hKV (hγK _ ht)
    have hwt : (w (τ s))⁻¹ = u (γ (τ s)) := by
      rw [hwdef, inv_inv, posExt_eq (hχ1 _ hVt)]
    have h1 := hγspeed (τ s)
    rw [hρtV _ hVt] at h1
    have hsq : Real.sqrt (lam (γ (τ s))) ^ 2 = lam (γ (τ s)) := Real.sq_sqrt (hlam0 _ hΩt).le
    rw [hcd, hwt, norm_smul, Real.norm_eq_abs, abs_of_pos (hu0 _ hΩt)]
    change lam (γ (τ s)) * (u (γ (τ s)) * ‖deriv γ (τ s)‖) ^ 2 = 1
    have h2 : lam (γ (τ s)) * (u (γ (τ s)) * ‖deriv γ (τ s)‖) ^ 2 =
        (u (γ (τ s)) * Real.sqrt (lam (γ (τ s))) * ‖deriv γ (τ s)‖) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, hsq]
      ring
    rw [h2]
    change (ρ (γ (τ s)) * ‖deriv γ (τ s)‖) ^ 2 = 1
    rw [h1, one_pow]
  have hL0 : 0 ≤ L := by
    rw [hLdef, ← hσ0]
    exact hσmono.monotone hLh.le
  have hrL : r ≤ L := by
    have h := le_add_integral_of_segment hΩ hlam.continuousOn hd hseg hc1 hL0
      fun s hs => (hcIcc s hs).1
    have hint : ∫ s in (0 : ℝ)..L, Real.sqrt (lam (c s)) * ‖deriv c s‖ = L := by
      have hcongr : ∫ s in (0 : ℝ)..L, Real.sqrt (lam (c s)) * ‖deriv c s‖ =
          ∫ _s in (0 : ℝ)..L, (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le hL0] at hs
        have hΩs := (hcIcc s hs).1
        change Real.sqrt (lam (c s)) * ‖deriv c s‖ = 1
        rw [← Real.sqrt_sq (norm_nonneg (deriv c s)), ← Real.sqrt_mul (hlam0 _ hΩs).le,
          harc s hs, Real.sqrt_one]
      rw [hcongr]
      simp
    rw [hcL, hyd, hc0, hdp, hint] at h
    linarith
  have hloc : ∀ s ∈ Icc 0 L, ρt =ᶠ[𝓝 (c s)] fun z => u z * Real.sqrt (lam z) := fun s hs =>
    Filter.eventuallyEq_of_mem (hV.mem_nhds (hKV (hcIcc s hs))) fun z hz => hρtV z hz
  refine ⟨c, L, ρt, V, hV, hKV, hVΩ, hρt, hρtpos, hρtV, hloc, hc, hcreg, hc0,
    by rw [hcL]; exact hyd, hrL, hcIcc, fun s hs => (hball _ (hτIco s hs)).2, harc, ?_⟩
  intro η hη hη0 hηL
  have hηh : ContDiff ℝ 1 (η ∘ σ) := hη.comp (hσsm.of_le (by simp))
  have hηh0 : (η ∘ σ) 0 = γ 0 := by
    simp only [Function.comp_apply, hσ0, hη0, hc0, hγ0]
  have hηhL : (η ∘ σ) Lh = γ Lh := by
    change η L = γ Lh
    rw [hηL, hcL, hγL]
  have h1 := hmin (η ∘ σ) hηh.contMDiff.contMDiffOn hηh0 hηhL
  rw [harcLen γ 0 Lh, harcLen (η ∘ σ) 0 Lh] at h1
  have e1 := weightedLength_comp (Ω := univ) hρt.continuous.continuousOn hσd hw.continuous
    hwpos hη hLh.le (fun _ _ => mem_univ _)
  have e2 := weightedLength_comp (Ω := univ) hρt.continuous.continuousOn hσd hw.continuous
    hwpos hc1 hLh.le (fun _ _ => mem_univ _)
  rw [hcσ] at e2
  rw [hσ0] at e1 e2
  change ∫ t in (0 : ℝ)..Lh, ρt ((η ∘ σ) t) * ‖deriv (η ∘ σ) t‖ =
    ∫ s in (0 : ℝ)..L, ρt (η s) * ‖deriv η s‖ at e1
  change ∫ t in (0 : ℝ)..Lh, ρt (γ t) * ‖deriv γ t‖ =
    ∫ s in (0 : ℝ)..L, ρt (c s) * ‖deriv c s‖ at e2
  rw [← e1, ← e2]
  exact h1

theorem weightedLength_le_local {u lam ρt : ℂ → ℝ} {V : Set ℂ}
    (hρtV : ∀ z ∈ V, ρt z = u z * Real.sqrt (lam z)) {c : ℝ → ℂ} {L : ℝ} (hL : 0 ≤ L)
    (hcV : ∀ s ∈ Icc 0 L, c s ∈ V)
    (hmin : ∀ η : ℝ → ℂ, ContDiff ℝ 1 η → η 0 = c 0 → η L = c L →
      ∫ s in (0 : ℝ)..L, ρt (c s) * ‖deriv c s‖ ≤ ∫ s in (0 : ℝ)..L, ρt (η s) * ‖deriv η s‖)
    (η : ℝ → ℂ) (hη : ContDiff ℝ 1 η) (hηV : ∀ s ∈ Icc 0 L, η s ∈ V) (h0 : η 0 = c 0)
    (h1 : η L = c L) :
    ∫ s in (0 : ℝ)..L, u (c s) * Real.sqrt (lam (c s)) * ‖deriv c s‖ ≤
      ∫ s in (0 : ℝ)..L, u (η s) * Real.sqrt (lam (η s)) * ‖deriv η s‖ := by
  have e : ∀ ζ : ℝ → ℂ, (∀ s ∈ Icc 0 L, ζ s ∈ V) →
      ∫ s in (0 : ℝ)..L, ρt (ζ s) * ‖deriv ζ s‖ =
        ∫ s in (0 : ℝ)..L, u (ζ s) * Real.sqrt (lam (ζ s)) * ‖deriv ζ s‖ := by
    intro ζ hζ
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hL] at hs
    simp only [hρtV _ (hζ s hs)]
  rw [← e c hcV, ← e η hηV]
  exact hmin η hη h0 h1

theorem exists_minimizing_path_to_sphere_local {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {lam u d : ℂ → ℝ} (hlam : ContDiffOn ℝ ∞ lam Ω) (hu : ContDiffOn ℝ ∞ u Ω)
    (hlam0 : ∀ z ∈ Ω, 0 < lam z) (hu0 : ∀ z ∈ Ω, 0 < u z) (hd : ContinuousOn d Ω)
    (hseg : ∀ x y : ℂ, segment ℝ x y ⊆ Ω →
      d y ≤ d x + ∫ t in (0 : ℝ)..1, Real.sqrt (lam (x + t • (y - x))) * ‖y - x‖)
    {p : ℂ} (hp : p ∈ Ω) (hdp : d p = 0) {r : ℝ} (hr : 0 < r)
    (hK : IsCompact {z | z ∈ Ω ∧ d z ≤ r}) :
    ∃ (c : ℝ → ℂ) (L : ℝ) (U₀ : Set ℂ),
      IsOpen U₀ ∧ {z | z ∈ Ω ∧ d z ≤ r} ⊆ U₀ ∧ U₀ ⊆ Ω ∧
      ContDiff ℝ ∞ c ∧ c 0 = p ∧ d (c L) = r ∧ r ≤ L ∧
      (∀ s ∈ Icc 0 L, c s ∈ Ω ∧ d (c s) ≤ r) ∧ (∀ s ∈ Ico 0 L, d (c s) < r) ∧
      (∀ s ∈ Icc 0 L, lam (c s) * ‖deriv c s‖ ^ 2 = 1) ∧
      (∀ η : ℝ → ℂ, ContDiff ℝ 1 η → (∀ s ∈ Icc 0 L, η s ∈ U₀) → η 0 = c 0 → η L = c L →
        ∫ s in (0 : ℝ)..L, u (c s) * Real.sqrt (lam (c s)) * ‖deriv c s‖ ≤
          ∫ s in (0 : ℝ)..L, u (η s) * Real.sqrt (lam (η s)) * ‖deriv η s‖) := by
  obtain ⟨c, L, ρt, V, hV, hKV, hVΩ, -, -, hρtV, -, hc, -, hc0, hcL, hrL, hcK, hfirst, harc,
    hmin⟩ := exists_minimizing_path_to_sphere hΩ hlam hu hlam0 hu0 hd hseg hp hdp hr hK
  refine ⟨c, L, V, hV, hKV, hVΩ, hc, hc0, hcL, hrL, hcK, hfirst, harc, fun η hη hηV h0 h1 =>
    weightedLength_le_local hρtV (hr.le.trans hrL) (fun s hs => hKV (hcK s hs)) hmin η hη hηV
      h0 h1⟩

end DifferentialGeometry.Geometry

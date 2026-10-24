import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import DifferentialGeometry.Topology.Manifold.BoundaryCollar.ChartField
import DifferentialGeometry.Geometry.Boundary.LocalFlow
import DifferentialGeometry.Geometry.Boundary.CollarCoordinates
import DifferentialGeometry.Geometry.Boundary.Manifold.Basic

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open DifferentialGeometry.Manifold.BoundaryCollar
open scoped ContDiff
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace DifferentialGeometry.Geometry.Boundary

private theorem hasDerivWithinAt_chartField
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    (p : M) {V : (y : M) → TangentSpace I y} {γ : ℝ → M} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ V s) {t : ℝ} (ht : t ∈ s)
    (hsrc : γ t ∈ (extChartAt I p).source) :
    HasDerivWithinAt ((extChartAt I p) ∘ γ)
      (chartField I p V (extChartAt I p (γ t))) s t := by
  have hsrc' : γ t ∈ (chartAt H p).source := by simpa only [extChartAt_source] using hsrc
  have he : chartField I p V (extChartAt I p (γ t)) =
      (show E →L[ℝ] E from mfderiv I 𝓘(ℝ, E) (extChartAt I p) (γ t)) (V (γ t)) := by
    let Q : M → E := fun y => (mfderiv I 𝓘(ℝ, E) (extChartAt I p) y) (V y)
    have hh : chartField I p V (extChartAt I p (γ t)) =
        Q ((extChartAt I p).symm (extChartAt I p (γ t))) :=
      chartField_eq_mfderiv I p V ((extChartAt I p).map_source hsrc)
    rw [(extChartAt I p).left_inv hsrc] at hh
    exact hh
  apply hasDerivWithinAt_iff_hasFDerivWithinAt.mpr
  apply HasMFDerivWithinAt.hasFDerivWithinAt
  apply (HasMFDerivWithinAt.comp t ((mdifferentiableAt_extChartAt (I := I) hsrc').hasMFDerivAt.hasMFDerivWithinAt)
    (hγ t ht) (Set.subset_preimage_image _ _)).congr_mfderiv
  apply ContinuousLinearMap.ext
  intro a
  change ℝ at a
  let L : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) (extChartAt I p) (γ t)
  let v : E := V (γ t)
  change L (a • v) = a • chartField I p V (extChartAt I p (γ t))
  rw [map_smul]
  exact congrArg (fun w : E => a • w) he.symm

private theorem isMIntegralCurveOn_Icc_local_unique
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [CompleteSpace E]
    {V : (y : M) → TangentSpace I y}
    (hV : ContMDiff I I.tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle I M)))
    {b : ℝ} (hb : 0 < b) {γ η : ℝ → M}
    (hγ : IsMIntegralCurveOn γ V (Icc (0 : ℝ) b))
    (hη : IsMIntegralCurveOn η V (Icc (0 : ℝ) b)) (he : γ 0 = η 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ b ∧ EqOn γ η (Icc (0 : ℝ) δ) := by
  let p := γ 0
  let e := extChartAt I p
  let X := e ∘ γ
  let Y := e ∘ η
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) b := ⟨le_rfl, hb.le⟩
  have hdiff : ContDiffWithinAt ℝ 1 (chartField I p V) (range I) (e p) :=
    (((contDiffOn_chartField I p hV) (e p) (mem_extChartAt_target p)).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin p)).of_le (by norm_num)
  obtain ⟨K, S, hS, hLip⟩ := hdiff.exists_lipschitzOnWith I.convex_range
  have hγsrc : ∀ᶠ t in 𝓝[Icc (0 : ℝ) b] 0, γ t ∈ e.source :=
    (hγ.continuousWithinAt hzero) (extChartAt_source_mem_nhds p)
  have hηsrc : ∀ᶠ t in 𝓝[Icc (0 : ℝ) b] 0, η t ∈ e.source := by
    apply (hη.continuousWithinAt hzero)
    rw [← he]
    exact extChartAt_source_mem_nhds p
  have hX : ContinuousWithinAt X (Icc (0 : ℝ) b) 0 :=
    (continuousAt_extChartAt p).comp_continuousWithinAt (hγ.continuousWithinAt hzero)
  have hY : ContinuousWithinAt Y (Icc (0 : ℝ) b) 0 := by
    apply ContinuousAt.comp_continuousWithinAt _ (hη.continuousWithinAt hzero)
    rw [← he]
    exact continuousAt_extChartAt p
  have hXmem : ∀ᶠ t in 𝓝[Icc (0 : ℝ) b] 0, X t ∈ S :=
    (hX.tendsto_nhdsWithin (t := range I) (fun t _ => ⟨chartAt H p (γ t), rfl⟩)) hS
  have hYmem : ∀ᶠ t in 𝓝[Icc (0 : ℝ) b] 0, Y t ∈ S := by
    apply (hY.tendsto_nhdsWithin (t := range I) (fun t _ => ⟨chartAt H p (η t), rfl⟩))
    simpa only [Y, comp_apply, ← he] using hS
  obtain ⟨r, hr, hgood⟩ := Metric.mem_nhdsWithin_iff.mp
    (hγsrc.and (hηsrc.and (hXmem.and hYmem)))
  let δ := min (b / 2) (r / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδb : δ ≤ b := (min_le_left _ _).trans (by linarith)
  have hδr : δ < r := (min_le_right _ _).trans_lt (by linarith)
  have hsub : Icc (0 : ℝ) δ ⊆ Icc (0 : ℝ) b := Icc_subset_Icc le_rfl hδb
  have hsmall : ∀ t ∈ Icc (0 : ℝ) δ,
      γ t ∈ e.source ∧ η t ∈ e.source ∧ X t ∈ S ∧ Y t ∈ S := by
    intro t ht
    apply hgood
    refine ⟨?_, hsub ht⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have htime : ∀ t ∈ Ico (0 : ℝ) δ, Icc (0 : ℝ) b ∈ 𝓝[Ici t] t := by
    intro t ht
    exact mem_of_superset (Icc_mem_nhdsGE (ht.2.trans_le hδb))
      (Icc_subset_Icc ht.1 le_rfl)
  have hXd : ∀ t ∈ Ico (0 : ℝ) δ,
      HasDerivWithinAt X (chartField I p V (X t)) (Ici t) t := by
    intro t ht
    exact (hasDerivWithinAt_chartField I p hγ (hsub ⟨ht.1, ht.2.le⟩)
      (hsmall t ⟨ht.1, ht.2.le⟩).1).mono_of_mem_nhdsWithin (htime t ht)
  have hYd : ∀ t ∈ Ico (0 : ℝ) δ,
      HasDerivWithinAt Y (chartField I p V (Y t)) (Ici t) t := by
    intro t ht
    exact (hasDerivWithinAt_chartField I p hη (hsub ⟨ht.1, ht.2.le⟩)
      (hsmall t ⟨ht.1, ht.2.le⟩).2.1).mono_of_mem_nhdsWithin (htime t ht)
  have hXY : EqOn X Y (Icc (0 : ℝ) δ) :=
    ODE_solution_unique_of_mem_Icc_right (fun _ _ => hLip)
      ((continuousOn_extChartAt p).comp (hγ.continuousOn.mono hsub)
        (fun t ht => (hsmall t ht).1)) hXd
      (fun t ht => (hsmall t ⟨ht.1, ht.2.le⟩).2.2.1)
      ((continuousOn_extChartAt p).comp (hη.continuousOn.mono hsub)
        (fun t ht => (hsmall t ht).2.1)) hYd
      (fun t ht => (hsmall t ⟨ht.1, ht.2.le⟩).2.2.2) (congrArg e he)
  refine ⟨δ, hδ, hδb, ?_⟩
  intro t ht
  exact e.injOn (hsmall t ht).1 (hsmall t ht).2.1 (hXY ht)

private theorem isMIntegralCurveOn_Icc_unique_of_interior
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [T2Space M] [CompleteSpace E]
    {V : (y : M) → TangentSpace I y}
    (hV : ContMDiff I I.tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle I M)))
    {b : ℝ} (hb : 0 < b) {γ η : ℝ → M}
    (hγ : IsMIntegralCurveOn γ V (Icc (0 : ℝ) b))
    (hη : IsMIntegralCurveOn η V (Icc (0 : ℝ) b))
    (hi : ∀ t ∈ Ioo (0 : ℝ) b, I.IsInteriorPoint (γ t))
    (he : γ 0 = η 0) : EqOn γ η (Icc (0 : ℝ) b) := by
  obtain ⟨δ, hδ, hδb, hlocal⟩ := isMIntegralCurveOn_Icc_local_unique I hV hb hγ hη he
  have htime : δ / 2 ∈ Ioo (0 : ℝ) b := ⟨by positivity, by linarith⟩
  have hsame : γ (δ / 2) = η (δ / 2) := hlocal ⟨by positivity, by linarith⟩
  have hopen : EqOn γ η (Ioo (0 : ℝ) b) :=
    isMIntegralCurveOn_Ioo_eqOn_of_contMDiff htime hi (hV.of_le (by norm_num))
      (hγ.mono Ioo_subset_Icc_self) (hη.mono Ioo_subset_Icc_self) hsame
  apply hopen.of_subset_closure hγ.continuousOn hη.continuousOn Ioo_subset_Icc_self
  rw [closure_Ioo hb.ne]

private theorem isMIntegralCurveOn_reverse
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H)
    {V : (y : M) → TangentSpace I y} {γ : ℝ → M} {b : ℝ}
    (hγ : IsMIntegralCurveOn γ V (Icc (0 : ℝ) b)) :
    IsMIntegralCurveOn (fun t => γ (b - t)) (-V) (Icc (0 : ℝ) b) := by
  have hh := ((hγ.comp_mul (-1)).comp_add (-b)).mono
    (show Icc (0 : ℝ) b ⊆ {t | (t + -b) * -1 ∈ Icc (0 : ℝ) b} from by
      intro t ht
      change 0 ≤ (t + -b) * -1 ∧ (t + -b) * -1 ≤ b
      constructor <;> linarith [ht.1, ht.2])
  simpa only [comp_def, mul_neg_one, neg_add, neg_neg, neg_add_eq_sub, neg_one_smul] using hh

private theorem isMIntegralCurveOn_Icc_unique_of_interior_of_eq_right
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [T2Space M] [CompleteSpace E]
    {V : (y : M) → TangentSpace I y}
    (hV : ContMDiff I I.tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle I M)))
    {b : ℝ} (hb : 0 < b) {γ η : ℝ → M}
    (hγ : IsMIntegralCurveOn γ V (Icc (0 : ℝ) b))
    (hη : IsMIntegralCurveOn η V (Icc (0 : ℝ) b))
    (hi : ∀ t ∈ Ioo (0 : ℝ) b, I.IsInteriorPoint (γ t))
    (he : γ b = η b) : EqOn γ η (Icc (0 : ℝ) b) := by
  obtain ⟨δ, hδ, hδb, hlocal⟩ := isMIntegralCurveOn_Icc_local_unique I hV.neg_section hb
    (isMIntegralCurveOn_reverse I hγ) (isMIntegralCurveOn_reverse I hη)
    (by simpa only [sub_zero] using he)
  have htime : b - δ / 2 ∈ Ioo (0 : ℝ) b := ⟨by linarith, by linarith⟩
  have hsame : γ (b - δ / 2) = η (b - δ / 2) := hlocal ⟨by positivity, by linarith⟩
  have hopen : EqOn γ η (Ioo (0 : ℝ) b) :=
    isMIntegralCurveOn_Ioo_eqOn_of_contMDiff htime hi (hV.of_le (by norm_num))
      (hγ.mono Ioo_subset_Icc_self) (hη.mono Ioo_subset_Icc_self) hsame
  apply hopen.of_subset_closure hγ.continuousOn hη.continuousOn Ioo_subset_Icc_self
  rw [closure_Ioo hb.ne]

private theorem time_le_of_boundary_flow_eq
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H)
    [IsManifold I ∞ M] [T2Space M] [CompleteSpace E]
    {V : (y : M) → TangentSpace I y}
    (hV : ContMDiff I I.tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle I M)))
    {U : Set M} {ε : ℝ} {F : M × ℝ → M}
    (hzero : ∀ y ∈ U, F (y, 0) = y)
    (hcurve : ∀ y ∈ U, IsMIntegralCurveOn (fun t => F (y, t)) V (Icc (0 : ℝ) ε))
    (hi : ∀ y ∈ U, ∀ t ∈ Ioc (0 : ℝ) ε, I.IsInteriorPoint (F (y, t)))
    {p q : M} (hpU : p ∈ U) (hqU : q ∈ U) (hq : I.IsBoundaryPoint q)
    {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) ε) (hs : s ∈ Icc (0 : ℝ) ε)
    (he : F (p, t) = F (q, s)) : t ≤ s := by
  by_contra hn
  have hst : s < t := lt_of_not_ge hn
  have hqnot := (I.isBoundaryPoint_iff_not_isInteriorPoint q).mp hq
  by_cases hs0 : s = 0
  · rw [hs0, hzero q hqU] at he
    have hpint := hi p hpU t ⟨by linarith [hs.1], ht.2⟩
    rw [he] at hpint
    exact hqnot hpint
  · have hsp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    have hshift := ((hcurve p hpU).comp_add (t - s)).mono
      (show Icc (0 : ℝ) s ⊆ {u | u + (t - s) ∈ Icc (0 : ℝ) ε} from by
        intro u hu
        change 0 ≤ u + (t - s) ∧ u + (t - s) ≤ ε
        constructor <;> linarith [hu.1, hu.2, ht.2])
    have hfinal : ((fun u => F (p, u)) ∘ (fun u => u + (t - s))) s = F (q, s) := by
      change F (p, s + (t - s)) = F (q, s)
      rwa [show s + (t - s) = t by ring]
    have heq := isMIntegralCurveOn_Icc_unique_of_interior_of_eq_right I hV hsp hshift
      ((hcurve q hqU).mono (Icc_subset_Icc le_rfl hs.2))
      (fun u hu => hi p hpU (u + (t - s)) ⟨by linarith [hu.1], by linarith [hu.2, ht.2]⟩)
      hfinal
    have he0 := heq (show (0 : ℝ) ∈ Icc (0 : ℝ) s from ⟨le_rfl, hsp.le⟩)
    change F (p, 0 + (t - s)) = F (q, 0) at he0
    rw [zero_add, hzero q hqU] at he0
    have hpint := hi p hpU (t - s) ⟨by linarith, by linarith [hs.1, ht.2]⟩
    rw [he0] at hpint
    exact hqnot hpint

theorem boundary_flow_injective
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    [hI : HasSmoothBoundary E H I] [IsManifold I ∞ M] [T2Space M]
    {V : (y : M) → TangentSpace I y}
    (hV : ContMDiff I I.tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle I M)))
    {U : Set M} (hKU : I.boundary M ⊆ U) {ε : ℝ} {F : M × ℝ → M}
    (hzero : ∀ y ∈ U, F (y, 0) = y)
    (hcurve : ∀ y ∈ U, IsMIntegralCurveOn (fun t => F (y, t)) V (Icc (0 : ℝ) ε))
    (hi : ∀ y ∈ U, ∀ t ∈ Ioc (0 : ℝ) ε, I.IsInteriorPoint (F (y, t))) :
    Injective (fun q : BoundaryManifold I M × Icc (0 : ℝ) ε =>
      F ((q.1 : M), (q.2 : ℝ))) := by
  have _ := hI
  rintro ⟨p, t⟩ ⟨q, s⟩ he
  have hts : (t : ℝ) = s := le_antisymm
    (time_le_of_boundary_flow_eq I hV hzero hcurve hi (hKU p.2) (hKU q.2) q.2 t.2 s.2 he)
    (time_le_of_boundary_flow_eq I hV hzero hcurve hi (hKU q.2) (hKU p.2) p.2 s.2 t.2 he.symm)
  have hts' : t = s := Subtype.ext hts
  subst s
  have hpq : (p : M) = q := by
    by_cases ht0 : (t : ℝ) = 0
    · simpa only [ht0, hzero p (hKU p.2), hzero q (hKU q.2)] using he
    · have htp : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) ε := Icc_subset_Icc le_rfl t.2.2
      have heq := isMIntegralCurveOn_Icc_unique_of_interior_of_eq_right I hV htp
        ((hcurve p (hKU p.2)).mono hsub) ((hcurve q (hKU q.2)).mono hsub)
        (fun s hs => hi p (hKU p.2) s ⟨hs.1, hs.2.le.trans t.2.2⟩) he
      simpa only [hzero p (hKU p.2), hzero q (hKU q.2)] using heq ⟨le_rfl, htp.le⟩
  exact Prod.ext (Subtype.ext hpq) rfl

theorem exists_boundary_flow_rightInverse
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    [hI : HasSmoothBoundary E H I] [IsManifold I ∞ M] [T2Space M]
    {p : M} (hp : I.IsBoundaryPoint p) {V : (y : M) → TangentSpace I y}
    (hV : ContMDiff I I.tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle I M)))
    (hinward : let b : BoundaryManifold I M := ⟨p, hp⟩
      ∃ (w : TangentSpace hI.boundaryI b) (c : ℝ), 0 < c ∧
        V p = boundaryInclusionMfderiv b w + c • inwardCoord b)
    {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) {ε : ℝ} (hε : 0 < ε)
    {F : M × ℝ → M} (hzero : ∀ q ∈ U, F (q, 0) = q)
    (hcurve : ∀ q ∈ U, IsMIntegralCurveOn (fun t => F (q, t)) V (Icc (0 : ℝ) ε))
    (hi : ∀ q ∈ U, ∀ t ∈ Ioc (0 : ℝ) ε, I.IsInteriorPoint (F (q, t))) :
    ∃ O : Opens M, p ∈ O ∧ ∃ R : M → M × ℝ,
      ContMDiffOn I (I.prod 𝓘(ℝ)) ∞ R O ∧
      ∀ y ∈ O, (R y).1 ∈ U ∧ I.IsBoundaryPoint (R y).1 ∧
        (R y).2 ∈ Ico (0 : ℝ) ε ∧ F (R y) = y := by
  have _ := hi
  let x : BoundaryManifold I M := ⟨p, hp⟩
  obtain ⟨ε₀, hε₀, V₀, hV₀, hpV₀, Φ, hzeroΦ, hΦ, hcurveΦ, hiΦ⟩ :=
    exists_inward_localFlow hV x hinward
  let τ := min (ε₀ / 2) (ε / 2)
  have hτ : 0 < τ := lt_min (half_pos hε₀) (half_pos hε)
  have hτε : τ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hτε₀ : τ < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  let B : Set (BoundaryManifold I M) := {z | (z : M) ∈ V₀ ∩ U}
  have hB : IsOpen B := hV₀.inter hU |>.preimage continuous_subtype_val
  have hxB : x ∈ B := ⟨hpV₀, hpU⟩
  let φ : BoundaryManifold I M × ℝ → M := fun z => Φ (z.1, z.2)
  have hφ : ContMDiffOn (hI.boundaryI.prod 𝓘(ℝ)) I ∞ φ (B ×ˢ Icc (0 : ℝ) τ) := by
    have hbase : ContMDiffOn (hI.boundaryI.prod 𝓘(ℝ)) I ∞
        (fun z : BoundaryManifold I M × ℝ => (z.1 : M)) (B ×ˢ Icc (0 : ℝ) τ) :=
      (boundaryInclusion_contMDiff (I := I) (M := M)).comp_contMDiffOn
        (contMDiffOn_fst (I := hI.boundaryI) (J := 𝓘(ℝ)) (s := B ×ˢ Icc (0 : ℝ) τ))
    have htime : ContMDiffOn (hI.boundaryI.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (fun z : BoundaryManifold I M × ℝ => z.2) (B ×ˢ Icc (0 : ℝ) τ) :=
      contMDiffOn_snd (I := hI.boundaryI) (J := 𝓘(ℝ)) (s := B ×ˢ Icc (0 : ℝ) τ)
    have hparam : ContMDiffOn (hI.boundaryI.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞
        (fun z : BoundaryManifold I M × ℝ => ((z.1 : M), z.2)) (B ×ˢ Icc (0 : ℝ) τ) :=
      hbase.prodMk htime
    exact hΦ.comp hparam (fun z hz => ⟨hz.1.1, hz.2.1, lt_of_le_of_lt hz.2.2 hτε₀⟩)
  have hzeroφ : ∀ y ∈ B, φ (y, 0) = y.1 := fun y hy => hzeroΦ y.1 hy.1
  have hderiv : HasMFDerivWithinAt 𝓘(ℝ) I (fun t => φ (x, t)) (Icc (0 : ℝ) τ) 0
      (ContinuousLinearMap.toSpanSingleton ℝ (V (Φ (x.1, 0)))) := by
    have hd := hcurveΦ x.1 hpV₀ 0 (show (0 : ℝ) ∈ Ico 0 ε₀ from ⟨le_rfl, hε₀⟩)
    have hsub : Icc (0 : ℝ) τ ⊆ Ico (0 : ℝ) ε₀ :=
      fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hτε₀⟩
    have hd0 : HasMFDerivWithinAt 𝓘(ℝ) I (fun t => Φ (x.1, t)) (Icc (0 : ℝ) τ) 0
        (ContinuousLinearMap.toSpanSingleton ℝ (V (Φ (x.1, 0)))) := by
      simpa only [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] using hd.mono hsub
    simpa only [φ] using hd0
  have hinwardx : ∃ (w : TangentSpace hI.boundaryI x) (c : ℝ), 0 < c ∧
      V (Φ (x.1, 0)) = boundaryInclusionMfderiv x w + c • inwardCoord x := by
    rw [hzeroΦ x.1 hpV₀]
    simpa only [x] using hinward
  obtain ⟨d, hxd, hdsource, hd, hdi, hdeq⟩ :=
    exists_collar_coordinates_of_one_sided hB hxB hτ hφ hzeroφ hderiv hinwardx
  let O : Opens M := ⟨d.target, d.open_target⟩
  have hpO : p ∈ O := by
    have hmem := d.map_source hxd
    rw [hdeq (x, (0 : EuclideanHalfSpace 1)) hxd] at hmem
    change Φ (x.1, (0 : ℝ)) ∈ O at hmem
    rw [hzeroΦ x.1 hpV₀] at hmem
    exact hmem
  let R : M → M × ℝ := fun y => ((d.symm y).1, ((d.symm y).2).1 0)
  have hR : ContMDiffOn I (I.prod 𝓘(ℝ)) ∞ R O := by
    have h1sub : ContMDiffOn I hI.boundaryI ∞ (fun y => (d.symm y).1) O :=
      contMDiff_fst.comp_contMDiffOn hdi
    have h1 : ContMDiffOn I I ∞ (fun y => ((d.symm y).1 : M)) O :=
      (boundaryInclusion_contMDiff (I := I) (M := M)).comp_contMDiffOn h1sub
    have h2 : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => ((d.symm y).2).1 0) O := by
      have hhalf : ContMDiffOn I (𝓡∂ 1) ∞ (fun y => (d.symm y).2) O :=
        contMDiff_snd.comp_contMDiffOn hdi
      have hval : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
          (fun y => ((d.symm y).2).1) O :=
        (ModelWithCorners.contMDiff (I := 𝓡∂ 1)).comp_contMDiffOn hhalf
      have hproj : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, ℝ) ∞
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) :=
        ContinuousLinearMap.contMDiff (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
      exact hproj.comp_contMDiffOn hval
    exact h1.prodMk h2
  refine ⟨O, hpO, R, hR, ?_⟩
  intro y hy
  have hyS : d.symm y ∈ d.source := d.map_target hy
  obtain ⟨hyB, hyt⟩ := hdsource hyS
  let q := (d.symm y).1
  let t : ℝ := ((d.symm y).2).1 0
  have hyt' : t < τ := by
    change ((d.symm y).2).1 0 < τ at hyt
    exact hyt
  have hqV : (q : M) ∈ V₀ := hyB.1
  have hqU : (q : M) ∈ U := hyB.2
  have hqbd : I.IsBoundaryPoint (q : M) := q.2
  have htI : t ∈ Ico (0 : ℝ) ε := ⟨(d.symm y).2.2, lt_trans hyt' hτε⟩
  have hdapply : d (d.symm y) = y := d.right_inv hy
  have hphi : d (d.symm y) = Φ ((q : M), t) := hdeq (d.symm y) hyS
  have hflow : F ((q : M), t) = y := by
    by_cases ht0 : t = 0
    · have hqeq : y = (q : M) := by
        calc y = d (d.symm y) := hdapply.symm
          _ = Φ ((q : M), 0) := by simpa only [ht0] using hphi
          _ = (q : M) := hzeroΦ (q : M) hqV
      rw [ht0, hzero (q : M) hqU]
      exact hqeq.symm
    · have htp : 0 < t := lt_of_le_of_ne htI.1 (Ne.symm ht0)
      have hsubF : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) ε :=
        Icc_subset_Icc le_rfl htI.2.le
      have hsubΦ : Icc (0 : ℝ) t ⊆ Ico (0 : ℝ) ε₀ :=
        fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 (lt_trans hyt' hτε₀)⟩
      have heq := isMIntegralCurveOn_Icc_unique_of_interior I hV htp
        ((hcurveΦ (q : M) hqV).mono hsubΦ) ((hcurve (q : M) hqU).mono hsubF)
        (fun s hs => hiΦ (q : M) hqV s ⟨hs.1, lt_trans hs.2 (lt_trans hyt' hτε₀)⟩)
        ((hzeroΦ (q : M) hqV).trans (hzero (q : M) hqU).symm)
      have hlast := heq ⟨htp.le, le_rfl⟩
      have hyphi : y = Φ ((q : M), t) := hdapply.symm.trans hphi
      have hyAt : y = (fun s => Φ ((q : M), s)) t := by simpa only using hyphi
      have hlastAt : (fun s => Φ ((q : M), s)) t = F ((q : M), t) := hlast
      exact (hyAt.trans hlastAt).symm
  exact ⟨hqU, hqbd, htI, hflow⟩

end DifferentialGeometry.Geometry.Boundary

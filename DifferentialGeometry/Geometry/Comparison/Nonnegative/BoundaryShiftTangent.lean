module

public import DifferentialGeometry.Geometry.Comparison.ConvexAcuteCone
public import DifferentialGeometry.Geometry.Comparison.ConvexTangentCone
public import DifferentialGeometry.Geometry.Comparison.SliceParallelTransport
public import DifferentialGeometry.Geometry.Comparison.Nonnegative.BoundaryConcavityTangent
public import DifferentialGeometry.Geometry.Comparison.Soul.SoulShaving

public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Connection.ParallelTransport

namespace DifferentialGeometry.Geometry.Comparison.Nonnegative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M] [CompleteSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
private theorem shiftT_mem_sliceTangent_congr {S : Set M} {x x' : M} (hx : x = x')
    {v : TangentSpace I x} (hv : v ∈ sliceTangent I S x) :
    (v : TangentSpace I x') ∈ sliceTangent I S x' := by
  subst hx
  exact hv

omit [ConnectedSpace M] [T2Space (TangentBundle I M)] in
private theorem shiftT_isParallelPerpUnitField_mono
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm (I := I) (M := M) g}
    {y : M} {u : TangentSpace I y}
    {ξ : ∀ t : ℝ, TangentSpace I (intrinsicGeodesic (I := I) g hEnorm y u t)} {L L' : ℝ}
    (hξ : IsParallelPerpUnitField (I := I) g hEnorm y u ξ L) (hL : L' ≤ L) :
    IsParallelPerpUnitField (I := I) g hEnorm y u ξ L' :=
  ⟨fun t ht => hξ.differentiableAt t (Icc_subset_Icc le_rfl hL ht),
    fun t ht => hξ.parallel t (Icc_subset_Icc le_rfl hL ht),
    fun t ht => hξ.unit t (Icc_subset_Icc le_rfl hL ht),
    fun t ht => hξ.perp t (Icc_subset_Icc le_rfl hL ht)⟩

private theorem shiftT_no_escape
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : Soul.SoulConvexCore.IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C)
    {p : M} (hp : p ∈ maxSliceLocus I C) {v : TangentSpace I p}
    (hv : v ∈ sliceTangent I (maxSliceLocus I C) p) {T : ℝ} (hT : 0 ≤ T)
    (hstay : ∀ s ∈ Icc (0 : ℝ) T,
      intrinsicGeodesic (I := I) g hEnorm p v s ∉ relBoundary I C) :
    ∀ s ∈ Icc (0 : ℝ) T,
      intrinsicGeodesic (I := I) g hEnorm p v s ∈ maxSliceLocus I C := by
  refine mem_maxSliceLocus_of_mem_sliceTangent hEnorm hC hCclosed hp hv
    (O := (relBoundary I C)ᶜ) ?_ hT hstay
  intro z hz
  rw [← sdiff_relBoundary (I := I) (C := C)]
  exact ⟨hz.2, hz.1⟩

private theorem shiftT_mem_of_before_after
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : Soul.SoulConvexCore.IsTotallyConvex (I := I) g C) {q : M} {v : TangentSpace I q}
    {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hbefore : ∀ s : ℝ, 0 ≤ s → s < s₀ →
      intrinsicGeodesic (I := I) g hEnorm q v s ∈ maxSliceLocus I C)
    {s₁ : ℝ} (hs₁ : s₀ < s₁)
    (hafter : ∀ s : ℝ, s₀ ≤ s → s ≤ s₁ → intrinsicGeodesic (I := I) g hEnorm q v s ∈ C) :
    intrinsicGeodesic (I := I) g hEnorm q v s₀ ∈ maxSliceLocus I C := by
  obtain ⟨δ, hδ, hkey⟩ := exists_maxSliceLocus_propagation (I := I) g hEnorm hC q v s₀
  set ε : ℝ := min (δ / 2) (s₀ / 2) with hεdef
  set ε' : ℝ := min (δ / 2) ((s₁ - s₀) / 2) with hε'def
  have hεpos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε'pos : 0 < ε' := lt_min (by linarith) (by linarith)
  have hεδ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε'δ : ε' < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hεs : ε ≤ s₀ / 2 := min_le_right _ _
  have hε's : ε' ≤ (s₁ - s₀) / 2 := min_le_right _ _
  have hb₁ : |(s₀ - ε) - s₀| < δ := by
    rw [show (s₀ - ε) - s₀ = -ε by ring, abs_neg, abs_of_pos hεpos]
    exact hεδ
  have hb₂ : |(s₀ + ε') - s₀| < δ := by
    rw [show (s₀ + ε') - s₀ = ε' by ring, abs_of_pos hε'pos]
    exact hε'δ
  have hN₁ : intrinsicGeodesic (I := I) g hEnorm q v (s₀ - ε) ∈ maxSliceLocus I C :=
    hbefore _ (by linarith) (by linarith)
  have hC₂ : intrinsicGeodesic (I := I) g hEnorm q v (s₀ + ε') ∈ C :=
    hafter _ (by linarith) (by linarith)
  have hsum : (0 : ℝ) < ε + ε' := by linarith
  have hres := hkey (s₀ - ε) (s₀ + ε') hb₁ hb₂ hN₁ hC₂ (ε' / (ε + ε'))
    ⟨div_pos hε'pos hsum, (div_le_one hsum).2 (by linarith)⟩
  have hval : ε' / (ε + ε') * ((s₀ - ε) - (s₀ + ε')) + (s₀ + ε') = s₀ := by
    field_simp
    ring
  rwa [hval] at hres

theorem hasOrthogonalBoundaryShiftTangent_relBoundary
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {C : Set M} (hC : Soul.SoulConvexCore.IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C)
    (hBne : (relBoundary I C).Nonempty)
    (hsupp : HasSupportingHalfSpaces (I := I) g hEnorm C (relBoundary I C))
    (hrauch : HasParallelShiftBound (I := I) g hEnorm)
    (hpar : HasSliceParallelTransport (I := I) g hEnorm C) :
    HasOrthogonalBoundaryShiftTangent (I := I) g hEnorm C (relBoundary I C) := by
  have hBclosed : IsClosed (relBoundary I C) :=
    isClosed_relBoundary (I := I) hEnorm hC hCclosed
  have hproper : ProperSpace M := ⟨Exponential.soul_isCompact_closedBall (I := I) g hEnorm⟩
  intro x hx
  have hxN : x ∈ maxSliceLocus I C := by rwa [← sdiff_relBoundary (I := I) (C := C)]
  have hlx : 0 < Metric.infDist x (relBoundary I C) :=
    infDist_relBoundary_pos (I := I) hEnorm hC hCclosed hBne hxN
  set L : ℝ := Metric.infDist x (relBoundary I C) + 1 with hLdef
  have hL : 0 < L := by rw [hLdef]; linarith
  obtain ⟨ρ₂, hρ₂, hrb⟩ := hrauch x L hL
  obtain ⟨r, hr, hcone⟩ := exists_uniform_cone_radius (I := I) g hEnorm hC
    (isCompact_closedBall x (L + 1))
  refine ⟨min (min (Metric.infDist x (relBoundary I C) / 2) ρ₂) (min r 1), by positivity, ?_⟩
  intro y hy hxy u w hu hw huw hwT hend h hh0 hhρ
  have hmin1 : min (min (Metric.infDist x (relBoundary I C) / 2) ρ₂) (min r 1)
      ≤ Metric.infDist x (relBoundary I C) / 2 :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hmin2 : min (min (Metric.infDist x (relBoundary I C) / 2) ρ₂) (min r 1) ≤ ρ₂ :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hmin3 : min (min (Metric.infDist x (relBoundary I C) / 2) ρ₂) (min r 1) ≤ r :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hmin4 : min (min (Metric.infDist x (relBoundary I C) / 2) ρ₂) (min r 1) ≤ 1 :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  set l : ℝ := Metric.infDist y (relBoundary I C) with hldef
  have hlpos : 0 < l := (hBclosed.notMem_iff_infDist_pos hBne).1 hy.2
  have hlL : l < L := by
    have h1 : Metric.infDist y (relBoundary I C)
        ≤ Metric.infDist x (relBoundary I C) + dist y x := Metric.infDist_le_infDist_add_dist
    rw [dist_comm] at h1
    have h2 : dist x y < 1 := lt_of_lt_of_le hxy hmin4
    rw [hldef, hLdef]
    linarith
  have hhl : h < l := by
    have h1 : Metric.infDist x (relBoundary I C)
        ≤ Metric.infDist y (relBoundary I C) + dist x y := Metric.infDist_le_infDist_add_dist
    have h2 : dist x y < Metric.infDist x (relBoundary I C) / 2 :=
      lt_of_lt_of_le hxy hmin1
    have h3 : h < Metric.infDist x (relBoundary I C) / 2 := lt_of_lt_of_le hhρ hmin1
    rw [hldef]
    linarith
  rcases hh0.eq_or_lt with hzero | hhpos
  · rw [← hzero, intrinsicGeodesic_zero]
  obtain ⟨ξ, hξ0, hξ⟩ := exists_isParallelPerpUnitField (I := I) g hEnorm u w hw huw hL
  have hlIcc : l ∈ Icc (0 : ℝ) L := ⟨hlpos.le, hlL.le⟩
  have hdistc : ∀ s : ℝ, 0 ≤ s → s < ρ₂ → ∀ t₁ ∈ Icc (0 : ℝ) L, ∀ t₂ ∈ Icc (0 : ℝ) L,
      dist (parallelShift (I := I) g hEnorm y u ξ s t₁)
        (parallelShift (I := I) g hEnorm y u ξ s t₂) ≤ |t₁ - t₂| :=
    fun s hs0 hsρ => hrb y (lt_of_lt_of_le hxy hmin2) u hu ξ hξ s hs0 hsρ
  have hhρ₂ : h < ρ₂ := lt_of_lt_of_le hhρ hmin2
  have hc0 : parallelShift (I := I) g hEnorm y u ξ h 0
      = intrinsicGeodesic (I := I) g hEnorm y w h :=
    parallelShift_zero_time (I := I) g hEnorm y u w ξ hξ0 h
  have hPS : ∀ s t : ℝ, parallelShift (I := I) g hEnorm y u ξ s t
      = intrinsicGeodesic (I := I) g hEnorm
          (intrinsicGeodesic (I := I) g hEnorm y u t) (ξ t) s := fun s t =>
    expMapIntrinsic_smul_eq_intrinsicGeodesic (I := I) g hEnorm _ (ξ t) s
  have hτ0 : intrinsicGeodesic (I := I) g hEnorm y u 0 = y :=
    intrinsicGeodesic_zero (I := I) g hEnorm y u
  have hτfacts : ∀ t : ℝ, 0 ≤ t → t ≤ l →
      dist y (intrinsicGeodesic (I := I) g hEnorm y u t) = t ∧
        Metric.infDist (intrinsicGeodesic (I := I) g hEnorm y u t) (relBoundary I C)
          = l - t := fun t ht0 htl =>
    infDist_intrinsicGeodesic_of_minimizing (I := I) g hEnorm hu hend ht0 htl
  have hτC : ∀ t ∈ Icc (0 : ℝ) l, intrinsicGeodesic (I := I) g hEnorm y u t ∈ C :=
    hC hlpos.le ((intrinsicGeodesic_isGeodesic (I := I) g hEnorm y u).isGeodesicOn _)
      (intrinsicGeodesic_continuous (I := I) g hEnorm y u).continuousOn
      (by rw [hτ0]; exact hy.1) (sdiff_subset hend)
  have hτN : ∀ t : ℝ, 0 ≤ t → t < l →
      intrinsicGeodesic (I := I) g hEnorm y u t ∈ maxSliceLocus I C := by
    intro t ht0 htl
    rw [← sdiff_relBoundary (I := I) (C := C)]
    refine ⟨hτC t ⟨ht0, htl.le⟩, fun hb => ?_⟩
    have h := (hτfacts t ht0 htl.le).2
    rw [Metric.infDist_zero_of_mem hb] at h
    linarith
  have hξ0T : ξ 0 ∈ sliceTangent I (maxSliceLocus I C)
      (intrinsicGeodesic (I := I) g hEnorm y u 0) := by
    refine shiftT_mem_sliceTangent_congr (S := maxSliceLocus I C) hτ0.symm ?_
    rw [hξ0]
    exact hwT
  have hξT : ∀ t : ℝ, 0 ≤ t → t < l →
      ξ t ∈ sliceTangent I (maxSliceLocus I C)
        (intrinsicGeodesic (I := I) g hEnorm y u t) := by
    intro t ht0 htl
    refine hpar y u ξ t (shiftT_isParallelPerpUnitField_mono hξ (by linarith)) ?_
      hξ0T t ⟨ht0, le_rfl⟩
    exact fun s hs => hτN s hs.1 (lt_of_le_of_lt hs.2 htl)
  have hclN : parallelShift (I := I) g hEnorm y u ξ h l ∉ maxSliceLocus I C := by
    intro hmem
    have hpC : intrinsicGeodesic (I := I) g hEnorm y u l ∈ C := sdiff_subset hend
    have hyp : dist y (intrinsicGeodesic (I := I) g hEnorm y u l) ≤ l := by
      have h := dist_intrinsicGeodesic_le_speed_mul (I := I) g hEnorm y u hlpos.le
      rwa [hu, Real.sqrt_one, one_mul] at h
    have hpK : intrinsicGeodesic (I := I) g hEnorm y u l ∈ Metric.closedBall x (L + 1) := by
      rw [Metric.mem_closedBall, dist_comm]
      have h2 : dist x (intrinsicGeodesic (I := I) g hEnorm y u l)
          ≤ dist x y + dist y (intrinsicGeodesic (I := I) g hEnorm y u l) := dist_triangle _ _ _
      have h3 : dist x y < 1 := lt_of_lt_of_le hxy hmin4
      linarith
    have hvlen : Real.sqrt (g.inner (intrinsicGeodesic (I := I) g hEnorm y u l)
        (h • ξ l) (h • ξ l)) = h := by
      rw [Exponential.sqrt_gInner_smul_self (I := I) g _ hh0, hξ.unit l hlIcc, Real.sqrt_one, mul_one]
    have hmem' : expMapIntrinsic (I := I) g hEnorm
        (intrinsicGeodesic (I := I) g hEnorm y u l) (h • ξ l) ∈ maxSliceLocus I C := by
      rwa [parallelShift_apply] at hmem
    have hstar := hcone _ hpK hpC (h • ξ l)
      (by rw [hvlen]; exact lt_of_lt_of_le hhρ hmin3) hmem'
    have hperp : 0 ≤ g.inner (intrinsicGeodesic (I := I) g hEnorm y u l) (ξ l)
        (curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm y u) l) :=
      le_of_eq (hξ.perp l hlIcc).symm
    have hev := hsupp y hy u hu hend (ξ l) hperp
    have hIoo : Ioo (0 : ℝ) h ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hhpos
    have hcomb : ∀ᶠ z in 𝓝[>] (0 : ℝ),
        (expMapIntrinsic (I := I) g hEnorm
          (intrinsicGeodesic (I := I) g hEnorm y u l) (z • ξ l) ∉ C \ relBoundary I C)
          ∧ z ∈ Ioo (0 : ℝ) h := by
      filter_upwards [hev, hIoo] with z hz1 hz2 using ⟨hz1, hz2⟩
    obtain ⟨s, hs1, hs2⟩ := hcomb.exists
    have hsmall := hstar (s / h) ⟨div_pos hs2.1 hhpos, (div_le_one hhpos).2 hs2.2.le⟩
    rw [smul_smul, div_mul_cancel₀ s (ne_of_gt hhpos)] at hsmall
    rw [sdiff_relBoundary (I := I) (C := C)] at hs1
    exact hs1 hsmall
  set A : Set ℝ := {t : ℝ | t ∈ Icc (0 : ℝ) l ∧ ∃ s ∈ Icc (0 : ℝ) h,
    parallelShift (I := I) g hEnorm y u ξ s t ∈ relBoundary I C} with hAdef
  have hlA : l ∈ A := by
    refine ⟨⟨hlpos.le, le_rfl⟩, 0, ⟨le_rfl, hh0⟩, ?_⟩
    rw [parallelShift_zero]
    exact hend
  have hAne : A.Nonempty := ⟨l, hlA⟩
  have hAbdd : BddBelow A := ⟨0, fun s hs => hs.1.1⟩
  have hAlow : ∀ t ∈ A, l - h ≤ t := by
    rintro t ⟨htIcc, s, hsIcc, hsB⟩
    have hspeed : dist (intrinsicGeodesic (I := I) g hEnorm y u t)
        (parallelShift (I := I) g hEnorm y u ξ s t) ≤ s := by
      rw [hPS s t]
      have h := dist_intrinsicGeodesic_le_speed_mul (I := I) g hEnorm
        (intrinsicGeodesic (I := I) g hEnorm y u t) (ξ t) hsIcc.1
      rwa [hξ.unit t ⟨htIcc.1, le_trans htIcc.2 hlL.le⟩, Real.sqrt_one, one_mul] at h
    have hle : Metric.infDist (intrinsicGeodesic (I := I) g hEnorm y u t) (relBoundary I C)
        ≤ s := le_trans (Metric.infDist_le_dist_of_mem hsB) hspeed
    rw [(hτfacts t htIcc.1 htIcc.2).2] at hle
    linarith [hsIcc.2]
  set t₀ : ℝ := sInf A with ht₀def
  have ht₀ge : l - h ≤ t₀ := le_csInf hAne hAlow
  have ht₀pos : 0 < t₀ := by linarith
  have ht₀l : t₀ ≤ l := csInf_le hAbdd hlA
  have ht₀L : t₀ ∈ Icc (0 : ℝ) L := ⟨ht₀pos.le, le_trans ht₀l hlL.le⟩
  have hbefore : ∀ t : ℝ, 0 ≤ t → t < t₀ → ∀ s ∈ Icc (0 : ℝ) h,
      parallelShift (I := I) g hEnorm y u ξ s t ∈ maxSliceLocus I C := by
    intro t ht0 htt s hs
    have htl : t < l := lt_of_lt_of_le htt ht₀l
    have hnotA : ¬ ∃ s' ∈ Icc (0 : ℝ) h,
        parallelShift (I := I) g hEnorm y u ξ s' t ∈ relBoundary I C := by
      intro hex
      exact absurd (csInf_le hAbdd (show t ∈ A from ⟨⟨ht0, htl.le⟩, hex⟩)) (not_le.2 htt)
    have hstay : ∀ s' ∈ Icc (0 : ℝ) h,
        intrinsicGeodesic (I := I) g hEnorm
            (intrinsicGeodesic (I := I) g hEnorm y u t) (ξ t) s' ∉ relBoundary I C := by
      intro s' hs' hb
      exact hnotA ⟨s', hs', by rw [hPS s' t]; exact hb⟩
    have h := shiftT_no_escape (I := I) g hEnorm hC hCclosed (hτN t ht0 htl)
      (hξT t ht0 htl) hh0 hstay s hs
    rw [hPS s t]
    exact h
  obtain ⟨s₁, hs₁Icc, hs₁B⟩ : ∃ s ∈ Icc (0 : ℝ) h,
      parallelShift (I := I) g hEnorm y u ξ s t₀ ∈ relBoundary I C := by
    have hgeoeq : (fun s => parallelShift (I := I) g hEnorm y u ξ s t₀)
        = intrinsicGeodesic (I := I) g hEnorm
            (intrinsicGeodesic (I := I) g hEnorm y u t₀) (ξ t₀) := by
      funext s
      exact hPS s t₀
    have hcont : Continuous fun s => parallelShift (I := I) g hEnorm y u ξ s t₀ := by
      rw [hgeoeq]
      exact intrinsicGeodesic_continuous (I := I) g hEnorm _ (ξ t₀)
    have hφcont : Continuous fun s =>
        Metric.infDist (parallelShift (I := I) g hEnorm y u ξ s t₀) (relBoundary I C) :=
      (Metric.continuous_infDist_pt (relBoundary I C)).comp hcont
    obtain ⟨s₁, hs₁mem, hs₁min⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr hh0) hφcont.continuousOn
    refine ⟨s₁, hs₁mem, ?_⟩
    rw [hBclosed.mem_iff_infDist_zero hBne]
    refine le_antisymm ?_ Metric.infDist_nonneg
    refine le_of_forall_pos_le_add ?_
    intro ε hε
    obtain ⟨t, htA, htlt⟩ := exists_lt_of_csInf_lt hAne (show t₀ < t₀ + ε by linarith)
    obtain ⟨htIcc, s, hsIcc, hsB⟩ := htA
    have ht₀t : t₀ ≤ t := csInf_le hAbdd ⟨htIcc, s, hsIcc, hsB⟩
    have hd : dist (parallelShift (I := I) g hEnorm y u ξ s t₀)
        (parallelShift (I := I) g hEnorm y u ξ s t) ≤ |t₀ - t| :=
      hdistc s hsIcc.1 (lt_of_le_of_lt hsIcc.2 hhρ₂) t₀ ht₀L t
        ⟨htIcc.1, le_trans htIcc.2 hlL.le⟩
    have h1 : Metric.infDist (parallelShift (I := I) g hEnorm y u ξ s t₀) (relBoundary I C)
        ≤ dist (parallelShift (I := I) g hEnorm y u ξ s t₀)
          (parallelShift (I := I) g hEnorm y u ξ s t) :=
      Metric.infDist_le_dist_of_mem hsB
    have h2 : |t₀ - t| ≤ ε := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    have h3 : Metric.infDist (parallelShift (I := I) g hEnorm y u ξ s₁ t₀)
        (relBoundary I C)
        ≤ Metric.infDist (parallelShift (I := I) g hEnorm y u ξ s t₀)
          (relBoundary I C) := hs₁min hsIcc
    linarith
  obtain ⟨tstar, htstarIcc, htstarB⟩ : ∃ t ∈ Icc (0 : ℝ) l,
      parallelShift (I := I) g hEnorm y u ξ h t ∈ relBoundary I C := by
    rcases eq_or_lt_of_le ht₀l with ht₀eq | ht₀lt
    · refine ⟨l, ⟨hlpos.le, le_rfl⟩, ?_⟩
      have hclC : parallelShift (I := I) g hEnorm y u ξ h l ∈ C := by
        have hcl : parallelShift (I := I) g hEnorm y u ξ h l
            ∈ closure (maxSliceLocus I C) := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          have hm0 : (0 : ℝ) ≤ max (l / 2) (l - ε / 2) :=
            le_trans (by linarith) (le_max_left _ _)
          have hmlt : max (l / 2) (l - ε / 2) < t₀ := by
            rw [← ht₀eq]
            exact max_lt (by linarith) (by linarith)
          refine ⟨parallelShift (I := I) g hEnorm y u ξ h (max (l / 2) (l - ε / 2)),
            hbefore _ hm0 hmlt h ⟨hh0, le_rfl⟩, ?_⟩
          have hmle : max (l / 2) (l - ε / 2) ≤ l :=
            max_le (by linarith) (by linarith)
          have hmL : max (l / 2) (l - ε / 2) ∈ Icc (0 : ℝ) L :=
            ⟨hm0, le_trans hmle hlL.le⟩
          have hd := hdistc h hh0 hhρ₂ l hlIcc _ hmL
          have hge : l - ε / 2 ≤ max (l / 2) (l - ε / 2) := le_max_right _ _
          rw [abs_of_nonneg (show (0 : ℝ) ≤ l - max (l / 2) (l - ε / 2) by linarith)] at hd
          linarith
        have h1 : closure (maxSliceLocus I C) ⊆ closure C := closure_mono maxSliceLocus_subset
        rw [hCclosed.closure_eq] at h1
        exact h1 hcl
      exact mem_relBoundary.2 ⟨hclC, hclN⟩
    · refine ⟨t₀, ⟨ht₀pos.le, ht₀l⟩, ?_⟩
      have hCt₀ : ∀ s ∈ Icc (0 : ℝ) h,
          parallelShift (I := I) g hEnorm y u ξ s t₀ ∈ C := by
        intro s hs
        have hcl : parallelShift (I := I) g hEnorm y u ξ s t₀ ∈ closure C := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          have hm0 : (0 : ℝ) ≤ max (t₀ / 2) (t₀ - ε / 2) :=
            le_trans (by linarith) (le_max_left _ _)
          have hmlt : max (t₀ / 2) (t₀ - ε / 2) < t₀ := max_lt (by linarith) (by linarith)
          refine ⟨parallelShift (I := I) g hEnorm y u ξ s (max (t₀ / 2) (t₀ - ε / 2)),
            maxSliceLocus_subset (hbefore _ hm0 hmlt s hs), ?_⟩
          have hmle : max (t₀ / 2) (t₀ - ε / 2) ≤ t₀ :=
            max_le (by linarith) (by linarith)
          have hmL : max (t₀ / 2) (t₀ - ε / 2) ∈ Icc (0 : ℝ) L :=
            ⟨hm0, le_trans hmle ht₀L.2⟩
          have hd := hdistc s hs.1 (lt_of_le_of_lt hs.2 hhρ₂) t₀ ht₀L _ hmL
          have hge : t₀ - ε / 2 ≤ max (t₀ / 2) (t₀ - ε / 2) := le_max_right _ _
          rw [abs_of_nonneg (show (0 : ℝ) ≤ t₀ - max (t₀ / 2) (t₀ - ε / 2) by linarith)] at hd
          linarith
        rwa [hCclosed.closure_eq] at hcl
      set S : Set ℝ := Icc (0 : ℝ) h ∩
        (fun s => parallelShift (I := I) g hEnorm y u ξ s t₀) ⁻¹' (relBoundary I C) with hSdef
      have hScont : Continuous fun s => parallelShift (I := I) g hEnorm y u ξ s t₀ := by
        have hgeoeq : (fun s => parallelShift (I := I) g hEnorm y u ξ s t₀)
            = intrinsicGeodesic (I := I) g hEnorm
                (intrinsicGeodesic (I := I) g hEnorm y u t₀) (ξ t₀) := by
          funext s
          exact hPS s t₀
        rw [hgeoeq]
        exact intrinsicGeodesic_continuous (I := I) g hEnorm _ (ξ t₀)
      have hSclosed : IsClosed S := isClosed_Icc.inter (hBclosed.preimage hScont)
      have hSne : S.Nonempty := ⟨s₁, hs₁Icc, hs₁B⟩
      have hSbdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
      set s₀ : ℝ := sInf S with hs₀def
      have hs₀S : s₀ ∈ S := hSclosed.csInf_mem hSne hSbdd
      have hs₀0 : 0 < s₀ := by
        rcases eq_or_lt_of_le hs₀S.1.1 with hz | hz
        · exfalso
          have hb : parallelShift (I := I) g hEnorm y u ξ 0 t₀ ∈ relBoundary I C := by
            rw [hz]
            exact hs₀S.2
          rw [parallelShift_zero] at hb
          exact not_mem_relBoundary_of_mem_maxSliceLocus (hτN t₀ ht₀pos.le ht₀lt) hb
        · exact hz
      have hbeforeS : ∀ s : ℝ, 0 ≤ s → s < s₀ →
          intrinsicGeodesic (I := I) g hEnorm
              (intrinsicGeodesic (I := I) g hEnorm y u t₀) (ξ t₀) s
            ∈ maxSliceLocus I C := by
        intro s hs0 hss
        have hsh : s ≤ h := le_trans hss.le hs₀S.1.2
        have hnotS : s ∉ S := fun hmem => absurd (csInf_le hSbdd hmem) (not_le.2 hss)
        have hnb : parallelShift (I := I) g hEnorm y u ξ s t₀ ∉ relBoundary I C := by
          intro hb
          exact hnotS ⟨⟨hs0, hsh⟩, hb⟩
        rw [← hPS s t₀, ← sdiff_relBoundary (I := I) (C := C)]
        exact ⟨hCt₀ s ⟨hs0, hsh⟩, hnb⟩
      rcases eq_or_lt_of_le hs₀S.1.2 with hs₀h | hs₀h
      · rw [← hs₀h]
        exact hs₀S.2
      · exfalso
        have hafter : ∀ s : ℝ, s₀ ≤ s → s ≤ h →
            intrinsicGeodesic (I := I) g hEnorm
                (intrinsicGeodesic (I := I) g hEnorm y u t₀) (ξ t₀) s ∈ C := by
          intro s hs0 hsh
          rw [← hPS s t₀]
          exact hCt₀ s ⟨le_trans hs₀S.1.1 hs0, hsh⟩
        have hmemN := shiftT_mem_of_before_after (I := I) g hEnorm hC hs₀0 hbeforeS
          hs₀h hafter
        rw [← hPS s₀ t₀] at hmemN
        exact not_mem_relBoundary_of_mem_maxSliceLocus hmemN hs₀S.2
  calc Metric.infDist (intrinsicGeodesic (I := I) g hEnorm y w h) (relBoundary I C)
      = Metric.infDist (parallelShift (I := I) g hEnorm y u ξ h 0) (relBoundary I C) := by
        rw [hc0]
    _ ≤ dist (parallelShift (I := I) g hEnorm y u ξ h 0)
        (parallelShift (I := I) g hEnorm y u ξ h tstar) :=
      Metric.infDist_le_dist_of_mem htstarB
    _ ≤ |(0 : ℝ) - tstar| :=
      hdistc h hh0 hhρ₂ 0 ⟨le_rfl, hL.le⟩ tstar ⟨htstarIcc.1, le_trans htstarIcc.2 hlL.le⟩
    _ = tstar := by rw [zero_sub, abs_neg, abs_of_nonneg htstarIcc.1]
    _ ≤ l := htstarIcc.2

theorem concaveOn_infDist_relBoundary_tangent
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ z : M, metricRm04At (I := I) g z ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {C : Set M} (hC : Soul.SoulConvexCore.IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C)
    (hBne : (relBoundary I C).Nonempty)
    (hsupp : HasSupportingHalfSpaces (I := I) g hEnorm C (relBoundary I C))
    (hrauch : HasParallelShiftBound (I := I) g hEnorm)
    (hpar : HasSliceParallelTransport (I := I) g hEnorm C)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hgeo : Geodesic.Equation.IsGeodesicOn (I := I) g γ (Icc a b))
    (hcont : ContinuousOn γ (Icc a b)) (hmaps : MapsTo γ (Icc a b) C) :
    ConcaveOn ℝ (Icc a b) (fun s => Metric.infDist (γ s) (relBoundary I C)) :=
  concaveOn_infDist_boundary_tangent (I := I) g hEnorm hsec hC
    (isClosed_relBoundary (I := I) hEnorm hC hCclosed) hBne sdiff_subset
    (sdiff_relBoundary (I := I) (C := C))
    (hasOrthogonalBoundaryShiftTangent_relBoundary (I := I) g hEnorm hC hCclosed hBne
      hsupp hrauch hpar)
    (hasOpenCore_relBoundary (I := I) g hEnorm hC) hab hgeo hcont hmaps

theorem isTotallyConvex_superlevel_infDist_relBoundary_tangent
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ z : M, metricRm04At (I := I) g z ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    {C : Set M} (hC : Soul.SoulConvexCore.IsTotallyConvex (I := I) g C) (hCclosed : IsClosed C)
    (hBne : (relBoundary I C).Nonempty)
    (hsupp : HasSupportingHalfSpaces (I := I) g hEnorm C (relBoundary I C))
    (hrauch : HasParallelShiftBound (I := I) g hEnorm)
    (hpar : HasSliceParallelTransport (I := I) g hEnorm C) (t : ℝ) :
    Soul.SoulConvexCore.IsTotallyConvex (I := I) g {z ∈ C | t ≤ Metric.infDist z (relBoundary I C)} :=
  isTotallyConvex_superlevel_infDist_tangent (I := I) g hEnorm hsec hC
    (isClosed_relBoundary (I := I) hEnorm hC hCclosed) hBne sdiff_subset
    (sdiff_relBoundary (I := I) (C := C))
    (hasOrthogonalBoundaryShiftTangent_relBoundary (I := I) g hEnorm hC hCclosed hBne
      hsupp hrauch hpar)
    (hasOpenCore_relBoundary (I := I) g hEnorm hC) t

theorem shavingConcavity_of_sec_nonneg
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ z : M, metricRm04At (I := I) g z ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (hpar : ∀ C : Set M, Soul.SoulConvexCore.IsTotallyConvex (I := I) g C → IsClosed C →
      HasSliceParallelTransport (I := I) g hEnorm C) :
    Soul.ShavingConcavity (I := I) g := fun C hCcomp hCne hconv hBne t =>
  isTotallyConvex_superlevel_infDist_relBoundary_tangent (I := I) g hEnorm hsec
    hconv hCcomp.isClosed hBne
    (hasSupportingHalfSpaces_relBoundary_of_totallyConvex (I := I) g hEnorm hsec hconv
      hCcomp.isClosed ((hconv.isPathConnected g hEnorm hCne).isConnected.isPreconnected))
    (hasParallelShiftBound_of_sec_nonneg (I := I) g hEnorm hsec)
    (hpar C hconv hCcomp.isClosed) t

theorem exists_soul_set_of_sec_nonneg [NoncompactSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ z : M, metricRm04At (I := I) (M := M) g z ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (hpar : ∀ C : Set M, Soul.SoulConvexCore.IsTotallyConvex (I := I) g C → IsClosed C →
      HasSliceParallelTransport (I := I) g hEnorm C) (p : M) :
    ∃ S : Set M, S.Nonempty ∧ IsCompact S ∧ Soul.SoulConvexCore.IsTotallyConvex (I := I) g S ∧
      relBoundary I S = ∅ ∧ maxSliceDim I S < Module.finrank ℝ E :=
  Soul.exists_soul_set (I := I) g hEnorm hsec
    (shavingConcavity_of_sec_nonneg (I := I) g hEnorm hsec hpar) p

end DifferentialGeometry.Geometry.Comparison.Nonnegative

end

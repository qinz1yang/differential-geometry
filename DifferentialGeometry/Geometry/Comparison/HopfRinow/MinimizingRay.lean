module

public import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff
public import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
public import DifferentialGeometry.Geometry.Geodesic.Minimizing.Ray
public import DifferentialGeometry.Topology.EMetricSpace.Geodesic

public section


set_option autoImplicit false

noncomputable section

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.HopfRinow



open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
private theorem radial_eq_of_end
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (hu : g.inner p u u = 1)
    {r L : ℝ} (hr : 0 ≤ r) (hrL : r ≤ L)
    (hL : riemannianEDist I p
      (expMapIntrinsic (I := I) g hEnorm p (L • u)) = ENNReal.ofReal L) :
    riemannianEDist I p
      (expMapIntrinsic (I := I) g hEnorm p (r • u)) = ENNReal.ofReal r := by
  let γ : ℝ → M := fun t => expMapIntrinsic (I := I) g hEnorm p (t • u)
  have h0 : γ 0 = p := by
    change expMapIntrinsic (I := I) g hEnorm p ((0 : ℝ) • u) = p
    rw [zero_smul]
    exact Exponential.expMapIntrinsic_zero (I := I) g hEnorm p
  have hγ : ∀ s t, 0 ≤ s → s ≤ t → t ≤ L →
      edist (γ s) (γ t) ≤ ENNReal.ofReal (t - s) := by
    intro s t hs hst htL
    have h := Exponential.intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm p u (s := s) (t := t) hst
    rw [hu, Real.sqrt_one, one_mul] at h
    rw [IsRiemannianManifold.out (I := I) (γ s) (γ t)]
    simpa only [γ, expMapIntrinsic_def,
      intrinsicGeodesic_smul (I := I) g hEnorm p u s,
      intrinsicGeodesic_smul (I := I) g hEnorm p u t] using h
  have hend : edist (γ 0) (γ L) = ENNReal.ofReal L := by
    rw [IsRiemannianManifold.out (I := I) (γ 0) (γ L)]
    rw [h0]
    simpa only [γ] using hL
  have h := DifferentialGeometry.Topology.edist_eq_of_le_edist_of_endpoint
    (γ := γ) (L := L) hγ hend 0 r le_rfl hr hrL
  rw [IsRiemannianManifold.out (I := I) (γ 0) (γ r)] at h
  rw [h0] at h
  simpa only [γ, sub_zero] using h
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
private theorem pair_eq_of_radial
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (hu : g.inner p u u = 1)
    (hradial : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      riemannianEDist I p
        (expMapIntrinsic (I := I) g hEnorm p (t • u)) = ENNReal.ofReal t)
    ⦃s t : ℝ⦄ (hs : 0 ≤ s) (hst : s ≤ t) :
    riemannianEDist I
        (expMapIntrinsic (I := I) g hEnorm p (s • u))
        (expMapIntrinsic (I := I) g hEnorm p (t • u)) =
      ENNReal.ofReal (t - s) := by
  let γ : ℝ → M := fun x => expMapIntrinsic (I := I) g hEnorm p (x • u)
  have h0 : γ 0 = p := by
    change expMapIntrinsic (I := I) g hEnorm p ((0 : ℝ) • u) = p
    rw [zero_smul]
    exact Exponential.expMapIntrinsic_zero (I := I) g hEnorm p
  have hγ : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t →
      edist (γ a) (γ b) ≤ ENNReal.ofReal (b - a) := by
    intro a b ha hab hb
    have h := Exponential.intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm p u (s := a) (t := b) hab
    rw [hu, Real.sqrt_one, one_mul] at h
    rw [IsRiemannianManifold.out (I := I) (γ a) (γ b)]
    simpa only [γ, expMapIntrinsic_def,
      intrinsicGeodesic_smul (I := I) g hEnorm p u a,
      intrinsicGeodesic_smul (I := I) g hEnorm p u b] using h
  have hend : edist (γ 0) (γ t) = ENNReal.ofReal t := by
    rw [IsRiemannianManifold.out (I := I) (γ 0) (γ t)]
    rw [h0]
    simpa only [γ] using hradial (hs.trans hst)
  have h := DifferentialGeometry.Topology.edist_eq_of_le_edist_of_endpoint
    (γ := γ) (L := t) hγ hend s t hs hst le_rfl
  rw [IsRiemannianManifold.out (I := I) (γ s) (γ t)] at h
  simpa only [γ] using h
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem exists_minimizing_ray
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [ConnectedSpace M] [NoncompactSpace M]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g) (p : M) :
    ∃ gamma : ℝ → M, Geodesic.Minimizing.IsMinimizingRay (I := I) g p gamma := by
  classical
  have hball_compact (R : ℝ) (hR : 0 ≤ R) :
      IsCompact {q : M | riemannianEDist I p q ≤ ENNReal.ofReal R} := by
    have himg : IsCompact
        ((fun v : E ↦ expMapIntrinsic (I := I) g hEnorm p
            (show TangentSpace I p from v)) ''
          {v : E | Real.sqrt (g.inner p v v) ≤ R}) :=
      (Exponential.gLenBall_isCompact (I := I) g p R).image
        (expMapIntrinsic_continuous (I := I) g hEnorm p)
    have hdist : Continuous (fun q : M ↦ riemannianEDist I p q) := by
      simpa only [riemannianEDist_comm] using
        (Exponential.continuous_riemannianEDist_to (I := I) p)
    have hclosed :
        IsClosed {q : M | riemannianEDist I p q ≤ ENNReal.ofReal R} :=
      isClosed_le hdist continuous_const
    refine himg.of_isClosed_subset hclosed ?_
    intro q hq
    have hfin : riemannianEDist I p q ≠ ⊤ :=
      Exponential.riemannianEDist_ne_top (I := I) p q
    obtain ⟨v, hv_exp, hv_len⟩ :=
      Exponential.minExp_of_ne_top (I := I) g hEnorm p q hfin
    refine ⟨v, ?_, hv_exp⟩
    change Real.sqrt (g.inner p v v) ≤ R
    rw [hv_len]
    have hreal :=
      (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).2 hq
    simpa only [ENNReal.toReal_ofReal hR] using hreal
  have hfar (R : ℝ) (hR : 0 ≤ R) :
      ∃ q : M, ENNReal.ofReal R < riemannianEDist I p q := by
    have hne := (hball_compact R hR).ne_univ
    obtain ⟨q, hq⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
    exact ⟨q, lt_of_not_ge hq⟩
  let radius : ℕ → ℝ := fun n ↦ n + 1
  have radius_pos (n : ℕ) : 0 < radius n := by
    change 0 < (n : ℝ) + 1
    positivity
  let K : ℕ → Set (TangentSpace I p) := fun n ↦
    {u | g.inner p u u = 1 ∧
      riemannianEDist I p
        (expMapIntrinsic (I := I) g hEnorm p (radius n • u)) =
          ENNReal.ofReal (radius n)}
  have hK_closed (n : ℕ) : IsClosed (K n) := by
    have hexp : Continuous (fun u : TangentSpace I p ↦
        expMapIntrinsic (I := I) g hEnorm p (radius n • u)) :=
      (expMapIntrinsic_continuous (I := I) g hEnorm p).comp
        (continuous_const_smul (radius n))
    have hdist : Continuous (fun q : M ↦ riemannianEDist I p q) := by
      simpa only [riemannianEDist_comm] using
        (Exponential.continuous_riemannianEDist_to (I := I) p)
    have heq : IsClosed {u : TangentSpace I p |
        riemannianEDist I p
          (expMapIntrinsic (I := I) g hEnorm p (radius n • u)) =
            ENNReal.ofReal (radius n)} :=
      isClosed_eq (hdist.comp hexp) continuous_const
    have hunit := Exponential.gUnitSphere_isClosed (I := I) g p
    rw [show K n =
        {u : TangentSpace I p | g.inner p u u = 1} ∩
          {u : TangentSpace I p |
            riemannianEDist I p
              (expMapIntrinsic (I := I) g hEnorm p (radius n • u)) =
                ENNReal.ofReal (radius n)} by
      ext u
      simp only [K, Set.mem_ofPred_eq, Set.mem_inter_iff]]
    exact hunit.inter heq
  have hK_nonempty (n : ℕ) : (K n).Nonempty := by
    obtain ⟨q, hqfar⟩ := hfar (radius n) (radius_pos n).le
    have hfin : riemannianEDist I p q ≠ ⊤ := Exponential.riemannianEDist_ne_top (I := I) p q
    obtain ⟨v, hv_exp, hv_len⟩ := Exponential.minExp_of_ne_top (I := I) g hEnorm p q hfin
    let L : ℝ := (riemannianEDist I p q).toReal
    have hRL : radius n < L := by
      have hreal :=
        (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfin).2 hqfar
      simpa only [L, ENNReal.toReal_ofReal (radius_pos n).le] using hreal
    have hL_pos : 0 < L := (radius_pos n).trans hRL
    have hL_ne : L ≠ 0 := ne_of_gt hL_pos
    let u : TangentSpace I p := L⁻¹ • v
    have hinner_v : g.inner p v v = L ^ 2 := by
      rw [← Real.sq_sqrt (metric_inner_self_nonneg (I := I) g p v), hv_len]
    have hu : g.inner p u u = 1 := by
      change g.inner p (L⁻¹ • v) (L⁻¹ • v) = 1
      rw [SmoothRiemannianMetric.metric_inner_smul_self (I := I) g p L⁻¹ v, hinner_v]
      rw [← mul_pow, inv_mul_cancel₀ hL_ne, one_pow]
    have hscale : L • u = v := by
      change L • (L⁻¹ • v) = v
      rw [smul_smul, mul_inv_cancel₀ hL_ne, one_smul]
    have hL_end : riemannianEDist I p
        (expMapIntrinsic (I := I) g hEnorm p (L • u)) = ENNReal.ofReal L := by
      rw [hscale, hv_exp]
      exact (ENNReal.ofReal_toReal hfin).symm
    refine ⟨u, ?_⟩
    change g.inner p u u = 1 ∧
      riemannianEDist I p
        (expMapIntrinsic (I := I) g hEnorm p (radius n • u)) =
          ENNReal.ofReal (radius n)
    exact ⟨hu, radial_eq_of_end (I := I) g hEnorm p u hu
      (radius_pos n).le hRL.le hL_end⟩
  have hK_succ (n : ℕ) : K (n + 1) ⊆ K n := by
    intro u hu
    change g.inner p u u = 1 ∧
      riemannianEDist I p
        (expMapIntrinsic (I := I) g hEnorm p (radius (n + 1) • u)) =
          ENNReal.ofReal (radius (n + 1)) at hu
    change g.inner p u u = 1 ∧
      riemannianEDist I p
        (expMapIntrinsic (I := I) g hEnorm p (radius n • u)) =
          ENNReal.ofReal (radius n)
    refine ⟨hu.1, ?_⟩
    exact radial_eq_of_end (I := I) g hEnorm p u hu.1
      (radius_pos n).le (by simp [radius]) hu.2
  have hK0 : IsCompact (K 0) :=
    (Exponential.gUnitSphere_isCompact (I := I) g p).of_isClosed_subset
      (hK_closed 0) (fun u hu ↦ by
        change g.inner p u u = 1 ∧
          riemannianEDist I p
            (expMapIntrinsic (I := I) g hEnorm p (radius 0 • u)) =
              ENNReal.ofReal (radius 0) at hu
        exact hu.1)
  obtain ⟨u, huK⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      K hK_succ hK_nonempty hK0 hK_closed
  have hu_mem (n : ℕ) : u ∈ K n := Set.mem_iInter.mp huK n
  have hu0 := hu_mem 0
  change g.inner p u u = 1 ∧
    riemannianEDist I p
      (expMapIntrinsic (I := I) g hEnorm p (radius 0 • u)) =
        ENNReal.ofReal (radius 0) at hu0
  have hu : g.inner p u u = 1 := hu0.1
  have hradial : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      riemannianEDist I p
        (expMapIntrinsic (I := I) g hEnorm p (t • u)) = ENNReal.ofReal t := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_ge t
    have htR : t ≤ radius n := hn.trans (by simp [radius])
    have hun := hu_mem n
    change g.inner p u u = 1 ∧
      riemannianEDist I p
        (expMapIntrinsic (I := I) g hEnorm p (radius n • u)) =
          ENNReal.ofReal (radius n) at hun
    exact radial_eq_of_end (I := I) g hEnorm p u hu ht htR hun.2
  let gamma : ℝ → M := fun t ↦ expMapIntrinsic (I := I) g hEnorm p (t • u)
  refine ⟨gamma, ?_, ?_, ?_⟩
  · simp only [gamma, zero_smul]
    exact Exponential.expMapIntrinsic_zero (I := I) g hEnorm p
  · have hgamma : gamma = intrinsicGeodesic (I := I) g hEnorm p u := by
      funext t
      change expMapIntrinsic (I := I) g hEnorm p (t • u) =
        intrinsicGeodesic (I := I) g hEnorm p u t
      rw [expMapIntrinsic_def,
        intrinsicGeodesic_smul (I := I) g hEnorm p u t]
    rw [hgamma]
    exact (intrinsicGeodesic_isGeodesic (I := I) g hEnorm p u).isGeodesicOn
      (Set.Ici 0)
  · intro s t hs hst
    exact pair_eq_of_radial (I := I) g hEnorm p u hu hradial hs hst



end DifferentialGeometry.Geometry.Comparison.HopfRinow

end

section

noncomputable section

open Bundle
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.Geometry.Comparison.HopfRinow

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M] [NoncompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

theorem exists_isometric_ray (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g) (p : M) :
    ∃ c : ℝ≥0 → M, Isometry c ∧ c 0 = p := by
  obtain ⟨gamma, hgamma⟩ := exists_minimizing_ray g hEnorm p
  let c : ℝ≥0 → M := fun s => gamma s
  refine ⟨c, ?_, hgamma.start_eq⟩
  apply Isometry.of_dist_eq
  intro s t
  have hdist (s t : ℝ≥0) (hst : s ≤ t) : dist (c s) (c t) = (t : ℝ) - s := by
    have hstreal : (s : ℝ) ≤ (t : ℝ) := hst
    have hh := hgamma.edist_eq s.coe_nonneg hstreal
    rw [← IsRiemannianManifold.out (I := I), edist_dist] at hh
    have h := congrArg ENNReal.toReal hh
    simpa only [ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_ofReal (sub_nonneg.mpr hstreal)] using h
  rcases le_total s t with hst | hts
  · rw [hdist s t hst, NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ t from hst))]
    ring
  · rw [dist_comm, hdist t s hts, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ s from hts))]

end DifferentialGeometry.Geometry.Comparison.HopfRinow

end

end

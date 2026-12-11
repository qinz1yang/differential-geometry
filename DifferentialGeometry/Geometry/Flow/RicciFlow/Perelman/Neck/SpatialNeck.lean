module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.InverseCapture
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckImageRadius
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckRegionBall
public import DifferentialGeometry.Geometry.Neck.NormalizedFootprint
public import DifferentialGeometry.Geometry.Neck.NormalizedSpatial
public import DifferentialGeometry.Geometry.Neck.PrecisionMonotonicity
public import DifferentialGeometry.Geometry.Neck.ProductCapExclusion

public section

set_option autoImplicit false
noncomputable section

section

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Neck

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

theorem exists_uniform_spatial_neck_closed_collar_radius {eps r : ℝ}
    (heps : 0 < eps) (hr : 0 ≤ r) (hfit : r < eps⁻¹) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
        (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (p : M) (nk : Neck.SpatialNeck g eps p),
        ∀ x ∈ nk.map '' (univ ×ˢ Icc (-r) r),
          riemannianEDistOf (scaleMetric (metricScalarAt g p) nk.Q_pos g) p x ≤
            ENNReal.ofReal B := by
  let L := (r + eps⁻¹) / 2
  have hL : 0 < L := by dsimp only [L]; positivity
  have hrL : r < L := by dsimp only [L]; linarith only [hfit]
  have hLeps : L < eps⁻¹ := by dsimp only [L]; linarith only [hfit]
  have hepsL : eps < L⁻¹ := (lt_inv_comm₀ heps hL).mpr hLeps
  obtain ⟨B, hB, hbound⟩ := Geometry.Neck.exists_uniform_spatial_neck_image_radius.{u} heps hepsL
  refine ⟨B, hB, ?_⟩
  intro M _ _ _ g p nk x hx
  obtain ⟨z, hz, rfl⟩ := hx
  apply hbound M g p nk z
  rw [inv_inv]
  exact ⟨hz.1, by linarith only [hz.2.1, hrL], by linarith only [hz.2.2, hrL]⟩

theorem eventually_spatial_neck_collar_subset_of_tendsto_endpoint
    {M : Type u} [MetricSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
    (hintrinsic : ∀ x y : M, riemannianEDistOf g x y = ENNReal.ofReal (dist x y))
    {eps r delta : ℝ} (hr : 0 ≤ r) (hfit : r < eps⁻¹)
    (U : Set M) (endpoint : UniformSpace.Completion M) (hdelta : 0 < delta)
    (hcapture : {x : M | dist (x : UniformSpace.Completion M) endpoint < delta} ⊆ U)
    (p : ℕ → M) (t : ℕ → ℝ) (neck : ∀ n, Neck.SpatialNeck g eps (p n))
    (ht : Tendsto t atTop (𝓝 0)) (htpos : ∀ n, 0 < t n)
    (hradial : ∀ n, dist (p n : UniformSpace.Completion M) endpoint = t n)
    (hscale : ∀ n, 1 ≤ metricScalarAt g (p n) * (t n)^2) :
    ∀ᶠ n in atTop, (neck n).map '' (univ ×ˢ Icc (-r) r) ⊆ U := by
  obtain ⟨B, hB, hbound⟩ := exists_uniform_spatial_neck_closed_collar_radius.{u}
    (neck 0).eps_pos hr hfit
  have hlimit : Tendsto (fun n => (B + 1) * t n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul (B + 1)
  filter_upwards [hlimit.eventually_lt_const hdelta] with n hn
  intro x hx
  apply hcapture
  have hroot : 0 < Real.sqrt (metricScalarAt g (p n)) := Real.sqrt_pos.mpr (neck n).Q_pos
  have hrootScale : 1 ≤ Real.sqrt (metricScalarAt g (p n)) * t n := by
    have hsq : (1 : ℝ) ^ 2 ≤ (Real.sqrt (metricScalarAt g (p n)) * t n) ^ 2 := by
      rw [one_pow, mul_pow, Real.sq_sqrt (neck n).Q_pos.le]
      exact hscale n
    have hnn : 0 ≤ Real.sqrt (metricScalarAt g (p n)) * t n :=
      mul_nonneg hroot.le (htpos n).le
    exact (sq_le_sq₀ zero_le_one hnn).mp hsq
  have hb := hbound M g (p n) (neck n) x hx
  rw [edistOf_scale, hintrinsic, ← ENNReal.ofReal_mul hroot.le] at hb
  have hdist := (ENNReal.ofReal_le_ofReal_iff hB.le).mp hb
  have hxbound : dist (p n) x ≤ B * t n := by
    have hm := mul_le_mul_of_nonneg_right hdist (htpos n).le
    have hh := mul_le_mul_of_nonneg_right hrootScale (dist_nonneg (x := p n) (y := x))
    nlinarith only [hm, hh]
  have htri := dist_triangle (x : UniformSpace.Completion M) (p n) endpoint
  rw [UniformSpace.Completion.dist_eq, hradial, dist_comm x (p n)] at htri
  change dist (x : UniformSpace.Completion M) endpoint < delta
  have hbnd : dist (x : UniformSpace.Completion M) endpoint ≤ (B + 1) * t n := by
    nlinarith only [htri, hxbound]
  exact hbnd.trans_lt hn

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Neck
end
end

section

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck

open DifferentialGeometry.Geometry.Curvature

universe u

theorem exists_buffered_long_neck_region
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M} {δ₀ δ eps : ℝ} {k : ℕ}
    (N : NormalizedNeck g δ₀ k) (hδ : δ₀ ≤ δ) (hδ1 : δ < 1)
    (hprecision : δ₀ ≤ eps) (hsmall : eps ≤ 1 / 8646) (hk : ⌈eps⁻¹⌉₊ ≤ k)
    (a : ℝ) (ha : 24 < a) (hpublic : δ⁻¹ + 1 ≤ a) (hfit : 4 * a < eps⁻¹) :
    ∃ U K : Set M,
      U = N.chart '' {z : neckBuffer δ₀ | -a ≤ z.val.2 ∧ z.val.2 ≤ a} ∧
      K = N.chart '' {z : neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a} ∧
      IsCompact U ∧ IsConnected U ∧ IsCompact K ∧ IsConnected K ∧ U ⊆ interior K ∧
      N.center ∈ U ∧ range (N.monoDelta hδ hδ1).chart ⊆ interior U ∧
      riemannianClosedBallOf g N.center ((4*a/5) / Real.sqrt N.scale) ⊆ interior U ∧
      U ⊆ riemannianBallOf g N.center ((7*a/5) / Real.sqrt N.scale) ∧
      IsCompact (riemannianClosedBallOf g N.center (2*a/Real.sqrt N.scale)) ∧
      riemannianClosedBallOf g N.center (2*a/Real.sqrt N.scale) ⊆ interior K ∧
      K ⊆ riemannianBallOf g N.center (4*a/Real.sqrt N.scale) ∧
      ∀ x ∈ K, N.scale/2 ≤ metricScalarAt g x ∧ metricScalarAt g x ≤ 2*N.scale := by
  obtain ⟨K,hKexact,hK,hKconn,_,hchart,hcball,hball,houter,hscalar⟩ :=
    N.exists_compact_long_neck_footprint hδ hδ1 hprecision hsmall hk a ha hpublic hfit
  obtain ⟨nk,_,hmap⟩ := N.exists_spatialNeck hprecision (hsmall.trans_lt (by norm_num)) hk
  have hepspos : 0 < eps := N.delta_pos.trans_le hprecision
  have hinv : eps⁻¹ ≤ δ₀⁻¹ := inv_anti₀ N.delta_pos hprecision
  have ha0 : 0 < a := by linarith only [ha]
  have haδ : a < eps⁻¹ := by linarith only [ha0, hfit]
  have hslab : (univ ×ˢ Icc (-a) a : Set NeckCylinder) ⊆ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ := by
    intro z hz
    exact ⟨hz.1,(neg_lt_neg haδ).trans_le hz.2.1,hz.2.2.trans_lt haδ⟩
  let U := nk.map '' (univ ×ˢ Icc (-a) a)
  have hU : IsCompact U := (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    (nk.map.contMDiffOn_toFun.continuousOn.mono (hslab.trans nk.domain))
  let : ConnectedSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]))
      (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (by norm_num : (0 : ℝ) ≤ 1))
  have hUconn : IsConnected U := (isConnected_univ.prod (isConnected_Icc (by linarith only [ha0] : -a ≤ a))).image nk.map
    (nk.map.contMDiffOn_toFun.continuousOn.mono (hslab.trans nk.domain))
  have hUexact : U = N.chart '' {z : neckBuffer δ₀ | -a ≤ z.val.2 ∧ z.val.2 ≤ a} := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hzbuf : z ∈ neckBuffer δ₀ := by
        constructor <;> linarith only [hz.2.1, hz.2.2, haδ, hinv]
      exact ⟨⟨z,hzbuf⟩,hz.2,(hmap ⟨z,hzbuf⟩).symm⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.val,⟨mem_univ _,hz⟩,hmap z⟩
  have hinter : nk.map '' (univ ×ˢ Ioo (-a) a) ⊆ interior U := by
    have hopen := nk.map.toOpenPartialHomeomorph.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_Ioo)
      (fun z hz => nk.domain (hslab ⟨hz.1,hz.2.1.le,hz.2.2.le⟩))
    exact hopen.subset_interior_iff.mpr (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self))
  have hchartU : range (N.monoDelta hδ hδ1).chart ⊆ interior U := by
    rintro x ⟨q,rfl⟩
    apply hinter
    refine ⟨q.val,⟨mem_univ _,?_,?_⟩,?_⟩
    · linarith only [q.property.1, hpublic]
    · linarith only [q.property.2, hpublic]
    · exact hmap (TopologicalSpace.Opens.inclusion (neckBuffer_le_of_le N.delta_pos hδ) q)
  have hUK : U ⊆ interior K := by
    let V := nk.map '' (univ ×ˢ Ioo (-(3*a)) (3*a))
    have hVopen : IsOpen V := nk.map.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (isOpen_univ.prod isOpen_Ioo) (fun z hz => nk.domain ⟨hz.1,
        by linarith only [hz.2.1, hfit, ha0],
        by linarith only [hz.2.2, hfit, ha0]⟩)
    have hVK : V ⊆ K := by
      rw [hKexact]
      rintro x ⟨z,hz,rfl⟩
      have hzbuf : z ∈ neckBuffer δ₀ := by
        constructor <;> linarith only [hz.2.1, hz.2.2, hfit, hinv, ha0]
      exact ⟨⟨z,hzbuf⟩,⟨hz.2.1.le,hz.2.2.le⟩,(hmap ⟨z,hzbuf⟩).symm⟩
    apply (image_mono ?_).trans (hVopen.subset_interior_iff.mpr hVK)
    intro z hz
    exact ⟨hz.1,by linarith only [hz.2.1, ha0],by linarith only [hz.2.2, ha0]⟩
  have hinner : riemannianClosedBallOf g N.center ((4*a/5)/Real.sqrt N.scale) ⊆ interior U := by
    have hcap := nk.ball_subset_image_slab (by linarith only [ha0] : 0 < 9*a/10)
      (by linarith only [haδ, ha0] : 9*a/10 < eps⁻¹)
    have hsqrt : 9/10 < Real.sqrt (1-eps) := by
      have hs := Real.sq_sqrt (by linarith only [hsmall] : 0 ≤ 1-eps)
      nlinarith only [hs, Real.sqrt_nonneg (1-eps), hsmall]
    have hr : (4*a/5)/Real.sqrt N.scale < (9*a/10)*Real.sqrt (1-eps)/Real.sqrt (metricScalarAt g N.center) := by
      rw [← N.scale_scalar]
      apply div_lt_div_of_pos_right _ (Real.sqrt_pos.mpr N.scale_pos)
      calc
        4*a/5 < (9*a/10)*(9/10) := by linarith only [ha0]
        _ < (9*a/10)*Real.sqrt (1-eps) :=
          mul_lt_mul_of_pos_left hsqrt (by linarith only [ha0])
    intro x hx
    obtain ⟨z,hz,rfl⟩ := hcap (hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (div_pos (mul_pos (by linarith only [ha0]) (Real.sqrt_pos.mpr (by linarith only [hsmall])))
        (Real.sqrt_pos.mpr nk.Q_pos))).mpr hr))
    exact hinter ⟨z,⟨hz.1,by linarith only [hz.2.1, ha0],
      by linarith only [hz.2.2, ha0]⟩,rfl⟩
  have hUouter : U ⊆ riemannianBallOf g N.center ((7*a/5)/Real.sqrt N.scale) := by
    have hsqrt : Real.sqrt (1+eps) < 11/10 := by
      have hs := Real.sq_sqrt (by linarith only [hepspos] : 0 ≤ 1+eps)
      nlinarith only [hs, Real.sqrt_nonneg (1+eps), hsmall]
    have hr : (a+6)*Real.sqrt (1+eps)/Real.sqrt (metricScalarAt g N.center) < (7*a/5)/Real.sqrt N.scale := by
      rw [← N.scale_scalar]
      apply div_lt_div_of_pos_right _ (Real.sqrt_pos.mpr N.scale_pos)
      calc
        (a+6)*Real.sqrt (1+eps) < (a+6)*(11/10) :=
          mul_lt_mul_of_pos_left hsqrt (by linarith only [ha0])
        _ < 7*a/5 := by linarith only [ha]
    intro x hx
    exact (nk.image_slab_subset_closedBall ha0.le haδ hx).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (div_pos (by positivity) (Real.sqrt_pos.mpr N.scale_pos))).mpr hr)
  refine ⟨U,K,hUexact,hKexact,hU,hUconn,hK,hKconn,hUK,?_,hchartU,hinner,hUouter,hcball,hball,houter,hscalar⟩
  exact ⟨(nk.center,0),⟨mem_univ _,by constructor <;> linarith only [ha0]⟩,nk.center_eq⟩

end DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck

namespace DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck

variable {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M} {δ : ℝ} {k : ℕ}

end DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck
end
end

section


open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Neck

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

variable {X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel}
  {L : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel} {subseq : ℕ → ℕ}
  {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [T2Space N]
  [ConnectedSpace N]

private theorem nonempty_diffeomorph_sphere_of_pointed_product_limit_of_scalar_lower_bound
    (Phi : Convergence.PointedRiemannianConvergenceMaps X L subseq) (C : Convergence.MetricConvergenceData Phi)
    (hcanonical : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Phi k)
    (hcomplete : MetricComplete L)
    (h : SmoothRiemannianMetric J N) (hdim : Module.finrank ℝ F = 2)
    (e : (N × ℝ) ≃ₘ⟮J.prod 𝓘(ℝ), DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ L.M)
    (hemetric : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross L.metric e = h.prod (euclideanMetric (E := ℝ)))
    (z : L.M) {q : ℝ} (hq : 0 < q)
    (hneck : ∀ᶠ k in atTop, ∃ eps : ℝ, eps ≤ 1 / 1000 ∧
      Nonempty (Geometry.Neck.SpatialNeck (X.obj (subseq k)).metric eps (Phi.map k z)))
    (hscalar : ∀ᶠ k in atTop, q ≤ metricScalarAt (X.obj (subseq k)).metric (Phi.map k z)) :
    Nonempty (N ≃ₘ⟮J, (𝓡 2)⟯ Sphere 2) := by
  let _ : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let proj : L.M → N := fun x => (e.symm x).1
  have hproj : Function.Surjective proj := fun y => ⟨e (y, 0), by simp [proj]⟩
  let _ : SigmaCompactSpace N := isSigmaCompact_univ_iff.mp (by
    rw [← hproj.range_eq]
    exact isSigmaCompact_range (continuous_fst.comp e.symm.continuous))
  let R : ℝ := 7 / Real.sqrt q
  have hR : 0 < R := div_pos (by norm_num) (Real.sqrt_pos.mpr hq)
  have hLC : RiemannianMetricComplete L.metric := ⟨hcomplete⟩
  let KL : Set L.M := riemannianClosedBallOf L.metric z (2 * R)
  have hKL : IsCompact KL := hLC.closedEBall_isCompact z (2 * R)
  have hconvLarge : Convergence.metricSourceConvergesOn Phi (CanonicalMetricCompactness.canonicalSourceData Phi)
      (riemannianClosedBallOf L.metric z (3 * R)) 0 := by
    intro ε hε
    obtain ⟨k, hk⟩ := C.converges _ (hLC.closedEBall_isCompact z (3 * R)) 0 ε hε
    refine ⟨k, fun j hj => ?_⟩
    have hh := hk j hj
    rw [hcanonical j] at hh
    exact hh
  have hcapture := Convergence.pointed_metric_eventually_inverse_ball_capture z (r := R) (factor := 2)
    hR.le (by norm_num) (by linarith : 2 * R < 3 * R)
    (hLC.closedEBall_isCompact z (3 * R)) hconvLarge
  obtain ⟨kcap, hcap⟩ := eventually_atTop.mp hcapture
  let K : Set (N × ℝ) := e.symm '' KL
  have hK : IsCompact K := hKL.image e.symm.continuous
  let _ : LocallyCompactSpace H := J.locallyCompactSpace
  let _ : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace H N
  obtain ⟨B, hB, hKB⟩ := exists_compact_superset hK
  let O : TopologicalSpace.Opens (N × ℝ) := ⟨interior B, isOpen_interior⟩
  let A : Set O := (Subtype.val : O → N × ℝ) ⁻¹' K
  have hA : IsCompact A := by
    apply (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr
    have heq : (Subtype.val : O → N × ℝ) '' A = K := by
      rw [image_preimage_eq_of_subset]
      intro x hx
      exact ⟨⟨x, hKB hx⟩, rfl⟩
    rwa [heq]
  let η : ℝ := min (1 / 8) (q / 23040)
  have hη : 0 < η := by dsimp only [η]; positivity
  have hηquarter : η ≤ 1 / 4 := (min_le_left _ _).trans (by norm_num)
  have hηq : 720 * η < q / 16 := by
    have hh : η ≤ q / 23040 := min_le_right _ _
    linarith
  obtain ⟨kclose, hclose⟩ := Convergence.pointedMaps_eventually_fixedDomain_metric_close Phi C hcanonical e O
    B hB interior_subset A hA 2 η hη
  obtain ⟨k, hkneck, hkscalar, hkc, hkk⟩ :=
    (hneck.and (hscalar.and ((eventually_ge_atTop kcap).and (eventually_ge_atTop kclose)))).exists
  obtain ⟨eps, heps, ⟨nk⟩⟩ := hkneck
  obtain ⟨f, hf, hfval, hfclose⟩ := hclose k hkk
  have hfdim : Module.finrank ℝ (F × ℝ) = Module.finrank ℝ ThreeSpace := by
    simp only [Module.finrank_prod, hdim, Module.finrank_self]
    simp [ThreeSpace]
  obtain ⟨V, Ψ, hV, hΨ, hΨinv, hmetric⟩ :=
    exists_diffeomorph_onto_range_pullback_eq_immersionInducedMetric (X.obj (subseq k)).metric
      hf.isImmersion hf.isEmbedding.injective hfdim
  have hpre (a : Sphere 2) :
      ∃ w : O, w.val ∈ K ∧ f w = nk.map (a, 0) := by
    have hball := nk.central_sphere_subset_closedBall
      (show nk.map (a, 0) ∈ nk.map '' (univ ×ˢ ({0} : Set ℝ)) from
        ⟨(a, 0), ⟨mem_univ _, mem_singleton 0⟩, rfl⟩)
    have hballR : nk.map (a, 0) ∈
        riemannianClosedBallOf (X.obj (subseq k)).metric (Phi.map k z) R := by
      apply hball.trans (ENNReal.ofReal_le_ofReal ?_)
      exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hq)
        (Real.sqrt_le_sqrt hkscalar)
    obtain ⟨htarget, _, hinball, hright⟩ := (hcap k hkc).2 _ hballR
    let y := (Phi.partialDiffeomorph k).symm (nk.map (a, 0))
    have hyK : e.symm y ∈ K := ⟨y, hinball, rfl⟩
    refine ⟨⟨e.symm y, hKB hyK⟩, hyK, ?_⟩
    rw [hfval]
    change Phi.map k (e (e.symm y)) = _
    rw [e.apply_symm_apply]
    exact hright
  have himage (a : Sphere 2) : nk.map (a, 0) ∈ V := by
    change nk.map (a, 0) ∈ (V : Set (X.obj (subseq k)).M)
    rw [hV]
    obtain ⟨w, _, hw⟩ := hpre a
    exact ⟨w, hw⟩
  have hpreA (y : V) (hy : y.val ∈ range (fun a : Sphere 2 => nk.map (a, 0))) : Ψ.symm y ∈ A := by
    obtain ⟨a, ha⟩ := hy
    obtain ⟨w, hwK, hw⟩ := hpre a
    have hwy : Ψ w = y := Subtype.ext ((hΨ w).trans (hw.trans ha))
    rw [← hwy, Ψ.symm_apply_apply]
    exact hwK
  obtain ⟨ψ, _, _, _⟩ := nk.exists_diffeomorph_graph_in_product_chart heps
    (show (0 : ℝ) ∈ Ioo (-eps⁻¹) eps⁻¹ from
      ⟨neg_lt_zero.mpr (inv_pos.mpr nk.eps_pos), inv_pos.mpr nk.eps_pos⟩)
    h hdim O V Ψ himage hηquarter
    (hηq.trans_le (div_le_div_of_nonneg_right hkscalar (by norm_num))) (by
      intro y hy m hm
      rw [hmetric, ← hemetric]
      exact ((Convergence.CovariantDerivative.derivNorm_le_sup hA hm _ _ _ (hpreA y hy)).trans_lt hfclose).le)
  exact ⟨ψ⟩

theorem nonempty_diffeomorph_sphere_of_pointed_product_limit_of_spatialNecks
    (Phi : Convergence.PointedRiemannianConvergenceMaps X L subseq) (C : Convergence.MetricConvergenceData Phi)
    (hcanonical : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Phi k)
    (hcomplete : MetricComplete L)
    (h : SmoothRiemannianMetric J N) (hdim : Module.finrank ℝ F = 2)
    (e : (N × ℝ) ≃ₘ⟮J.prod 𝓘(ℝ), DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ L.M)
    (hemetric : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross L.metric e = h.prod (euclideanMetric (E := ℝ)))
    (z : L.M) (hz : 0 < metricScalarAt L.metric z)
    (hneck : ∀ᶠ k in atTop, ∃ eps : ℝ, eps ≤ 1 / 1000 ∧
      Nonempty (Geometry.Neck.SpatialNeck (X.obj (subseq k)).metric eps (Phi.map k z))) :
    Nonempty (N ≃ₘ⟮J, (𝓡 2)⟯ Sphere 2) := by
  have hscalar : ∀ᶠ k in atTop,
      metricScalarAt L.metric z / 2 ≤ metricScalarAt (X.obj (subseq k)).metric (Phi.map k z) :=
    ((Convergence.pointedScalar_tendsto_of_metricCG_canonical_domains C hcanonical z).eventually
      (Ioi_mem_nhds (show metricScalarAt L.metric z / 2 < metricScalarAt L.metric z by linarith))).mono
        (fun _ hi => hi.le)
  exact nonempty_diffeomorph_sphere_of_pointed_product_limit_of_scalar_lower_bound
    Phi C hcanonical hcomplete h hdim e hemetric z (by positivity) hneck hscalar

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Neck
end
end

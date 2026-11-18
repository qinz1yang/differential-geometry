module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckRegionBall
public import DifferentialGeometry.Geometry.Neck.NormalizedFootprint
public import DifferentialGeometry.Geometry.Neck.PrecisionMonotonicity
public import DifferentialGeometry.Geometry.Neck.NormalizedSpatial

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u

theorem NormalizedNeck.exists_buffered_long_neck_region
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric ThreeModel M} {δ₀ δ eps : ℝ} {k : ℕ}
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
  let : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) (by norm_num : (0 : ℝ) ≤ 1))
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

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric ThreeModel M} {δ : ℝ} {k : ℕ}

end DifferentialGeometry.RicciFlow.Surgery.Topology

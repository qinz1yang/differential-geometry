module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapComparisonTransport
public import DifferentialGeometry.Geometry.Metric.Convergence.ComparisonRestriction
public import DifferentialGeometry.Geometry.Neck.CylinderReference

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.RicciRestriction
open DifferentialGeometry.Topology.Homotopy.LoopModel DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]

structure TruncatedNeck (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) (D : Analysis.TimeInterval.RealTimeInterval)
    (eps depth : ℝ) (x : M) (t : ℝ) where
  eps_pos : 0 < eps
  eps_small : eps < 1 / 11
  depth_pos : 0 < depth
  depth_le_one : depth ≤ 1
  Q_pos : 0 < S.scalar t x
  cylinder : Geometry.Neck.CylinderReference
  map : PartialDiffeomorph Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Geometry.Neck.Cylinder M ∞
  center : Sphere 2
  center_eq : map (center, 0) = x
  domain : univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ ⊆ map.source
  time_domain : Icc (t - depth * (S.scalar t x)⁻¹) t ⊆ D.carrier
  comparison : DifferentialGeometry.Geometry.Neck.MetricComparisonOn cylinder.metric
    (rescaledMetric S t (S.scalar t x) Q_pos) map
    (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) (Icc (-depth) 0) (⌈eps⁻¹⌉₊) eps

variable [T2Space M] [SigmaCompactSpace M] {D : Analysis.TimeInterval.RealTimeInterval}
  {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {eps depth t : ℝ}

def TruncatedNeck.mono {x : M} (neck : TruncatedNeck S D eps depth x t) {eps' : ℝ}
    (heps : eps ≤ eps') (hsmall : eps' < 1 / 11) : TruncatedNeck S D eps' depth x t where
  eps_pos := lt_of_lt_of_le neck.eps_pos heps
  eps_small := hsmall
  depth_pos := neck.depth_pos
  depth_le_one := neck.depth_le_one
  Q_pos := neck.Q_pos
  cylinder := neck.cylinder
  map := neck.map
  center := neck.center
  center_eq := neck.center_eq
  domain := by
    have hle : eps'⁻¹ ≤ eps⁻¹ := inv_anti₀ neck.eps_pos heps
    exact fun y hy => neck.domain (prod_mono (subset_refl _)
      (Ioo_subset_Ioo (neg_le_neg hle) hle) hy)
  time_domain := neck.time_domain
  comparison := by
    have hle : eps'⁻¹ ≤ eps⁻¹ := inv_anti₀ neck.eps_pos heps
    exact (neck.comparison).mono (prod_mono (subset_refl _)
      (Ioo_subset_Ioo (neg_le_neg hle) hle)) (Nat.ceil_mono hle) heps

def TruncatedNeck.restrictOpen {U : TopologicalSpace.Opens M}
    {S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := U)} {x : U} (nk : TruncatedNeck S D eps depth (x : M) t)
    (hS : ∀ τ, S'.metric τ = (S.metric τ).restrictOpen U)
    (hmap : nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ⊆ U) :
    TruncatedNeck S' D eps depth x t := by
  let i := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) U ⟨x⟩
  have hitarget : i.target = (U : Set M) := U.openPartialHomeomorphSubtypeCoe_target ⟨x⟩
  let F := nk.map.trans i.symm
  have hdom : univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ ⊆ F.source := by
    intro y hy
    change y ∈ (nk.map.trans i.symm).source
    rw [PartialDiffeomorph.trans_source]
    refine ⟨nk.domain hy, ?_⟩
    change nk.map y ∈ i.target
    rw [hitarget]
    exact hmap ⟨y, hy, rfl⟩
  have hval (y : Geometry.Neck.Cylinder) (hy : y ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) :
      (F y : M) = nk.map y := by
    change (((nk.map.trans i.symm) y) : M) = nk.map y
    rw [PartialDiffeomorph.trans_apply]
    apply i.right_inv'
    rw [hitarget]
    exact hmap ⟨y, hy, rfl⟩
  have hdf (y : Geometry.Neck.Cylinder) (hy : y ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) :
      mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y = mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map y := by
    have hlocal : (fun z => (F z : M)) =ᶠ[𝓝 y] nk.map :=
      Filter.eventuallyEq_of_mem ((isOpen_univ.prod isOpen_Ioo).mem_nhds hy) hval
    have hFd := (F.contMDiffOn_toFun.contMDiffAt
      (F.open_source.mem_nhds (hdom hy))).mdifferentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    have hcomp := mfderiv_comp y (hasMFDerivAt_subtype_val (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) U (F y)).mdifferentiableAt hFd
    rw [mfderiv_subtype_val] at hcomp
    have heq : mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun z => (F z : M)) y = mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map y :=
      hlocal.mfderiv_eq
    ext v
    have hc : mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun z => (F z : M)) y v = mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y v :=
      DFunLike.congr_fun hcomp v
    exact hc.symm.trans (DFunLike.congr_fun heq v)
  have hR : S'.scalar t x = S.scalar t (x : M) := by
    change metricScalarAt (S'.metric t) x = metricScalarAt (S.metric t) (x : M)
    rw [hS t]
    exact metricScalarAt_restrictOpen _ U x
  have hQ : 0 < S'.scalar t x := hR.symm ▸ nk.Q_pos
  refine
    { eps_pos := nk.eps_pos
      eps_small := nk.eps_small
      depth_pos := nk.depth_pos
      depth_le_one := nk.depth_le_one
      Q_pos := hQ
      cylinder := nk.cylinder
      map := F
      center := nk.center
      center_eq := ?_
      domain := hdom
      time_domain := by rw [hR]; exact nk.time_domain
      comparison := ?_ }
  · apply Subtype.ext
    exact (hval (nk.center, 0) ⟨mem_univ _, neg_lt_zero.mpr (inv_pos.mpr nk.eps_pos),
      inv_pos.mpr nk.eps_pos⟩).trans nk.center_eq
  · refine
      { pullback := nk.comparison.pullback
        pullback_eq := ?_
        jet := nk.comparison.jet
        jet_zero := nk.comparison.jet_zero
        jet_succ := nk.comparison.jet_succ
        equivalence := nk.comparison.equivalence
        close := nk.comparison.close }
    intro τ y hy v
    rw [nk.comparison.pullback_eq τ y hy v]
    simp only [rescaledMetric, scaleMetric_inner, hS, SmoothRiemannianMetric.restrictOpen_inner,
      hR, hdf y hy]
    exact congrArg (fun w => S.scalar t (x : M) * ((S.metric (parabolicTime t
      (S.scalar t (x : M)) τ)).inner w) _ _) (hval y hy).symm

theorem StrongNeck.comparison_jet_differentiableWithinAt_of_lt_one {x : M}
    (hS : IsSolutionOn S D) (nk : StrongNeck S D eps x t) {d : ℝ} (hd : d < 1)
    (hreg : Ioo (t - (S.scalar t x)⁻¹) t ⊆ D.regular)
    (q : ℕ) {s : ℝ} (hs : s ∈ Icc (-d) 0)
    (y : Geometry.Neck.Cylinder) (hy : y ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)
    (v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel y) :
    DifferentiableWithinAt ℝ (fun r => nk.comparison.jet q r y v) (Icc (-1 : ℝ) 0) s := by
  let Q : ℝ := S.scalar t x
  have hQ : 0 < Q := nk.Q_pos
  have hd0 : 0 ≤ d := neg_nonpos.mp (hs.1.trans hs.2)
  set e : ℝ := (1 + d) / 2 with he
  have hde : d < e := by rw [he]; linarith only [hd]
  have he1 : e < 1 := by rw [he]; linarith only [hd]
  have he0 : 0 < e := by rw [he]; linarith only [hd0]
  have hQi : 0 < Q⁻¹ := inv_pos.mpr hQ
  have hac : t - Q⁻¹ < t - e * Q⁻¹ :=
    sub_lt_sub_left (mul_lt_of_lt_one_left hQi he1) t
  have hct : t - e * Q⁻¹ < t := sub_lt_self t (mul_pos he0 hQi)
  have hslab : Icc (t - Q⁻¹) t ⊆ D.carrier := nk.time_domain
  let w : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (nk.map y) := fun j => mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map y (v j)
  have hsource0 := (tensor0SEvalCLM (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (x := nk.map y) w).contDiff.comp_contDiffOn
    (metricTensor_contDiffOn_time S hS hac hct hslab hreg (nk.map y))
  have htime : ContDiff ℝ ∞ (parabolicTime t Q) :=
    contDiff_const.add (contDiff_id.div_const Q)
  have hmap : MapsTo (parabolicTime t Q) (Icc (-e) 0) (Icc (t - e * Q⁻¹) t) := by
    intro r hr
    have h1 : (-e) / Q ≤ r / Q := div_le_div_of_nonneg_right hr.1 hQ.le
    have h2 : r / Q ≤ 0 := div_nonpos_of_nonpos_of_nonneg hr.2 hQ.le
    constructor
    · change t - e * Q⁻¹ ≤ t + r / Q
      rw [neg_div, div_eq_mul_inv] at h1
      linarith only [h1]
    · change t + r / Q ≤ t
      exact add_le_of_nonpos_right h2
  have hsource : ContDiffOn ℝ ∞
      (fun r => (S.metric (parabolicTime t Q r)).inner (nk.map y) (w 0) (w 1))
      (Icc (-e) 0) := by
    have hh := hsource0.comp htime.contDiffOn hmap
    change ContDiffOn ℝ ∞
      (fun r => metricTensorField (S.metric (parabolicTime t Q r)) (nk.map y) w)
      (Icc (-e) 0) at hh
    simpa only [metricTensorField_apply] using hh
  have hscaled : ContDiffOn ℝ ∞
      (fun r => (rescaledMetric S t (S.scalar t x) nk.Q_pos r).inner
        (nk.map y) (w 0) (w 1)) (Icc (-e) 0) := by
    simpa only [rescaledMetric, scaleMetric_inner, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family,
      Function.comp_def, smul_eq_mul, Q] using hsource.const_smul Q
  have hpull : ContDiffOn ℝ ∞ (fun r => nk.comparison.pullback r y v) (Icc (-e) 0) :=
    hscaled.congr (fun r _ => nk.comparison.pullback_eq r y hy v)
  have hcylinder : ContDiffOn ℝ ∞
      (fun r => (nk.cylinder.metric r).inner y (v 0) (v 1)) (Icc (-e) 0) := by
    have hh : ContDiff ℝ ∞ (fun r : ℝ =>
        2 * (1 - r) * inner ℝ
          (show ThreeSpace from mfderiv DifferentialGeometry.Geometry.Neck.SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun z : Sphere 2 => (z : ThreeSpace)) y.1 (v 0).1)
          (show ThreeSpace from mfderiv DifferentialGeometry.Geometry.Neck.SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun z : Sphere 2 => (z : ThreeSpace)) y.1 (v 1).1) +
            (v 0).2 * (v 1).2) :=
      ((contDiff_const.mul (contDiff_const.sub contDiff_id)).mul contDiff_const).add
        contDiff_const
    exact hh.contDiffOn.congr (fun r hr => nk.cylinder.inner_eq r hr.2 y (v 0) (v 1))
  have hzero : ContDiffOn ℝ ∞ (fun r => nk.comparison.jet 0 r y v) (Icc (-e) 0) :=
    (hpull.sub hcylinder).congr (fun r _ => nk.comparison.jet_zero r y v)
  have hse : s ∈ Icc (-e) 0 := ⟨(neg_le_neg hde.le).trans hs.1, hs.2⟩
  have hnhds : Icc (-e) 0 ∈ 𝓝[Icc (-1 : ℝ) 0] s := by
    refine mem_nhdsWithin.mpr
      ⟨Ioi (-e), isOpen_Ioi, (neg_lt_neg hde).trans_le hs.1, ?_⟩
    rintro r ⟨hr1, hr2⟩
    exact ⟨le_of_lt hr1, hr2.2⟩
  have hzeroAt : ContDiffWithinAt ℝ ∞ (fun r => nk.comparison.jet 0 r y v) (Icc (-1 : ℝ) 0) s := by
    rw [← contDiffWithinAt_inter' hnhds]
    exact (hzero s hse).mono inter_subset_right
  have hs1 : s ∈ Icc (-1 : ℝ) 0 := ⟨(neg_le_neg hd.le).trans hs.1, hs.2⟩
  exact (DifferentialGeometry.Analysis.contDiffWithinAt_derivWithin_tower
    (f := fun b r => nk.comparison.jet b r y v)
    (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0)) hs1 hzeroAt
    (fun b r hr => nk.comparison.jet_succ b r hr y hy v) q).differentiableWithinAt (by simp)

def TruncatedNeck.ofStrongNeck {x : M} (nk : StrongNeck S D eps x t) (hd : 0 < depth)
    (hd1 : depth ≤ 1)
    (hdiff : ∀ b, ∀ s ∈ Icc (-depth) 0, ∀ y ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹,
      ∀ v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel y,
        DifferentiableWithinAt ℝ (fun a => nk.comparison.jet b a y v) (Icc (-1 : ℝ) 0) s) :
    TruncatedNeck S D eps depth x t where
  eps_pos := nk.eps_pos
  eps_small := nk.eps_small
  depth_pos := hd
  depth_le_one := hd1
  Q_pos := nk.Q_pos
  cylinder := nk.cylinder
  map := nk.map
  center := nk.center
  center_eq := nk.center_eq
  domain := nk.domain
  time_domain := fun _ hr => nk.time_domain
    ⟨le_trans (sub_le_sub_left (mul_le_of_le_one_left (inv_nonneg.mpr nk.Q_pos.le) hd1) t) hr.1,
      hr.2⟩
  comparison := DifferentialGeometry.Geometry.Neck.MetricComparisonOn.restrictTimes nk.comparison
    (Icc_subset_Icc (neg_le_neg hd1) le_rfl)
    (uniqueDiffOn_Icc (neg_lt_zero.mpr hd)) hdiff

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

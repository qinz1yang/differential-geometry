module

public import DifferentialGeometry.Geometry.Measure.Area.AttachmentInnerArea
public import DifferentialGeometry.Geometry.Measure.Area.AttachmentSectorArea
public import DifferentialGeometry.Topology.LoopSpace.AnnulusDecomposition
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import DifferentialGeometry.Topology.Manifold.ModelChange.StandardModel
public import DifferentialGeometry.Geometry.Metric.Comparison.MetricEquivalence
public import DifferentialGeometry.Topology.Homotopy.LoopModel
public import DifferentialGeometry.Analysis.Elliptic.ComplexPlane.Strip

@[expose] public section

noncomputable section




open Bundle Manifold Set DifferentialGeometry MeasureTheory Metric
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M] [PreconnectedSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [FiniteDimensional ℝ E] [PreconnectedSpace M] in
theorem attachDiskAnnulus_riemannian_lipschitz
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {u : ℂ → M} {H : ℝ × loopCircle → M} {Ku Kh : ℝ≥0}
    (hu : ∀ z w, riemannianEDistOf g (u z) (u w) ≤ (Ku : ℝ≥0∞) * edist z w)
    (hH : ∀ p q, riemannianEDistOf g (H p) (H q) ≤ (Kh : ℝ≥0∞) * edist p q)
    (hglue : ∀ θ : loopCircle, u (AddCircle.toCircle θ : ℂ) = H (0, θ)) :
    ∃ K : ℝ≥0, ∀ z w,
      riemannianEDistOf g (attachDiskAnnulus u H z) (attachDiskAnnulus u H w) ≤
        (K : ℝ≥0∞) * edist z w := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) M
  have hu' : LipschitzWith Ku u := hu
  have hH' : LipschitzWith Kh H := hH
  exact ⟨_, attachDiskAnnulus_lipschitz hu' hH' hglue⟩

omit [PreconnectedSpace M] in
theorem attachDiskAnnulus_area (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {u : ℂ → M} {H : ℝ × loopCircle → M} {Ku Kh : ℝ≥0}
    (hu : ∀ z w, riemannianEDistOf g (u z) (u w) ≤ (Ku : ℝ≥0∞) * edist z w)
    (hH : ∀ p q, riemannianEDistOf g (H p) (H q) ≤ (Kh : ℝ≥0∞) * edist p q)
    (hglue : ∀ θ : loopCircle, u (AddCircle.toCircle θ : ℂ) = H (0, θ)) :
    riemannianArea g (attachDiskAnnulus u H) (closedBall (0 : ℂ) 1) =
      riemannianArea g u (closedBall (0 : ℂ) 1) + cylinderArea g H := by
  obtain ⟨Ka, hKa⟩ := attachDiskAnnulus_riemannian_lipschitz g hu hH hglue
  obtain ⟨Kl, hKl⟩ := cylinderLift_riemannian_lipschitz g hH
  let A := attachDiskAnnulus u H
  have hAi : IntegrableOn (riemannianAreaDensity g A) (closedBall (0 : ℂ) 1) := by
    let : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) 1)) :=
      isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℂ) 1).measure_lt_top.ne
    exact integrableOn_riemannianAreaDensity_of_lipschitz g hKa _
  have hLi : IntegrableOn (riemannianAreaDensity g (cylinderLift H)) unitSquare := by
    let : IsFiniteMeasure (volume.restrict unitSquare) :=
      isFiniteMeasure_restrict.mpr isCompact_unitSquare.measure_lt_top.ne
    exact integrableOn_riemannianAreaDensity_of_lipschitz g hKl _
  have hsub (a : ℝ) : annulusPolarMap '' annulusSector a ⊆ closedBall (0 : ℂ) 1 := by
    intro z hz
    simpa only [mem_closedBall, dist_zero_right] using (annulusSector_image_norm hz).2.le
  have hA₀ := hAi.mono_set (hsub 0)
  have hA₁ := hAi.mono_set (hsub (1 / 2))
  have hAin := hAi.mono_set (_root_.Metric.closedBall_subset_closedBall (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have hL₀ := hLi.mono_set (annulusSector_subset_square (a := 0) le_rfl (by norm_num))
  have hL₁ := hLi.mono_set (annulusSector_subset_square (a := 1 / 2) (by norm_num) (by norm_num))
  have hcyl : cylinderArea g H =
      riemannianArea g (cylinderLift H) (annulusSector 0) +
        riemannianArea g (cylinderLift H) (annulusSector (1 / 2)) := by
    calc
      _ = riemannianArea g (cylinderLift H) (annulusSector 0 ∪ annulusSector (1 / 2)) :=
        setIntegral_congr_set unitSquare_ae_eq_sectors
      _ = _ := riemannianArea_union g _ hL₀ hL₁ disjoint_annulusSectors.aedisjoint
        (isOpen_annulusSector (1 / 2)).measurableSet
  calc
    _ = riemannianArea g A (closedBall (0 : ℂ) (1 / 2) ∪
        (annulusPolarMap '' annulusSector 0 ∪ annulusPolarMap '' annulusSector (1 / 2))) :=
      setIntegral_congr_set closedDisk_ae_eq_annulusPieces
    _ = riemannianArea g A (closedBall (0 : ℂ) (1 / 2)) +
        (riemannianArea g A (annulusPolarMap '' annulusSector 0) +
          riemannianArea g A (annulusPolarMap '' annulusSector (1 / 2))) := by
      rw [riemannianArea_union g A hAin (hA₀.union hA₁)
        ((disjoint_union_right.mpr ⟨disjoint_halfDisk_annulusSector 0,
          disjoint_halfDisk_annulusSector (1 / 2)⟩).aedisjoint)
        ((measurableSet_annulusSector_image 0).union (measurableSet_annulusSector_image (1 / 2))),
        riemannianArea_union g A hA₀ hA₁ disjoint_annulusSector_images.aedisjoint
          (measurableSet_annulusSector_image (1 / 2))]
    _ = _ := by
      rw [attachDiskAnnulus_inner_area g hu H,
        attachDiskAnnulus_sector_area g u H hKa (a := 0) le_rfl (by norm_num),
        attachDiskAnnulus_sector_area g u H hKa (a := 1 / 2) (by norm_num) (by norm_num),
        ← hcyl]

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.Measure


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

abbrev Disk := Metric.closedBall (0 : ℂ) 1

def diskCenter : Disk := ⟨0, by simp⟩

def diskBoundary (θ : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) : Disk :=
  ⟨(AddCircle.toCircle θ : ℂ), by
    simpa only [Metric.mem_closedBall, dist_zero_right] using (AddCircle.toCircle θ).norm_coe.le⟩

theorem diskBoundary_coe (t : ℝ) :
    (DifferentialGeometry.Geometry.Measure.diskBoundary (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) : ℂ) =
      (_root_.Circle.exp (2 * Real.pi * t) : ℂ) := by
  simp [DifferentialGeometry.Geometry.Measure.diskBoundary, AddCircle.toCircle_apply_mk]

private theorem norm_toCircle_sub_one_le (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) :
    ‖(AddCircle.toCircle x : ℂ) - 1‖ ≤ (2 * Real.pi) * ‖x‖ := by
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  rw [mul_comm (2 * Real.pi), ← div_le_iff₀ hp]
  apply QuotientAddGroup.le_norm_iff.mpr
  intro t ht
  rw [← ht, AddCircle.toCircle_apply_mk]
  have hb := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * t)
  apply (div_le_iff₀ hp).mpr
  have he : Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := mul_comm _ _
  rw [he] at hb
  have hn : ‖2 * Real.pi * t‖ = ‖t‖ * (2 * Real.pi) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp, Real.norm_eq_abs]
    ring
  simpa only [div_one, _root_.Circle.coe_exp] using hb.trans_eq hn

private theorem diskBoundary_lipschitz :
    LipschitzWith ⟨2 * Real.pi, by positivity⟩ diskBoundary := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have halg : (AddCircle.toCircle x : ℂ) - (AddCircle.toCircle y : ℂ) =
      ((AddCircle.toCircle (x - y) : ℂ) - 1) * (AddCircle.toCircle y : ℂ) := by
    have hadd : AddCircle.toCircle (x - y) * AddCircle.toCircle y = AddCircle.toCircle x := by
      rw [← AddCircle.toCircle_add, sub_add_cancel]
    have hc := congrArg (fun z : _root_.Circle => (z : ℂ)) hadd
    change (AddCircle.toCircle (x - y) : ℂ) * (AddCircle.toCircle y : ℂ) = _ at hc
    rw [sub_mul, hc, one_mul]
  rw [Subtype.dist_eq, dist_eq_norm]
  change ‖(AddCircle.toCircle x : ℂ) - (AddCircle.toCircle y : ℂ)‖ ≤
    (2 * Real.pi) * dist x y
  rw [halg, norm_mul, (AddCircle.toCircle y).norm_coe, mul_one, dist_eq_norm]
  exact norm_toCircle_sub_one_le (x - y)

abbrev Annulus := Icc (0 : ℝ) 1 × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle

private theorem annulusRectangle_convex : Convex ℝ unitSquare :=
  ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.reLm).inter
    ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.imLm)

private theorem annulusRectangle_compact : IsCompact unitSquare := by
  change IsCompact (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1)
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.reProdIm isClosed_Icc)
    (isCompact_Icc.isBounded.reProdIm isCompact_Icc.isBounded)

def diskExtension (u : DifferentialGeometry.Geometry.Measure.Disk → Q) (z : ℂ) : Q := by
  classical
  exact if hz : z ∈ Metric.closedBall (0 : ℂ) 1 then u ⟨z, hz⟩ else u DifferentialGeometry.Geometry.Measure.diskCenter

omit [TopologicalSpace Q] in
@[simp] theorem diskExtension_coe (u : DifferentialGeometry.Geometry.Measure.Disk → Q) (z : DifferentialGeometry.Geometry.Measure.Disk) :
    DifferentialGeometry.Geometry.Measure.diskExtension u (z : ℂ) = u z := by
  simp [DifferentialGeometry.Geometry.Measure.diskExtension, z.property]

structure LipschitzDisk (g : SmoothRiemannianMetric I Q) where
  map : C(DifferentialGeometry.Geometry.Measure.Disk, Q)
  isLipschitz : ∃ L : ℝ≥0, ∀ z w : DifferentialGeometry.Geometry.Measure.Disk,
    riemannianEDistOf g (map z) (map w) ≤ (L : ℝ≥0∞) * edist z w

def LipschitzDisk.changeMetric (g h : SmoothRiemannianMetric I Q)
    {c : ℝ} (hc : 0 < c)
    (hmetric : ∀ q (v : TangentSpace I q), h.inner q v v ≤ c * g.inner q v v)
    (u : LipschitzDisk g) : LipschitzDisk h where
  map := u.map
  isLipschitz :=
    DifferentialGeometry.lipschitz_of_quadratic_le g h hc hmetric (fun z => u.map z)
      u.isLipschitz

abbrev DiskCompetitor (g : SmoothRiemannianMetric I Q) (γ : DifferentialGeometry.Topology.Homotopy.LoopModel.ContinuousFreeLoop Q) :=
  {u : LipschitzDisk g // ∀ θ : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle, u.map (DifferentialGeometry.Geometry.Measure.diskBoundary θ) = γ θ}

def diskBasis (i : Fin 2) : ℂ := if i = 0 then 1 else Complex.I

def parametricJacobian (g : SmoothRiemannianMetric I Q) (u : ℂ → Q)
    (s : Set ℂ) (z : ℂ) : ℝ := by
  classical
  exact if MDifferentiableWithinAt 𝓘(ℝ, ℂ) I u s z then
    Real.sqrt (Matrix.det (fun i j : Fin 2 =>
      g.inner (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u s z (diskBasis i))
        (mfderivWithin 𝓘(ℝ, ℂ) I u s z (diskBasis j))))
  else 0

def diskJacobian (g : SmoothRiemannianMetric I Q) (u : DifferentialGeometry.Geometry.Measure.Disk → Q) (z : ℂ) : ℝ :=
  parametricJacobian g (DifferentialGeometry.Geometry.Measure.diskExtension u) (Metric.closedBall (0 : ℂ) 1) z

theorem diskJacobian_const (g : SmoothRiemannianMetric I Q) (q : Q) (z : ℂ) :
    diskJacobian g (fun _ : Disk => q) z = 0 := by
  have hconst : diskExtension (fun _ : Disk => q) = fun _ : ℂ => q :=
    funext fun w => by
      rw [diskExtension]
      split_ifs <;> rfl
  rw [diskJacobian, hconst, parametricJacobian]
  split_ifs with h
  · have hzj (j : Fin 2) : (mfderivWithin 𝓘(ℝ, ℂ) I (fun _ : ℂ => q)
        (Metric.closedBall (0 : ℂ) 1) z (diskBasis j) : E) = 0 :=
      congrArg (fun L : ℂ →L[ℝ] TangentSpace I q => L (diskBasis j)) mfderivWithin_const
    have hzero : (fun i j : Fin 2 => g.inner q
        (mfderivWithin 𝓘(ℝ, ℂ) I (fun _ : ℂ => q)
          (Metric.closedBall (0 : ℂ) 1) z (diskBasis i))
        (mfderivWithin 𝓘(ℝ, ℂ) I (fun _ : ℂ => q)
          (Metric.closedBall (0 : ℂ) 1) z (diskBasis j))) =
        (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
      funext i j
      rw [hzj i, hzj j]
      simp
    rw [hzero, Matrix.det_zero]
    simp
  · rfl

def diskArea (g : SmoothRiemannianMetric I Q) (u : DifferentialGeometry.Geometry.Measure.Disk → Q) : ℝ :=
  ∫ z in Metric.closedBall (0 : ℂ) 1, diskJacobian g u z

def annulusExtension (u : Annulus → Q) (z : ℂ) : Q := by
  classical
  exact if hz : z.re ∈ Icc (0 : ℝ) 1 then u (⟨z.re, hz⟩, (z.im : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))
  else u (⟨0, by simp⟩, (z.im : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))

omit [TopologicalSpace Q] in
theorem annulusExtension_agrees (u : Annulus → Q) {z : ℂ}
    (hz : z ∈ unitSquare) :
    annulusExtension u z = u (⟨z.re, hz.1⟩, (z.im : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) := by
  simp only [annulusExtension, dite_eq_left hz.1]

def annulusArea (g : SmoothRiemannianMetric I Q) (u : Annulus → Q) : ℝ :=
  ∫ z in unitSquare, parametricJacobian g (annulusExtension u) unitSquare z

structure LipschitzAnnulus (g : SmoothRiemannianMetric I Q) where
  map : C(Annulus, Q)
  isLipschitz : ∃ L : ℝ≥0, ∀ z w : Annulus,
    riemannianEDistOf g (map z) (map w) ≤ (L : ℝ≥0∞) * edist z w

theorem parametricJacobian_congr_on (g : SmoothRiemannianMetric I Q)
    {u v : ℂ → Q} {s : Set ℂ} (h : EqOn u v s) {z : ℂ} (hz : z ∈ s) :
    parametricJacobian g u s z = parametricJacobian g v s z := by
  have hdiff : MDifferentiableWithinAt 𝓘(ℝ, ℂ) I u s z ↔
      MDifferentiableWithinAt 𝓘(ℝ, ℂ) I v s z :=
    ⟨fun hu => hu.congr_of_mem h.symm hz, fun hv => hv.congr_of_mem h hz⟩
  have hd := mfderivWithin_congr_of_mem (I := 𝓘(ℝ, ℂ)) (I' := I) h hz
  unfold parametricJacobian
  split_ifs with hu hv hv
  · rw [hd, h hz]
    have hcast :
        (tangentSpaceCast I (v z) (v z) :
          TangentSpace I (v z) →L[ℝ] TangentSpace I (v z)) =
          ContinuousLinearMap.id ℝ _ := by
      ext w
      rfl
    rw [hcast]
    simp
  · exact (hv (hdiff.mp hu)).elim
  · exact (hu (hdiff.mpr hv)).elim
  · rfl

theorem parametricJacobian_eq_riemannianAreaDensity_of_mem_nhds
    (g : SmoothRiemannianMetric I Q) (U : ℂ → Q) {s : Set ℂ} {z : ℂ} (hs : s ∈ 𝓝 z) :
    parametricJacobian g U s z = Geometry.riemannianAreaDensity g U z := by
  by_cases hd : MDifferentiableAt 𝓘(ℝ, ℂ) I U z
  · rw [parametricJacobian, ite_eq_left hd.mdifferentiableWithinAt,
      mfderivWithin_of_mem_nhds (f := U) hs]
    rw [Geometry.riemannianAreaDensity, Geometry.tangentTwoJacobian]
    refine congrArg Real.sqrt ?_
    have hmat : (fun i j : Fin 2 => (g.inner (U z))
          (mfderiv 𝓘(ℝ, ℂ) I U z (diskBasis i))
          (mfderiv 𝓘(ℝ, ℂ) I U z (diskBasis j)))
        = Matrix.of (fun i j : Fin 2 => (g.inner (U z))
          (mfderiv 𝓘(ℝ, ℂ) I U z (diskBasis i))
          (mfderiv 𝓘(ℝ, ℂ) I U z (diskBasis j))) := rfl
    rw [hmat, Matrix.det_fin_two]
    simp only [Matrix.of_apply]
    have h0 : diskBasis (0 : Fin 2) = (1 : ℂ) := by simp [diskBasis]
    have h1 : diskBasis (1 : Fin 2) = Complex.I := by simp [diskBasis]
    rw [h0, h1]
    rw [g.symm (U z) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ))]
    ring
  · rw [parametricJacobian, ite_eq_right (fun h => hd (h.mdifferentiableAt hs)),
      Geometry.riemannianAreaDensity_eq_zero_of_not_mdifferentiableAt g hd]


private theorem ae_annulusRectangle_interior :
    ∀ᵐ z ∂volume.restrict unitSquare, z ∈ interior unitSquare := by
  have hfront : volume (frontier unitSquare) = 0 :=
    annulusRectangle_convex.addHaar_frontier volume
  have hdiff : volume (unitSquare \ interior unitSquare) = 0 := by
    refine measure_mono_null ?_ hfront
    intro z hz
    rw [frontier, annulusRectangle_compact.isClosed.closure_eq]
    exact hz
  have h : ∀ᵐ z ∂volume, z ∉ unitSquare \ interior unitSquare := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hdiff
  filter_upwards [ae_restrict_mem annulusRectangle_compact.isClosed.measurableSet,
    ae_restrict_of_ae h] with z hz hznot
  exact not_not.mp fun hzi => hznot ⟨hz, hzi⟩


private theorem annulusArea_eq_riemannianArea (g : SmoothRiemannianMetric I Q) (u : Annulus → Q) :
    annulusArea g u = Geometry.riemannianArea g (annulusExtension u) unitSquare := by
  rw [annulusArea, Geometry.riemannianArea]
  refine integral_congr_ae ?_
  filter_upwards [ae_annulusRectangle_interior] with z hz
  exact parametricJacobian_eq_riemannianAreaDensity_of_mem_nhds g (annulusExtension u)
    (Filter.mem_of_superset (isOpen_interior.mem_nhds hz) interior_subset)


private theorem diskArea_eq_riemannianArea (g : SmoothRiemannianMetric I Q) (u : DifferentialGeometry.Geometry.Measure.Disk → Q) :
    diskArea g u =
      Geometry.riemannianArea g (Geometry.diskExtension u) (Metric.closedBall (0 : ℂ) 1) := by
  rw [diskArea, Geometry.riemannianArea]
  refine integral_congr_ae ?_
  filter_upwards [Geometry.ae_disk_interior] with z hz
  have hs : Metric.closedBall (0 : ℂ) 1 ∈ 𝓝 z :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall
  refine (parametricJacobian_congr_on (s := Metric.closedBall (0 : ℂ) 1)
    (v := Geometry.diskExtension u) g ?_
    (Metric.ball_subset_closedBall hz)).trans ?_
  · intro w hw
    simp only [DifferentialGeometry.Geometry.Measure.diskExtension, dite_eq_left hw, Geometry.diskExtension, Function.comp_apply]
    rw [Geometry.diskRetraction_coe ⟨w, hw⟩]
  · exact parametricJacobian_eq_riemannianAreaDensity_of_mem_nhds g (Geometry.diskExtension u) hs

private theorem pullbackMetricCross_pathELength_integral
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E]
    {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    {x y : M} (γ : Path x y) (hγ : CMDiff 1 γ) :
    (∫⁻ t, ENNReal.ofReal (Real.sqrt
      ((DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ).inner (γ t)
        (mfderiv% γ t 1) (mfderiv% γ t 1)))) =
    (∫⁻ t, ENNReal.ofReal (Real.sqrt
      (g.inner ((γ.map Φ.continuous) t)
        (mfderiv% (γ.map Φ.continuous) t 1)
        (mfderiv% (γ.map Φ.continuous) t 1)))) := by
  apply MeasureTheory.lintegral_congr_ae
  filter_upwards [] with t
  have hder := mfderiv_comp_apply t
    ((Φ.contMDiff.of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contMDiffAt.mdifferentiableAt
      (by norm_num))
    (hγ.contMDiffAt.mdifferentiableAt (by norm_num)) 1
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
  have hmap : (γ.map Φ.continuous : unitInterval → N) = Φ ∘ γ := by
    rw [Path.map_coe]
  rw [hmap, hder]
  simp only [Function.comp_apply]

private theorem pullbackMetricCross_riemannianEDistOf
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E]
    {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N) (x y : M) :
    riemannianEDistOf (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ) x y =
      riemannianEDistOf (I := J) g (Φ x) (Φ y) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [edistOf_iInf (I := I), edistOf_iInf (I := J)]
  apply le_antisymm
  · refine le_iInf fun γ' => le_iInf fun hγ' => ?_
    let γ : Path x y :=
      { toContinuousMap := (γ'.map Φ.symm.continuous).toContinuousMap
        source' := by simp
        target' := by simp }
    have hγ : CMDiff 1 γ := by
      change CMDiff 1 (γ'.map Φ.symm.continuous)
      simpa only [Path.map_coe, Function.comp_def] using
        ((Φ.symm.contMDiff.of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp hγ')
    have hp : (γ.map Φ.continuous : unitInterval → N) = (γ' : unitInterval → N) := by
      funext t
      change Φ ((γ'.map Φ.symm.continuous : unitInterval → M) t) = γ' t
      simp only [Path.map_coe, Function.comp_apply]
      exact Φ.apply_symm_apply (γ' t)
    calc
      _ ≤ (∫⁻ t, ENNReal.ofReal (Real.sqrt
          ((DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ).inner (γ t)
            (mfderiv% γ t 1) (mfderiv% γ t 1)))) :=
        iInf_le_of_le γ (iInf_le_of_le hγ le_rfl)
      _ = (∫⁻ t, ENNReal.ofReal (Real.sqrt
          (g.inner ((γ.map Φ.continuous) t)
            (mfderiv% (γ.map Φ.continuous) t 1)
            (mfderiv% (γ.map Φ.continuous) t 1)))) :=
        pullbackMetricCross_pathELength_integral g Φ γ hγ
      _ = _ := by rw [hp]
  · refine le_iInf fun γ => le_iInf fun hγ => ?_
    let γ' : Path (Φ x) (Φ y) := γ.map Φ.continuous
    have hγ' : CMDiff 1 γ' := by
      change CMDiff 1 (γ.map Φ.continuous)
      simpa only [Path.map_coe, Function.comp_def] using
        ((Φ.contMDiff.of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp hγ)
    calc
      _ ≤ (∫⁻ t, ENNReal.ofReal (Real.sqrt
          (g.inner (γ' t) (mfderiv% γ' t 1) (mfderiv% γ' t 1)))) :=
        iInf_le_of_le γ' (iInf_le_of_le hγ' le_rfl)
      _ = _ := (pullbackMetricCross_pathELength_integral g Φ γ hγ).symm

private theorem riemannianAreaDensity_pullbackMetricCross_standardModel
    [FiniteDimensional ℝ E]
    {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A] [T2Space A]
    (g : SmoothRiemannianMetric I Q) (Ψ : A ≃ₘ⟮𝓘(ℝ, E), I⟯ Q) (U : ℂ → A) (z : ℂ) :
    Geometry.riemannianAreaDensity (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Ψ) U z =
      Geometry.riemannianAreaDensity g (fun w => Ψ (U w)) z := by
  by_cases hU : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z
  · have hd : mfderiv 𝓘(ℝ, ℂ) I (fun w => Ψ (U w)) z =
        (mfderiv 𝓘(ℝ, E) I (Ψ : A → Q) (U z)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z) :=
      mfderiv_comp z (Ψ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) hU
    have hv (c : ℂ) : (mfderiv 𝓘(ℝ, E) I (Ψ : A → Q) (U z))
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z) c) =
        (mfderiv 𝓘(ℝ, ℂ) I (fun w => Ψ (U w)) z) c := by
      rw [hd]
      rfl
    simp only [Geometry.riemannianAreaDensity, Geometry.tangentTwoJacobian,
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, hv]
  · have hU' : ¬ MDifferentiableAt 𝓘(ℝ, ℂ) I (fun w => Ψ (U w)) z := by
      intro h
      refine hU ?_
      have hcomp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w => Ψ.symm (Ψ (U w))) z :=
        (Ψ.symm.contMDiff.contMDiffAt.mdifferentiableAt (by simp)).comp z h
      have heq : (fun w => Ψ.symm (Ψ (U w))) = U :=
        funext fun w => Ψ.symm_apply_apply (U w)
      rwa [heq] at hcomp
    rw [Geometry.riemannianAreaDensity_eq_zero_of_not_mdifferentiableAt _ hU,
      Geometry.riemannianAreaDensity_eq_zero_of_not_mdifferentiableAt _ hU']

theorem _root_.DifferentialGeometry.Geometry.exists_diskCompetitor_diskArea_eq_add_of_lipschitzAnnulus
    [FiniteDimensional ℝ E] [I.Boundaryless] [T3Space Q] [T2Space Q] [SigmaCompactSpace Q]
    (g : SmoothRiemannianMetric I Q) (γ₀ γ₁ : DifferentialGeometry.Topology.Homotopy.LoopModel.ContinuousFreeLoop Q)
    (u : DiskCompetitor g γ₀) (A : LipschitzAnnulus g)
    (htrace₀ : ∀ θ, A.map (⟨0, by simp⟩, θ) = γ₀ θ)
    (htrace₁ : ∀ θ, A.map (⟨1, by simp⟩, θ) = γ₁ θ) :
    ∃ v : DiskCompetitor g γ₁,
      diskArea g v.1.map = diskArea g u.1.map + annulusArea g A.map := by
  classical
  obtain ⟨Lu, hLu⟩ := u.1.isLipschitz
  obtain ⟨La, hLa⟩ := A.isLipschitz
  let c : DifferentialGeometry.Topology.Manifold.ModelChange.StandardModelCopy I Q E :=
    DifferentialGeometry.Topology.Manifold.ModelChange.standardModelCopy (I := I) (M := Q)
      (e := ContinuousLinearEquiv.refl ℝ E)
  let _ : TopologicalSpace c.Q := c.topos
  let _ : ChartedSpace E c.Q := c.charted
  let _ : IsManifold 𝓘(ℝ, E) ∞ c.Q := c.mfld
  let _ : T2Space c.Q := c.t2
  have _ : T3Space c.Q := c.equiv.toHomeomorph.t3Space
  let Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ c.Q := c.equiv
  let g' : SmoothRiemannianMetric 𝓘(ℝ, E) c.Q :=
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ.symm
  let proj : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle → Annulus :=
    fun p => (projIcc 0 1 zero_le_one p.1, p.2)
  let U : ℂ → c.Q := fun z => Φ (Geometry.diskExtension u.1.map z)
  let H' : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle → c.Q := fun p => Φ (A.map (proj p))
  have hproj : LipschitzWith 1 proj := by
    have h := ((LipschitzWith.projIcc (zero_le_one : (0 : ℝ) ≤ 1)).comp
      (LipschitzWith.prod_fst (α := ℝ) (β := DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))).prodMk
        (LipschitzWith.prod_snd (α := ℝ) (β := DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))
    simpa only [proj, one_mul, max_self, Function.comp_apply] using h
  have hproj_edist (p q : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) :
      edist (proj p) (proj q) ≤ edist p q := by
    exact (hproj p q).trans_eq (one_mul _)
  have hH' : ∀ p q : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle,
      riemannianEDistOf g' (H' p) (H' q) ≤ (La : ℝ≥0∞) * edist p q := by
    intro p q
    rw [pullbackMetricCross_riemannianEDistOf g Φ.symm (H' p) (H' q)]
    simp only [H', Φ.symm_apply_apply]
    calc riemannianEDistOf g (A.map (proj p)) (A.map (proj q))
        ≤ (La : ℝ≥0∞) * edist (proj p) (proj q) := hLa (proj p) (proj q)
      _ ≤ (La : ℝ≥0∞) * edist p q := mul_le_mul' le_rfl (hproj_edist p q)
  have hU' : ∀ z w : ℂ, riemannianEDistOf g' (U z) (U w) ≤ (Lu : ℝ≥0∞) * edist z w := by
    intro z w
    rw [pullbackMetricCross_riemannianEDistOf g Φ.symm (U z) (U w)]
    simp only [U, Φ.symm_apply_apply, Geometry.diskExtension, Function.comp_apply]
    calc riemannianEDistOf g (u.1.map (Geometry.diskRetraction z))
          (u.1.map (Geometry.diskRetraction w))
        ≤ (Lu : ℝ≥0∞) * edist (Geometry.diskRetraction z) (Geometry.diskRetraction w) :=
          hLu (Geometry.diskRetraction z) (Geometry.diskRetraction w)
      _ ≤ (Lu : ℝ≥0∞) * edist z w :=
          mul_le_mul' le_rfl ((Geometry.diskRetraction_lipschitz z w).trans_eq (one_mul _))
  have hglue : ∀ θ : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle,
      U (AddCircle.toCircle θ : ℂ) = H' (0, θ) := by
    intro θ
    let b : Disk := ⟨(AddCircle.toCircle θ : ℂ), by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        (AddCircle.toCircle θ).norm_coe.le⟩
    have hb : b = DifferentialGeometry.Geometry.Measure.diskBoundary θ := Subtype.ext rfl
    have hdr : Geometry.diskRetraction (AddCircle.toCircle θ : ℂ) = DifferentialGeometry.Geometry.Measure.diskBoundary θ := by
      rw [← hb]
      exact Geometry.diskRetraction_coe b
    have hp : proj (0, θ) = ((⟨0, by simp⟩ : Icc (0 : ℝ) 1), θ) := by
      have hp0 : projIcc 0 1 zero_le_one (0 : ℝ) = (⟨0, by simp⟩ : Icc (0 : ℝ) 1) :=
        (projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)).trans (Subtype.ext rfl)
      simp only [proj, hp0]
    have hlef : U (AddCircle.toCircle θ : ℂ) = Φ (γ₀ θ) := by
      simp only [U, Geometry.diskExtension, Function.comp_apply, hdr, u.2 θ]
    have hrig : H' (0, θ) = Φ (γ₀ θ) := by
      simp only [H', hp, htrace₀ θ]
    rw [hlef, hrig]
  obtain ⟨Ka, hKa⟩ := Geometry.attachDiskAnnulus_riemannian_lipschitz g' hU' hH' hglue
  have harea := Geometry.attachDiskAnnulus_area g' hU' hH' hglue
  have hcont : Continuous (DifferentialGeometry.Topology.attachDiskAnnulus U H') :=
    Geometry.continuous_of_riemannian_lipschitz g' hKa
  let vmap : C(DifferentialGeometry.Geometry.Measure.Disk, Q) :=
    ⟨fun z => Φ.symm (DifferentialGeometry.Topology.attachDiskAnnulus U H' (z : ℂ)),
      (Φ.symm.continuous.comp hcont).comp continuous_subtype_val⟩
  have hvlip : ∃ L : ℝ≥0, ∀ z w : DifferentialGeometry.Geometry.Measure.Disk,
      riemannianEDistOf g (vmap z) (vmap w) ≤ (L : ℝ≥0∞) * edist z w := by
    refine ⟨Ka, fun z w => ?_⟩
    simp only [vmap, ContinuousMap.coe_mk]
    rw [← pullbackMetricCross_riemannianEDistOf g Φ.symm
      (DifferentialGeometry.Topology.attachDiskAnnulus U H' (z : ℂ))
      (DifferentialGeometry.Topology.attachDiskAnnulus U H' (w : ℂ))]
    exact hKa (z : ℂ) (w : ℂ)
  have hvtrace : ∀ θ : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle, vmap (DifferentialGeometry.Geometry.Measure.diskBoundary θ) = γ₁ θ := by
    intro θ
    have hb : DifferentialGeometry.Topology.attachDiskAnnulus U H' (DifferentialGeometry.Geometry.Measure.diskBoundary θ : ℂ) =
        H' (1, θ) :=
      DifferentialGeometry.Topology.attachDiskAnnulus_boundary U H' θ
    have hp1 : proj (1, θ) = ((⟨1, by simp⟩ : Icc (0 : ℝ) 1), θ) := by
      have hp : projIcc 0 1 zero_le_one (1 : ℝ) = (⟨1, by simp⟩ : Icc (0 : ℝ) 1) :=
        (projIcc_of_mem zero_le_one (right_mem_Icc.mpr zero_le_one)).trans (Subtype.ext rfl)
      simp only [proj, hp]
    have h1 : H' (1, θ) = Φ (γ₁ θ) := by
      simp only [H', hp1, htrace₁ θ]
    simp only [vmap, ContinuousMap.coe_mk, hb, h1, Φ.symm_apply_apply]
  have hdisk : diskArea g u.1.map =
      Geometry.riemannianArea g' U (Metric.closedBall (0 : ℂ) 1) := by
    rw [diskArea_eq_riemannianArea g u.1.map, Geometry.riemannianArea, Geometry.riemannianArea]
    refine integral_congr_ae ?_
    filter_upwards with z
    rw [riemannianAreaDensity_pullbackMetricCross_standardModel g Φ.symm U z]
    exact (Geometry.riemannianAreaDensity_congr g (Filter.Eventually.of_forall fun w => by
      simp only [U, Φ.symm_apply_apply])).symm
  have hann : Geometry.cylinderArea g' H' = annulusArea g A.map := by
    rw [Geometry.cylinderArea, Geometry.riemannianArea,
      annulusArea_eq_riemannianArea g A.map, Geometry.riemannianArea]
    refine integral_congr_ae ?_
    filter_upwards [ae_annulusRectangle_interior] with z hz
    rw [riemannianAreaDensity_pullbackMetricCross_standardModel g Φ.symm (Geometry.cylinderLift H') z]
    refine (Geometry.riemannianAreaDensity_congr g ?_).symm
    filter_upwards [isOpen_interior.mem_nhds hz] with w hw
    have hwmem : w ∈ unitSquare := interior_subset hw
    have hp : proj (w.re, (w.im : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) =
        ((⟨w.re, hwmem.1⟩ : Icc (0 : ℝ) 1), (w.im : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) := by
      simp only [proj, projIcc_of_mem zero_le_one hwmem.1]
    simp only [Geometry.cylinderLift, H', hp, Φ.symm_apply_apply]
    exact annulusExtension_agrees A.map hwmem
  have hglued : Geometry.riemannianArea g (Geometry.diskExtension vmap) (Metric.closedBall (0 : ℂ) 1) =
      Geometry.riemannianArea g' (DifferentialGeometry.Topology.attachDiskAnnulus U H')
        (Metric.closedBall (0 : ℂ) 1) := by
    rw [Geometry.riemannianArea, Geometry.riemannianArea]
    refine integral_congr_ae ?_
    filter_upwards [Geometry.ae_disk_interior] with z hz
    rw [riemannianAreaDensity_pullbackMetricCross_standardModel g Φ.symm
      (DifferentialGeometry.Topology.attachDiskAnnulus U H') z]
    refine (Geometry.riemannianAreaDensity_congr g ?_).symm
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    have hdr : (Geometry.diskRetraction w : ℂ) = w :=
      congrArg Subtype.val (Geometry.diskRetraction_coe ⟨w, Metric.ball_subset_closedBall hw⟩)
    simp only [vmap, ContinuousMap.coe_mk, Geometry.diskExtension, Function.comp_apply, hdr]
  refine ⟨⟨{ map := vmap, isLipschitz := hvlip }, hvtrace⟩, ?_⟩
  calc diskArea g vmap
      = Geometry.riemannianArea g (Geometry.diskExtension vmap) (Metric.closedBall (0 : ℂ) 1) :=
        diskArea_eq_riemannianArea g vmap
    _ = Geometry.riemannianArea g' (DifferentialGeometry.Topology.attachDiskAnnulus U H')
          (Metric.closedBall (0 : ℂ) 1) := hglued
    _ = Geometry.riemannianArea g' U (Metric.closedBall (0 : ℂ) 1) + Geometry.cylinderArea g' H' :=
        harea
    _ = diskArea g u.1.map + annulusArea g A.map := by rw [← hdisk, hann]


end DifferentialGeometry.Geometry.Measure

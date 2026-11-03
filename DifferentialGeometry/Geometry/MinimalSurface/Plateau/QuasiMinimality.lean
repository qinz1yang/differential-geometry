module

public import DifferentialGeometry.Geometry.Metric.Comparison.LocalDistanceComparison
public import DifferentialGeometry.Geometry.Measure.Area.OpenTarget
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.Lipschitz
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyExistenceReduction
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.OpenTargetDifferential

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Bundle Manifold TopologicalSpace
open DifferentialGeometry.Topology
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem riemannianAreaDensity_le_of_inner_le [T2Space M] (W : Opens M)
    (Ghat : SmoothRiemannianMetric 𝓘(ℝ, E) W) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {c : ℝ} (hc : 0 < c)
    (hle : ∀ (x : W) (v : TangentSpace 𝓘(ℝ, E) x), g.inner x v v ≤ c * Ghat.inner x v v)
    (w : ℂ → W) (z : ℂ) :
    riemannianAreaDensity g (Subtype.val ∘ w) z ≤ c * riemannianAreaDensity Ghat w z := by
  rw [← riemannianAreaDensity_restrictOpen g W w z]
  unfold riemannianAreaDensity
  rw [← tangentTwoJacobian_scaleMetric c hc Ghat]
  apply tangentTwoJacobian_mono
  intro v
  rw [scaleMetric_inner, SmoothRiemannianMetric.restrictOpen_inner]
  exact hle _ v

theorem local_quasi_minimality_of_metric_comparable [T3Space M]
    {G g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (W : Opens M)
    (Ghat : SmoothRiemannianMetric 𝓘(ℝ, E) W) {O : Set M}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hupper : ∀ (x : W) (v : TangentSpace 𝓘(ℝ, E) x), g.inner x v v ≤ a * Ghat.inner x v v)
    (hlower : ∀ x ∈ O, ∀ v : TangentSpace 𝓘(ℝ, E) x, G.inner x v v ≤ b * g.inner x v v)
    (hagree : ∀ x : W, (x : M) ∈ O → Ghat.inner x = G.inner x)
    {Γ : freeLoop M} {u : C(closedDisk, M)} (hu : IsMorreyDisk g Γ u) (huO : range u ⊆ O)
    (u' : C(closedDisk, W)) (hu' : ∀ z, (u' z : M) = u z)
    (w : C(closedDisk, W))
    (hwΓ : DiskWeakJordanTrace Γ ((ContinuousMap.mk Subtype.val continuous_subtype_val).comp w))
    {L : ℝ≥0} (hwL : ∀ z z', riemannianEDistOf Ghat (w z) (w z') ≤ (L : ℝ≥0∞) * edist z z')
    {R : Set ℂ} (hR : IsClosed R) (hout : ∀ z : closedDisk, (z : ℂ) ∉ R → w z = u' z) :
    (∫ z in closedBall (0 : ℂ) 1 ∩ R, diskMapEnergyDensity Ghat (diskExtension u') z) ≤
      a * b * ∫ z in closedBall (0 : ℂ) 1 ∩ R, diskMapEnergyDensity Ghat (diskExtension w) z := by
  set D : Set ℂ := closedBall (0 : ℂ) 1 with hDdef
  let ιC : C(W, M) := ContinuousMap.mk Subtype.val continuous_subtype_val
  set v : C(closedDisk, M) := ιC.comp w with hvdef
  let C : ℝ≥0 := ⟨Real.sqrt a * (L : ℝ), mul_nonneg (Real.sqrt_nonneg a) L.coe_nonneg⟩
  have hC : (C : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt a) * (L : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal (p := L)]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg a)]
    rw [← ENNReal.ofReal_coe_nnreal (p := C)]
    rfl
  have hvL : ∀ z z', riemannianEDistOf g (v z) (v z') ≤ (C : ℝ≥0∞) * edist z z' := by
    intro z z'
    have hmap := riemannianEDistOf_map_le_sqrt_mul_of_inner_le
      (g := g) (h := Ghat) (f := (Subtype.val : W → M))
      (contMDiff_subtype_val (I := 𝓘(ℝ, E)) (U := W)) (c := a) ha
      (fun x y => by
        rw [DifferentialGeometry.mfderiv_subtype_val_apply (I := 𝓘(ℝ, E)) W x y]
        exact hupper x y) (w z) (w z')
    calc riemannianEDistOf g (v z) (v z')
        = riemannianEDistOf g ((w z : W) : M) ((w z' : W) : M) := rfl
      _ ≤ ENNReal.ofReal (Real.sqrt a) * riemannianEDistOf Ghat (w z) (w z') := hmap
      _ ≤ ENNReal.ofReal (Real.sqrt a) * ((L : ℝ≥0∞) * edist z z') := by
          gcongr
          exact hwL z z'
      _ = (C : ℝ≥0∞) * edist z z' := by rw [hC, mul_assoc]
  have hA := hu.minimizesLipschitz v hwΓ ⟨C, hvL⟩
  have hR' : MeasurableSet (D ∩ R) := measurableSet_closedBall.inter hR.measurableSet
  have hiu : IntegrableOn (riemannianAreaDensity g (diskExtension u)) D := hu.integrableArea
  have hiv : IntegrableOn (riemannianAreaDensity g (diskExtension v)) D :=
    integrable_riemannianDiskAreaDensity g hvL
  have hdv : diskExtension v = Subtype.val ∘ diskExtension w := rfl
  have houtEq : (∫ z in D \ (D ∩ R), riemannianAreaDensity g (diskExtension v) z) =
      ∫ z in D \ (D ∩ R), riemannianAreaDensity g (diskExtension u) z := by
    have hzin : ∀ᵐ z ∂volume.restrict (D \ (D ∩ R)), z ∈ ball (0 : ℂ) 1 :=
      ae_restrict_of_ae_restrict_of_subset sdiff_subset ae_disk_interior
    apply integral_congr_ae
    filter_upwards [hzin, ae_restrict_mem (measurableSet_closedBall.diff hR')] with z hz hzd
    apply riemannianAreaDensity_congr g
    have hzR : z ∉ R := fun h => hzd.2 ⟨hzd.1, h⟩
    filter_upwards [(isOpen_ball.inter hR.isOpen_compl).mem_nhds ⟨hz, hzR⟩] with y hy
    let q : closedDisk := ⟨y, ball_subset_closedBall hy.1⟩
    rw [diskExtension_coe v q, diskExtension_coe u q, hvdef]
    change ((w q : W) : M) = u q
    rw [hout q hy.2, hu' q]
  have hsu := setIntegral_sdiff hR' hiu inter_subset_left
  have hsv := setIntegral_sdiff hR' hiv inter_subset_left
  have hAu : riemannianDiskArea g u = ∫ z in D, riemannianAreaDensity g (diskExtension u) z :=
    rfl
  have hAv : riemannianDiskArea g v = ∫ z in D, riemannianAreaDensity g (diskExtension v) z :=
    rfl
  have harea : (∫ z in D ∩ R, riemannianAreaDensity g (diskExtension u) z) ≤
      ∫ z in D ∩ R, riemannianAreaDensity g (diskExtension v) z := by
    rw [houtEq] at hsv
    linarith
  have hpu : ∀ᵐ z ∂volume.restrict (D ∩ R),
      diskMapEnergyDensity Ghat (diskExtension u') z ≤
        b * riemannianAreaDensity g (diskExtension u) z := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left ae_disk_interior]
      with z hz
    have hzO : ((diskExtension u' z : W) : M) ∈ O := by
      let q : closedDisk := ⟨z, ball_subset_closedBall hz⟩
      have hq : diskExtension u' z = u' q := diskExtension_coe u' q
      rw [hq, hu' q]
      exact huO ⟨q, rfl⟩
    have he1 : diskMapEnergyDensity Ghat (diskExtension u') z =
        diskMapEnergyDensity G (diskExtension u) z := by
      rw [show diskExtension u = Subtype.val ∘ diskExtension u' from
        funext fun y => (hu' _).symm, ← diskMapEnergyDensity_restrictOpen G W]
      unfold diskMapEnergyDensity
      rw [hagree _ hzO]
      rfl
    have hzO' : diskExtension u z ∈ O := by
      let q : closedDisk := ⟨z, ball_subset_closedBall hz⟩
      have hq : diskExtension u z = u q := diskExtension_coe u q
      rw [hq]
      exact huO ⟨q, rfl⟩
    have he2 : diskMapEnergyDensity G (diskExtension u) z ≤
        b * diskMapEnergyDensity g (diskExtension u) z := by
      unfold diskMapEnergyDensity
      have h1 := hlower _ hzO' (diskMapPartial (diskExtension u) z 1)
      have h2 := hlower _ hzO' (diskMapPartial (diskExtension u) z Complex.I)
      nlinarith
    have he3 : diskMapEnergyDensity g (diskExtension u) z =
        riemannianAreaDensity g (diskExtension u) z := by
      have hc := hu.conformal z hz
      have hA' : riemannianAreaDensity g (diskExtension u) z =
          tangentTwoJacobian g (diskMapPartial (diskExtension u) z 1)
            (diskMapPartial (diskExtension u) z Complex.I) := rfl
      rw [hA', tangentTwoJacobian_of_conformal g hc.1 hc.2]
      unfold diskMapEnergyDensity
      rw [← hc.2]
      ring
    rw [he1, ← he3]
    exact he2
  have hpw : ∀ z, riemannianAreaDensity g (diskExtension v) z ≤
      a * diskMapEnergyDensity Ghat (diskExtension w) z := by
    intro z
    rw [hdv]
    exact (riemannianAreaDensity_le_of_inner_le W Ghat g ha hupper _ z).trans
      (mul_le_mul_of_nonneg_left (riemannianAreaDensity_le_diskMapEnergyDensity Ghat _ z) ha.le)
  have hiw : IntegrableOn (diskMapEnergyDensity Ghat (diskExtension w)) D :=
    integrable_diskMapEnergyDensity Ghat hwL
  have h1 : (∫ z in D ∩ R, diskMapEnergyDensity Ghat (diskExtension u') z) ≤
      ∫ z in D ∩ R, b * riemannianAreaDensity g (diskExtension u) z :=
    integral_mono_of_nonneg (Eventually.of_forall fun z =>
      div_nonneg (add_nonneg (metric_inner_self_nonneg _ _ _)
        (metric_inner_self_nonneg _ _ _)) (by norm_num))
      ((hiu.mono_set inter_subset_left).const_mul b) hpu
  have h3 : (∫ z in D ∩ R, riemannianAreaDensity g (diskExtension v) z) ≤
      ∫ z in D ∩ R, a * diskMapEnergyDensity Ghat (diskExtension w) z :=
    integral_mono_of_nonneg (Eventually.of_forall fun z => riemannianAreaDensity_nonneg _ _ _)
      ((hiw.mono_set inter_subset_left).const_mul a) (Eventually.of_forall hpw)
  rw [integral_const_mul] at h1 h3
  nlinarith

end DifferentialGeometry.Geometry

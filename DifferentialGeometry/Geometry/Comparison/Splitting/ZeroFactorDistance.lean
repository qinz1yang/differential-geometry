module

public import DifferentialGeometry.Geometry.Metric.Splitting.SplittingFactor
public import DifferentialGeometry.Geometry.Exponential.FiniteMetric.HopfRinow
public import Mathlib.Topology.MetricSpace.IsometricSMul

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Set Filter Manifold WithLp MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Comparison.Splitting

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E H M F Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MetricSpace Y] [NeZero (Module.finrank ℝ E)] {r : ℕ∞}

local notation "P" => Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ
local notation "IZ" => 𝓘(ℝ, P)

private theorem zero_inducedMetric_enorm_val
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) :
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace g hr hnorm e
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one g hr hnorm e
    letI : RiemannianBundle (TangentSpace IZ : {x : M // (e x).fst = 0} → Type _) :=
      ⟨(DifferentialGeometry.Geometry.Metric.Splitting.inducedMetric g hr hnorm e).toRiemannianMetric⟩
    ∀ (z : {x : M // (e x).fst = 0}) (v : TangentSpace IZ z),
      ‖mfderiv IZ I (Subtype.val : {x : M // (e x).fst = 0} → M) z v‖ₑ = ‖v‖ₑ := by
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace g hr hnorm e
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one g hr hnorm e
  let : RiemannianBundle (TangentSpace IZ : {x : M // (e x).fst = 0} → Type _) :=
    ⟨(DifferentialGeometry.Geometry.Metric.Splitting.inducedMetric g hr hnorm e).toRiemannianMetric⟩
  intro z v
  rw [hnorm, ← DifferentialGeometry.Geometry.Metric.Splitting.inducedMetric_inner g hr hnorm e z v v]
  change ENNReal.ofReal (Real.sqrt (inner ℝ v v)) = ‖v‖ₑ
  rw [← norm_eq_sqrt_real_inner, ← ofReal_norm]

private theorem zero_ambient_edist_le_induced_riemannianEDist
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) :
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace g hr hnorm e
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one g hr hnorm e
    letI : RiemannianBundle (TangentSpace IZ : {x : M // (e x).fst = 0} → Type _) :=
      ⟨(DifferentialGeometry.Geometry.Metric.Splitting.inducedMetric g hr hnorm e).toRiemannianMetric⟩
    ∀ z w : {x : M // (e x).fst = 0}, edist z w ≤ riemannianEDist IZ z w := by
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace g hr hnorm e
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one g hr hnorm e
  let : RiemannianBundle (TangentSpace IZ : {x : M // (e x).fst = 0} → Type _) :=
    ⟨(DifferentialGeometry.Geometry.Metric.Splitting.inducedMetric g hr hnorm e).toRiemannianMetric⟩
  intro z w
  rw [riemannianEDist_def]
  refine le_iInf fun γ => le_iInf fun hγ => ?_
  have hi : ContMDiff IZ I 1 (Subtype.val : {x : M // (e x).fst = 0} → M) :=
    (DifferentialGeometry.Geometry.Metric.Splitting.contMDiff_splittingFactor_val g hr hnorm e).of_le (by
      simpa only [← WithTop.coe_ofNat, ← WithTop.coe_one, ← WithTop.coe_add,
        WithTop.coe_le_coe] using
        (show (1 : ℕ∞) ≤ r + 2 from le_add_of_le_right (by norm_num)))
  let η : Path z.val w.val :=
    ⟨⟨fun t => (γ t).val, continuous_subtype_val.comp γ.continuous⟩,
      congrArg Subtype.val γ.source, congrArg Subtype.val γ.target⟩
  have hη : ContMDiff (𝓡∂ 1) I 1 η := hi.comp hγ
  have hd : edist z.val w.val ≤ ∫⁻ t, ‖mfderiv (𝓡∂ 1) I η t 1‖ₑ := by
    rw [IsRiemannianManifold.out (I := I), riemannianEDist_def]
    exact (iInf_le _ η).trans (iInf_le _ hη)
  change edist z.val w.val ≤ _
  refine hd.trans_eq (lintegral_congr fun t => ?_)
  have hc := mfderiv_comp t ((hi (γ t)).mdifferentiableAt one_ne_zero)
    ((hγ t).mdifferentiableAt one_ne_zero)
  change mfderiv (𝓡∂ 1) I (Subtype.val ∘ γ) t = _ at hc
  change ‖mfderiv (𝓡∂ 1) I (Subtype.val ∘ γ) t 1‖ₑ = _
  rw [hc, ContinuousLinearMap.comp_apply]
  exact zero_inducedMetric_enorm_val g hr hnorm e (γ t) _

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
private theorem zero_exists_unit_segment_in_splittingFactor
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) (z w : {x : M // (e x).fst = 0}) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I (r : ℕ∞ω) γ ∧
      γ 0 = z.val ∧ γ (dist z w) = w.val ∧
      (∀ s ∈ Icc 0 (dist z w), (e (γ s)).fst = 0) ∧
      ∀ s, ‖mfderiv 𝓘(ℝ, ℝ) I γ s 1‖ₑ = 1 := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  obtain ⟨u, hu, hseg, hend⟩ := g.exists_unit_segment_expMap hr hnorm z.val w.val
  let γ : ℝ → M := fun s => g.expMap (⟨z.val, s • u⟩ : TangentBundle I M)
  have hD := g.geodesicFlowDomain_eq_univ hr hnorm
  have hmem : ∀ (p : TangentBundle I M) (s : ℝ), (p, s) ∈ g.geodesicFlowDomain :=
    fun p s => by rw [hD]; exact mem_univ _
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I (r : ℕ∞ω) γ := by
    have hl : ContDiff ℝ (r : ℕ∞ω) (fun s : ℝ => s • u) := contDiff_id.smul_const u
    have h := (g.contMDiffOn_expMap_fiber hr1 z.val).comp
      hl.contMDiff.contMDiffOn (s := univ) (fun s _hs => ?_)
    · exact contMDiffOn_univ.mp h
    · exact hmem _ 1
  have hzero : γ 0 = z.val := by
    change g.expMap (⟨z.val, (0 : ℝ) • u⟩ : TangentBundle I M) = z.val
    rw [zero_smul]
    exact g.expMap_zero hr1 z.val
  have hez : e z.val = toLp 2 (0, (e z.val).snd) := by
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext z.property rfl
  have hew : e w.val = toLp 2 (0, (e w.val).snd) := by
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext w.property rfl
  refine ⟨γ, hγ, hzero, hend, ?_, ?_⟩
  · intro s hs
    have hleft : dist z.val (γ s) = s := by
      have h := hseg 0 ⟨le_rfl, dist_nonneg⟩ s hs
      change dist (γ 0) (γ s) = _ at h
      simpa only [hzero, zero_sub, abs_neg, abs_of_nonneg hs.1] using h
    have hright : dist (γ s) w.val = dist z w - s := by
      have h := hseg s hs (dist z.val w.val) ⟨dist_nonneg, le_rfl⟩
      rw [hend, abs_sub_comm] at h
      have hh : s ≤ dist z.val w.val := hs.2
      rw [abs_of_nonneg (sub_nonneg.mpr hh)] at h
      exact h
    apply WithLp.fst_eq_of_dist_add_eq 0 (e z.val).snd (e w.val).snd
    calc
      dist (toLp 2 (0, (e z.val).snd)) (e (γ s)) +
          dist (e (γ s)) (toLp 2 (0, (e w.val).snd)) = dist z w := by
        rw [← hez, ← hew, e.dist_eq, e.dist_eq, hleft, hright]
        ring
      _ = dist (e z.val).snd (e w.val).snd := by
        have h := (WithLp.isometry_prodMk_left (0 : F)).dist_eq (e z.val).snd (e w.val).snd
        rw [← hez, ← hew, e.dist_eq] at h
        exact h
  · intro s
    have heq : γ = fun s => (g.geodesicFlow (⟨z.val, u⟩ : TangentBundle I M) s).proj :=
      funext fun s => g.expMap_smul_eq_proj_geodesicFlow hr1 z.val u s (hmem _ s)
    have hd : mfderiv 𝓘(ℝ, ℝ) I γ s 1 =
        (g.geodesicFlow (⟨z.val, u⟩ : TangentBundle I M) s).snd := by
      rw [heq, (g.hasMFDerivAt_geodesicFlow_proj hr1 (hmem _ s)).mfderiv]
      change @Eq E ((1 : ℝ) •
        ((g.geodesicFlow (⟨z.val, u⟩ : TangentBundle I M) s).snd : E)) _
      exact one_smul ℝ _
    rw [hnorm, hd]
    have hinner := g.inner_geodesicFlow_eq hr1 (⟨z.val, u⟩ : TangentBundle I M) s (hmem _ s)
    have hpoint := congrFun heq s
    change γ s = _ at hpoint
    rw [hpoint, hinner, hu, Real.sqrt_one, _root_.ENNReal.ofReal_one]

private theorem zero_induced_riemannianEDist_le_ambient_edist
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) :
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace g hr hnorm e
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one g hr hnorm e
    letI : RiemannianBundle (TangentSpace IZ : {x : M // (e x).fst = 0} → Type _) :=
      ⟨(DifferentialGeometry.Geometry.Metric.Splitting.inducedMetric g hr hnorm e).toRiemannianMetric⟩
    ∀ z w : {x : M // (e x).fst = 0}, riemannianEDist IZ z w ≤ edist z w := by
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace g hr hnorm e
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one g hr hnorm e
  let : RiemannianBundle (TangentSpace IZ : {x : M // (e x).fst = 0} → Type _) :=
    ⟨(DifferentialGeometry.Geometry.Metric.Splitting.inducedMetric g hr hnorm e).toRiemannianMetric⟩
  let : IsManifold I ((r : ℕ∞ω) + 2) M := IsManifold.of_le (n := ∞) (by
    simpa only [← WithTop.coe_ofNat, ← WithTop.coe_add, WithTop.coe_le_coe] using
      (show r + 2 ≤ (⊤ : ℕ∞) from le_top))
  have horder : (1 : ℕ∞ω) ≤ (r : ℕ∞ω) + 2 := by
    simpa only [← WithTop.coe_ofNat, ← WithTop.coe_one, ← WithTop.coe_add,
      WithTop.coe_le_coe] using
      (show (1 : ℕ∞) ≤ r + 2 from le_add_of_le_right (by norm_num))
  have hi := (DifferentialGeometry.Geometry.Metric.Splitting.contMDiff_splittingFactor_val g hr hnorm e).of_le horder
  intro z w
  obtain ⟨γ, hγ, hstart, hend, hzero, hunit⟩ :=
    zero_exists_unit_segment_in_splittingFactor g hr hnorm e z w
  let L : ℝ := dist z w
  have hL : 0 ≤ L := dist_nonneg
  let clipped : ℝ → M := fun s => γ (projIcc 0 L hL s)
  have hclipzero : ∀ s, (e (clipped s)).fst = 0 :=
    fun s => hzero _ (projIcc 0 L hL s).property
  let α : ℝ → {x : M // (e x).fst = 0} := fun s => ⟨clipped s, hclipzero s⟩
  have hclip : ContMDiffOn 𝓘(ℝ, ℝ) I 1 clipped (Icc 0 L) := by
    have hr1 : (1 : ℕ∞ω) ≤ (r : ℕ∞ω) := by
      simpa only [← WithTop.coe_one, WithTop.coe_le_coe] using
        (show (1 : ℕ∞) ≤ r from one_le_two.trans hr)
    apply (hγ.of_le hr1).contMDiffOn.congr
    intro s hs
    simp only [clipped, projIcc_of_mem _ hs]
  have hα : ContMDiffOn 𝓘(ℝ, ℝ) IZ 1 α (Icc 0 L) := by
    intro s hs
    exact DifferentialGeometry.Manifold.RegularZero.contMDiffWithinAt_manifold_lift_of_le
      horder (by simp) (fun x => (e x).fst) (DifferentialGeometry.Geometry.Metric.Splitting.splitting_regularZero_input g hr hnorm e).1
      (DifferentialGeometry.Geometry.Metric.Splitting.splitting_regularZero_input g hr hnorm e).2 clipped (hclip s hs) hclipzero
  have hα0 : α 0 = z := by
    apply Subtype.ext
    simpa only [α, clipped, projIcc_left] using hstart
  have hαL : α L = w := by
    apply Subtype.ext
    simpa only [α, clipped, projIcc_right] using hend
  have hlength : pathELength IZ α 0 L = ENNReal.ofReal L := by
    rw [pathELength_eq_lintegral_mfderiv_Ioo (I := IZ) (M := {x : M // (e x).fst = 0})]
    have hu : ∀ s ∈ Ioo 0 L, ‖mfderiv 𝓘(ℝ, ℝ) IZ α s 1‖ₑ = 1 := by
      intro s hs
      have hd := (hα s ⟨hs.1.le, hs.2.le⟩).contMDiffAt (Icc_mem_nhds hs.1 hs.2)
      have hc := mfderiv_comp s ((hi (α s)).mdifferentiableAt one_ne_zero)
        (hd.mdifferentiableAt one_ne_zero)
      have heq : clipped =ᶠ[𝓝 s] γ := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with v hv
        simp only [clipped, projIcc_of_mem _ ⟨hv.1.le, hv.2.le⟩]
      rw [← zero_inducedMetric_enorm_val g hr hnorm e (α s) (mfderiv 𝓘(ℝ, ℝ) IZ α s 1)]
      rw [← ContinuousLinearMap.comp_apply, ← hc]
      change ‖mfderiv 𝓘(ℝ, ℝ) I clipped s 1‖ₑ = 1
      rw [hnorm]
      have hdf := DFunLike.congr_fun (heq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := I)) (1 : ℝ)
      change @Eq E (mfderiv 𝓘(ℝ, ℝ) I clipped s 1)
        (mfderiv 𝓘(ℝ, ℝ) I γ s 1) at hdf
      have hp : clipped s = γ s := heq.self_of_nhds
      erw [hdf, hp]
      rw [← hnorm]
      exact hunit s
    rw [setLIntegral_congr_fun measurableSet_Ioo hu]
    simp only [lintegral_const, one_mul, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
  have h := (riemannianEDist_le_pathELength (I := IZ) hα hα0 hαL hL).trans_eq hlength
  simpa only [edist_dist] using h

theorem zero_isRiemannianManifold_inducedMetric
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) :
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace g hr hnorm e
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one g hr hnorm e
    letI : RiemannianBundle (TangentSpace IZ : {x : M // (e x).fst = 0} → Type _) :=
      ⟨(DifferentialGeometry.Geometry.Metric.Splitting.inducedMetric g hr hnorm e).toRiemannianMetric⟩
    IsRiemannianManifold IZ {x : M // (e x).fst = 0} := by
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace g hr hnorm e
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one g hr hnorm e
  let : RiemannianBundle (TangentSpace IZ : {x : M // (e x).fst = 0} → Type _) :=
    ⟨(DifferentialGeometry.Geometry.Metric.Splitting.inducedMetric g hr hnorm e).toRiemannianMetric⟩
  exact ⟨fun z w => le_antisymm
    (zero_ambient_edist_le_induced_riemannianEDist g hr hnorm e z w)
    (zero_induced_riemannianEDist_le_ambient_edist g hr hnorm e z w)⟩

noncomputable def shiftProduct (c : F) :
    WithLp 2 (F × Y) ≃ᵢ WithLp 2 (F × Y) where
  toFun p := toLp 2 (p.fst - c, p.snd)
  invFun p := toLp 2 (p.fst + c, p.snd)
  left_inv p := by
    apply (WithLp.equiv 2 (F × Y)).injective
    cases p
    simp
  right_inv p := by
    apply (WithLp.equiv 2 (F × Y)).injective
    cases p
    simp
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro p q
    have hf : dist (p.fst - c) (q.fst - c) = dist p.fst q.fst := by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      rw [sub_sub_sub_cancel_right]
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [WithLp.prod_dist_sq_eq_add_sq, WithLp.prod_dist_sq_eq_add_sq]
    simp only [toLp_fst, toLp_snd, hf]

noncomputable def coordinateShiftIsometry (e : M ≃ᵢ WithLp 2 (F × Y)) (c : F) :
    M ≃ᵢ WithLp 2 (F × Y) :=
  e.trans (shiftProduct c)

omit [CompleteSpace M] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
theorem coordinateShiftIsometry_zero (e : M ≃ᵢ WithLp 2 (F × Y)) :
    coordinateShiftIsometry e 0 = e := by
  ext x
  change shiftProduct (0 : F) (e x) = e x
  apply (WithLp.equiv 2 (F × Y)).injective
  change ((e x).fst - 0, (e x).snd) = (e x).ofLp
  rw [sub_zero]
  rfl

theorem isRiemannianManifold_inducedMetric_coordinate_level
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) (c : F) :
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace g hr hnorm (coordinateShiftIsometry e c)
    letI := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one g hr hnorm (coordinateShiftIsometry e c)
    letI : RiemannianBundle
        (TangentSpace IZ : {x : M // (coordinateShiftIsometry e c x).fst = 0} → Type _) :=
      ⟨(DifferentialGeometry.Geometry.Metric.Splitting.inducedMetric g hr hnorm (coordinateShiftIsometry e c)).toRiemannianMetric⟩
    IsRiemannianManifold IZ {x : M // (coordinateShiftIsometry e c x).fst = 0} := by
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactorChartedSpace g hr hnorm (coordinateShiftIsometry e c)
  let _ := DifferentialGeometry.Geometry.Metric.Splitting.splittingFactor_isManifold_one g hr hnorm (coordinateShiftIsometry e c)
  let : RiemannianBundle
      (TangentSpace IZ : {x : M // (coordinateShiftIsometry e c x).fst = 0} → Type _) :=
    ⟨(DifferentialGeometry.Geometry.Metric.Splitting.inducedMetric g hr hnorm (coordinateShiftIsometry e c)).toRiemannianMetric⟩
  exact zero_isRiemannianManifold_inducedMetric g hr hnorm (coordinateShiftIsometry e c)

end DifferentialGeometry.Geometry.Comparison.Splitting
